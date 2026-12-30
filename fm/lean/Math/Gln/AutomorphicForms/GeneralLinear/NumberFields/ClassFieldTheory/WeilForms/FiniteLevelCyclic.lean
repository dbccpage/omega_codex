import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CocycleExtension
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius
open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms.WeilFormFiniteLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre
variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E] [IsGalois ℚ E] {F F' : Pre} {j : E →+* Qbar}

theorem ex_over (F : Pre) (j : E →+* Qbar) (w : F.W) : ∃ σ : Gal(E/ℚ), F.Over j w σ := exists_over (mem_H_rat _ w)
def res (F : Pre) (j : E →+* Qbar) : F.W →* Gal(E/ℚ) := MonoidHom.mk' (fun w => (ex_over F j w).choose) fun w w' =>
  (ex_over F j _).choose_spec.unique ((ex_over F j w).choose_spec.mul (ex_over F j w').choose_spec)
theorem over_restrict (w : F.W) : F.Over j w (res F j w) := (ex_over F j w).choose_spec
theorem res_one {w : F.W} : res F j w = 1 ↔ w ∈ F.H j := ⟨fun h => over_one.1 (h ▸ over_restrict w), fun h => (over_restrict w).unique (over_one.2 h)⟩
theorem res_onto (h : F.Ok) : Function.Surjective (res F j) := fun σ => (over_onto h.basic.1 σ).imp fun w e => (over_restrict w).unique e
theorem res_comp (f : K →+* E) (w : F.W) (x : K) : res F j w (f x) = f (res F (j.comp f) w x) := j.injective ((over_restrict w _).trans (over_restrict (j := j.comp f) w x).symm)
theorem mem_comp (f : K →+* E) {w : F.W} : w ∈ F.H (j.comp f) ↔ ∀ x, res F j w (f x) = f x := by
  rw [mem_H]
  exact forall_congr' fun x => by rw [RingHom.comp_apply, ← over_restrict w, j.injective.eq_iff]

theorem inc_comp (h1 : St_ideles) {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Field E] [NumberField E] (f : K →+* N) (g : N →+* E) (c : IC K) :
    inc (g.comp f) c = inc g (inc f c) := (@h1 K N _ _ _ _ f.toAlgebra).2.2.1 E f g c
@[reducible] def act (h1 : St_ideles) (E : Type) [Field E] [NumberField E] : MulDistribMulAction Gal(E/ℚ) (IC E) where
  smul σ c := inc (σ : E →+* E) c
  one_smul c := (h1 E E).2.1 c
  mul_smul σ τ c := inc_comp h1 (τ : E →+* E) (σ : E →+* E) c
  smul_mul _ _ _ := map_mul _ _ _
  smul_one _ := map_one _
theorem inc_res (h1 : St_ideles) (f : K →+* E) (w : F.W) (c : IC K) : inc f (inc (res F (j.comp f) w : K →+* K) c) = inc (res F j w : E →+* E) (inc f c) := by
  rw [← inc_comp h1, ← inc_comp h1]
  congr 2
  exact RingHom.ext fun x => (res_comp f w x).symm

variable (F F' j) in
def X : Subgroup (F.W × F'.W) := ((res F j).comp (.fst _ _)).eqLocus ((res F' j).comp (.snd _ _))
variable (F F' j) in
def s : X F F' j →* Gal(E/ℚ) := ((res F j).comp (.fst _ _)).comp (X F F' j).subtype
theorem s1 (x : X F F' j) : s F F' j x = res F j x.1.1 := rfl
theorem s2 (x : X F F' j) : s F F' j x = res F' j x.1.2 := x.2
def dl {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) (x : F.W × F'.W) : IC K := F'.a i x.2 / F.a i x.1
theorem s_onto (h : F.Ok) (h' : F'.Ok) : Function.Surjective (s F F' j) := fun σ =>
  have ⟨z, e⟩ := res_onto (j := j) h σ
  have ⟨w, e'⟩ := res_onto (j := j) h' σ
  ⟨⟨(z, w), e.trans e'.symm⟩, e⟩
theorem X_le (f : K →+* E) : X F F' j ≤ X F F' (j.comp f) := fun x h => AlgEquiv.ext fun y => f.injective <| by
  have : res F j x.1 = res F' j x.2 := h
  exact (res_comp f x.1 y).symm.trans (this ▸ res_comp f x.2 y)

theorem a_conj (h7 : St_rules) (h : F.Ok) (w : F.W) {u : F.W} (hu : u ∈ F.H j) : F.a j (w * u * w⁻¹) = inc (res F j w : E →+* E) (F.a j u) :=
  ((h7 F h ℚ E j).2 w _ (over_restrict w)).1 u hu

theorem cyclic_level_auxiliary (h1 : St_ideles) (h7 : St_rules) (h : F.Ok) (h' : F'.Ok) (f : K →+* E) (Δ : Subgroup Gal(E/ℚ)) (hΔ : ∀ σ ∈ Δ, ∀ x, σ (f x) = f x) :
    letI := act h1 E; IsEquivariantHomOn (s F F' j) Δ fun x => inc f (dl (j.comp f) x.1) := by
  have m : ∀ u : X F F' j, s F F' j u ∈ Δ → u.1.1 ∈ F.H (j.comp f) ∧ u.1.2 ∈ F'.H (j.comp f) := fun u hu =>
    ⟨(mem_comp f).2 (hΔ _ hu), (mem_comp f).2 (hΔ _ (s2 u ▸ hu))⟩
  refine fun u hu => ⟨fun u' hu' => ?_, fun x => ?_⟩
  · beta_reduce
    rw [← map_mul]
    congr 1
    exact (congrArg₂ (· / ·) ((h'.basic.2 _ _).mul _ (m u hu).2 _ (m u' hu').2) ((h.basic.2 _ _).mul _ (m u hu).1 _ (m u' hu').1)).trans (mul_div_mul_comm ..)
  · change inc f (F'.a _ (x.1.2 * u.1.2 * x.1.2⁻¹) / F.a _ (x.1.1 * u.1.1 * x.1.1⁻¹)) = inc (s F F' j x : E →+* E) (inc f (_ / _))
    rw [a_conj h7 h _ (m u hu).1, a_conj h7 h' _ (m u hu).2, map_div, map_div, map_div, inc_res h1, inc_res h1, ← s1, ← s2]
theorem equiv_of_cyclic_galois (h1 : St_ideles) (h7 : St_rules) (h : F.Ok) (h' : F'.Ok) : letI := act h1 E; IsEquivariantHomOn (s F F' j) ⊥ fun x => dl j x.1 := by
  have := cyclic_level_auxiliary (j := j) h1 h7 h h' (.id E) ⊥ (by simp)
  simpa only [(h1 E E).2.1, RingHom.comp_id] using this

theorem hecke (h7 : St_rules) (h : F.Ok) {g : Gal(E/ℚ)} (hg : Subgroup.zpowers g = ⊤) (ψ : Gal(E/ℚ) →* Circle) : ∃ χ : IC ℚ →ₜ* Circle,
    (∀ w, χ (F.a (j.comp (algebraMap ℚ E)) w) = ψ (res F j w)) ∧
    ∀ᶠ v : Pl ℚ in cofinite, ∀ Q : Pl E, Q.under (𝓞 ℚ) = v → ∃ σ, IsFr Q (placeAbsNorm₂ v) σ ∧ χ (primeClass v) = ψ σ := by
  have A := h.basic.2 _ (j.comp (algebraMap ℚ E))
  have on : Function.Surjective A.hom.toMonoidHom := fun c => have ⟨w, m, e⟩ := A.onto c; ⟨⟨w, m⟩, e⟩
  obtain ⟨w₀, rfl⟩ := res_onto (j := j) h g
  let r := (ψ.comp (res F j)).comp (F.H (j.comp (algebraMap ℚ E))).subtype
  have ker : A.hom.toMonoidHom.ker ≤ r.ker := fun u hu => by
    have := res_one.2 ((((h7 F h ℚ E j).2 w₀ _ (over_restrict w₀)).2 hg).2 u ⟨u.2, hu⟩).1
    simp [r, this]
  let φ := A.hom.toMonoidHom.liftOfSurjective on ⟨r, ker⟩
  have hφ : ∀ u, φ (A.hom.toMonoidHom u) = r u := fun u => MonoidHom.liftOfRightInverse_comp_apply ..
  have lc : IsLocallyConstant (res F j) := (IsLocallyConstant.iff_eventually_eq _).2 fun w =>
    ((isLocallyConstant_act (F := F) (i := j)).eventually_eq w).mono fun y e => (over_restrict y).unique (over_iff.2 (e.trans (over_iff.1 (over_restrict w))))
  have ct : Continuous φ := (A.proper.isClosedMap.isQuotientMap A.proper.continuous on).continuous_iff.2 <| by
    exact ((lc.comp ψ).continuous.comp continuous_subtype_val).congr fun u => (hφ u).symm
  have e : ∀ w, φ (F.a (j.comp (algebraMap ℚ E)) w) = ψ (res F j w) := fun w => hφ ⟨w, mem_H_rat _ w⟩
  refine ⟨⟨φ, ct⟩, e, ?_⟩
  have cy : IsCyclic Gal(E/ℚ) := isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, hg⟩
  have ar := h.artin ℚ E j fun σ τ => cy.commGroup.mul_comm σ τ
  refine (((eventually_cofinite.1 ar).image fun Q : Pl E => Q.under (𝓞 ℚ)).eventually_cofinite_notMem).mono fun v hv Q hQ => ?_
  obtain ⟨w, -, hw⟩ := A.onto (primeClass v)
  subst hQ
  exact ⟨res F j w, by_contra fun n => hv ⟨Q, fun a => n (a w _ (over_restrict w) hw), rfl⟩, hw ▸ e w⟩

theorem alike (h2 : St_hecke) (h7 : St_rules) (h : F.Ok) (h' : F'.Ok) {g : Gal(E/ℚ)} (hg : Subgroup.zpowers g = ⊤) {z : F.W} {w : F'.W}
    (e : F.a (j.comp (algebraMap ℚ E)) z = F'.a (j.comp (algebraMap ℚ E)) w) : res F j z = res F' j w := by
  have cy : IsCyclic Gal(E/ℚ) := isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, hg⟩
  let := cy.commGroup
  by_contra n
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(E/ℚ) Circle (mt mul_inv_eq_one.1 n)
  obtain ⟨χ, a, b⟩ := hecke (j := j) h7 h hg ((Units.coeHom Circle).comp ψ)
  obtain ⟨χ', a', b'⟩ := hecke (j := j) h7 h' hg ((Units.coeHom Circle).comp ψ)
  have fr := s_fr ℚ E
  obtain rfl : χ = χ' := ((h2.2 ℚ).2 χ).1 χ' <| by
    filter_upwards [b, b', fr.unr] with v b b' u
    obtain ⟨Q, hQ⟩ := fr.onto v
    obtain ⟨σ, c, d⟩ := b Q hQ
    obtain ⟨σ', c', d'⟩ := b' Q hQ
    obtain rfl : σ = σ' := mul_inv_eq_one.1 (u Q hQ _ (fr.div Q _ _ _ c c'))
    simp only [heckeCharacterSystem, ch, d, d']
  have : ψ (res F j z) = ψ (res F' j w) := Units.ext ((a z).symm.trans (e ▸ a' w))
  exact hψ (by rw [map_mul, map_inv, this, mul_inv_cancel])

theorem cyclic (h1 : St_ideles) (h2 : St_hecke) (h7 : St_rules) (h : F.Ok) (h' : F'.Ok) [cy : IsCyclic Gal(E/ℚ)] :
    letI := act h1 E; Extends (s F F' j) ⊥ fun x => dl j x.1 := by
  let := act h1 E
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 cy
  obtain ⟨z, rfl⟩ := res_onto (j := j) h g
  obtain ⟨w, -, e⟩ := (h'.basic.2 _ (j.comp (algebraMap ℚ E))).onto (F.a (j.comp (algebraMap ℚ E)) z)
  have m := alike h2 h7 h h' hg e.symm
  refine CocycleExtension₄.b (equiv_of_cyclic_galois h1 h7 h h') ⟨(z, w), m⟩ hg ?_
  rw [IsGalois.card_aut_eq_finrank]
  change F'.a j (w ^ _) / F.a j (z ^ _) = 1
  rw [← (((h7 F h ℚ E j).2 z _ (over_restrict z)).2 hg).1, ← (((h7 F' h' ℚ E j).2 w _ (over_restrict w)).2 (m ▸ hg)).1, e, div_self']
end GeneralLinearForms.WeilForms.WeilFormFiniteLevel
