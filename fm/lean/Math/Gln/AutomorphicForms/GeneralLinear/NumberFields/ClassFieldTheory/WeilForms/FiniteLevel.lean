import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.FiniteLevelCyclic
open NumberField Filter RamanujanSelberg Topology Polynomial
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
namespace WeilFormFiniteLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre
variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E] {F F' : Pre} {j : E →+* Qbar}

attribute [local irreducible] inc
variable (K E) in
def rs : Gal(E/K) →* Gal(E/ℚ) := MonoidHom.mk' (fun σ => σ.restrictScalars ℚ) fun _ _ => rfl
theorem galRestrictScalars_injective : Function.Injective (rs K E) := AlgEquiv.restrictScalars_injective ℚ
theorem mem_range_galRestrictScalars {σ : Gal(E/ℚ)} : σ ∈ (rs K E).range ↔ ∀ x, σ (algebraMap K E x) = algebraMap K E x :=
  ⟨fun ⟨τ, e⟩ x => e ▸ τ.commutes x, fun h => ⟨{ σ with commutes' := h }, rfl⟩⟩
instance : (rs K E).range.Normal := ⟨fun σ h τ => mem_range_galRestrictScalars.2 fun x => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.restrictNormal_commutes τ⁻¹ K, mem_range_galRestrictScalars.1 h, AlgEquiv.restrictNormal_commutes]
  simp⟩
theorem coe_galRestrictScalars (σ : Gal(E/K)) : (rs K E σ : E →+* E) = σ := rfl
theorem prod_range_galRestrictScalars {Δ : Subgroup Gal(E/ℚ)} {_ : Fintype Δ} (e : Δ = (rs K E).range) (c : IC E) : ∏ σ : Δ, inc (σ.1 : E →+* E) c = ∏ σ : Gal(E/K), inc (σ : E →+* E) c := by
  subst e
  exact (Fintype.prod_equiv (MonoidHom.ofInjective galRestrictScalars_injective).toEquiv _ _ fun σ => by rw [← coe_galRestrictScalars]; rfl).symm

variable (h1 : St_ideles) (h7 : St_rules) (h : F.Ok) (h' : F'.Ok)
include h7 h h'
theorem extends_iff : letI := act h1 E; (Extends (s F F' j) ⊥ fun x => inc (algebraMap K E) (dl (j.comp (algebraMap K E)) x.1)) ↔
    Extends (s F F' j) ⊥ fun x => dl j x.1 ^ Module.finrank K E := by
  let := act h1 E
  have := IsGalois.tower_top_of_isGalois ℚ K E
  have a := CocycleExtension₄.congr (CocycleExtension₄.a (s_onto h h') (equiv_of_cyclic_galois (j := j) h1 h7 h h') (rs K E).range)
    (δ' := fun x => dl j x.1 ^ Module.finrank K E / inc (algebraMap K E) (dl (j.comp (algebraMap K E)) x.1)) fun u hu => by
    have e : s F F' j u = 1 := by simpa using hu
    rw [← Nat.card_congr (MonoidHom.ofInjective (galRestrictScalars_injective (K := K) (E := E))).toEquiv, IsGalois.card_aut_eq_finrank]
    congr 1
    refine (prod_range_galRestrictScalars (K := K) rfl _).trans ?_
    simp only [dl, _root_.map_div, Finset.prod_div_distrib]
    rw [(h7 F h K E j).1 u.1.1 (res_one.1 e), (h7 F' h' K E j).1 _ (res_one.1 (s2 u ▸ e))]
  exact ⟨fun b => CocycleExtension₄.congr (CocycleExtension₄.mul a b) fun u _ => by simp, fun b => CocycleExtension₄.congr (CocycleExtension₄.mul b (CocycleExtension₄.zpow a (-1))) fun u _ => by simp⟩

omit h7 h h' in
theorem inflate (b : letI := act h1 K; Extends (s F F' (j.comp (algebraMap K E))) ⊥ fun x => dl (j.comp (algebraMap K E)) x.1) :
    letI := act h1 E; Extends (s F F' j) ⊥ fun x => inc (algebraMap K E) (dl (j.comp (algebraMap K E)) x.1) := by
  let := act h1 E
  obtain ⟨c, a, b, -⟩ := b
  refine ⟨fun x => inc (algebraMap K E) (c (Subgroup.inclusion (X_le _) x)), fun x y => ?_, fun u hu => ?_, fun x σ hσ => by simp_all⟩
  · beta_reduce
    rw [map_mul, a, map_mul]
    exact congrArg _ (inc_res h1 _ x.1.1 _)
  · exact congrArg _ (b _ (res_one.2 (H_le _ (res_one.1 hu))))

theorem descend [cy : IsCyclic Gal(E/K)] (b : letI := act h1 E; Extends (s F F' j) ⊥ fun x => inc (algebraMap K E) (dl (j.comp (algebraMap K E)) x.1)) :
    ∃ c : X F F' j → IC K, (∀ x y, c (x * y) = c x * inc (res F (j.comp (algebraMap K E)) x.1.1 : K →+* K) (c y)) ∧
      ∀ u, u.1.1 ∈ F.H (j.comp (algebraMap K E)) → c u = dl (j.comp (algebraMap K E)) u.1 := by
  let := act h1 E
  have G := IsGalois.tower_top_of_isGalois ℚ K E
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 cy
  have e : Subgroup.zpowers (rs K E g) = (rs K E).range := by rw [← MonoidHom.map_zpowers, hg, MonoidHom.range_eq_map]
  obtain ⟨c, a, b, d⟩ := CocycleExtension₄.c (s_onto h h') (rs K E g) (e ▸ inferInstance) (fun c hc => by
    obtain ⟨u, m, rfl⟩ := (h.basic.2 _ j).onto c
    obtain ⟨w, hw⟩ := over_onto (i := j) h.basic.1 g
    refine ((((h7 F h K E j).2 w g hw).2 hg).2 u ⟨H_le _ m, (h1 K E).1 ?_⟩).2.imp fun c e => by rwa [← coe_galRestrictScalars] at e
    rw [(h7 F h K E j).1 u m, map_one]
    exact (prod_range_galRestrictScalars e _).symm.trans hc)
    (cyclic_level_auxiliary h1 h7 h h' _ _ fun σ m => mem_range_galRestrictScalars.1 (e ▸ m)) b
  rw [e] at b d
  choose c' hc using fun x => (h1 K E).2.2.2.1 G (c x) fun σ => by rw [← coe_galRestrictScalars]; exact d x _ ⟨σ, rfl⟩
  refine ⟨c', fun x y => (h1 K E).1 ?_, fun u hu => (h1 K E).1 ((hc u).trans (b u (mem_range_galRestrictScalars.2 ((mem_comp _).1 hu))))⟩
  rw [map_mul, inc_res h1, hc, hc, hc, a]
  rfl

include h1 in
omit [Algebra K E] in
theorem build (f : K →+* E) (c : X F F' j → IC K) (a : ∀ x y, c (x * y) = c x * inc (res F (j.comp f) x.1.1 : K →+* K) (c y))
    (b : ∀ u, u.1.1 ∈ F.H (j.comp f) → c u = dl (j.comp f) u.1) : ∃ θ : F.W → F'.W, (∀ z, F'.act (θ z) (j.comp f) = F.act z (j.comp f)) ∧
      (∀ z z', F'.Kills (j.comp f) ((θ (z * z'))⁻¹ * θ z * θ z')) ∧ ∀ z ∈ F.H (j.comp f), F'.a (j.comp f) (θ z) = F.a (j.comp f) z := by
  have A := h'.basic.2 _ (j.comp f)
  choose w hw using fun z => res_onto (j := j) h' (res F j z)
  let x : F.W → X F F' j := fun z => ⟨(z, w z), (hw z).symm⟩
  choose t m ht using fun z => A.onto (c (x z))⁻¹
  have r : ∀ z, res F' (j.comp f) (w z) = res F (j.comp f) z := fun z => (X_le f (x z).2).symm
  have r1 : ∀ z, res F' (j.comp f) (t z) = 1 := fun z => res_one.2 (m z)
  refine ⟨fun z => t z * w z, fun z => ?_, fun z z' => ?_, fun z hz => ?_⟩
  · rw [over_iff.1 (over_restrict _), over_iff.1 (over_restrict _), map_mul, r1, r, one_mul]
  · have m1 : w z * t z' * (w z)⁻¹ ∈ F'.H (j.comp f) := res_one.1 (by simp [r1])
    have m2 : w z * w z' * (w (z * z'))⁻¹ ∈ F'.H (j.comp f) := res_one.1 (by simp [r])
    have m3 := mul_mem (mul_mem (mul_mem (m z) m1) m2) (inv_mem (m (z * z')))
    have u1 : (x z * x z' * (x (z * z'))⁻¹).1.1 = 1 := mul_inv_cancel (z * z')
    have k := a (x z * x z' * (x (z * z'))⁻¹) (x (z * z'))
    rw [inv_mul_cancel_right, a, b (_ * _ * _) (u1 ▸ one_mem _), dl, u1, map_one, (h.basic.2 _ _).one, div_one] at k
    replace k : c (x z) * inc (res F (j.comp f) z : K →+* K) (c (x z')) = F'.a (j.comp f) (w z * w z' * (w (z * z'))⁻¹) * c (x (z * z')) :=
      k.trans (congrArg _ ((h1 K K).2.1 _))
    refine ⟨res_one.1 (by simp [r, r1, mul_assoc]), ?_⟩
    beta_reduce
    rw [show (t (z * z') * w (z * z'))⁻¹ * (t z * w z) * (t z' * w z') = (t (z * z') * w (z * z'))⁻¹ *
      (t z * (w z * t z' * (w z)⁻¹) * (w z * w z' * (w (z * z'))⁻¹) * (t (z * z'))⁻¹) * (t (z * z') * w (z * z'))⁻¹⁻¹ by group, a_conj h7 h' _ m3,
      A.mul _ (mul_mem (mul_mem (m z) m1) m2) _ (inv_mem (m _)), A.mul _ (mul_mem (m z) m1) _ m2, A.mul _ (m z) _ m1, A.inv (m _), a_conj h7 h' _ (m z'),
      ht, ht, ht, r, inv_inv, map_inv (inc _), mul_assoc, ← k, ← mul_inv, inv_mul_cancel, map_one]
  · beta_reduce
    rw [A.mul _ (m z) _ (res_one.1 ((r z).trans (res_one.2 hz))), ht, b _ hz, dl]
    simp [x]

omit h7 h h'
theorem fields (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] : ∃ (E L : Type) (_ : Field E) (_ : NumberField E) (_ : Field L) (_ : NumberField L)
    (_ : Algebra N E) (_ : Algebra L E), IsGalois ℚ E ∧ IsGalois ℚ L ∧ IsCyclic Gal(E/N) ∧ IsCyclic Gal(L/ℚ) ∧ Module.finrank L E ∣ Module.finrank N E := by
  obtain ⟨q, hq, -, hm⟩ := Nat.exists_prime_gt_modEq_one 0 (Module.finrank_pos (R := ℚ) (M := N)).ne'
  have := Fact.mk hq
  obtain ⟨E, _, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra N E), IsCyclotomicExtension {q} N E :=
    ⟨CyclotomicField q N, _, inferInstance, _, inferInstance⟩
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsCyclotomicExtension {q} ℚ L :=
    ⟨CyclotomicField q ℚ, _, inferInstance, CyclotomicField.isCyclotomicExtension q ℚ⟩
  have sE : IsSplittingField N E ((cyclotomic q ℚ).map (algebraMap ℚ N)) := by
    rw [map_cyclotomic]; exact IsCyclotomicExtension.splitting_field_cyclotomic q N E
  have sL := IsCyclotomicExtension.splitting_field_cyclotomic q ℚ L
  obtain ⟨p, ps, hp⟩ := IsGalois.is_separable_splitting_field ℚ N
  have := IsSplittingField.mul (K := N) E p (cyclotomic q ℚ) ps.ne_zero (cyclotomic_ne_zero q ℚ)
  have := Normal.of_isSplittingField (E := E) (p * cyclotomic q ℚ)
  let := (IsSplittingField.lift (F := E) L (cyclotomic q ℚ) (by simpa using sE.splits')).toRingHom.toAlgebra
  refine ⟨E, L, _, ‹_›, _, ‹_›, ‹_›, this, ⟨⟩, IsCyclotomicExtension.isGalois {q} ℚ L,
    isCyclic_of_injective _ ((IsCyclotomicExtension.zeta_spec q N E).autToPow_injective N),
    isCyclic_of_injective _ ((IsCyclotomicExtension.zeta_spec q ℚ L).autToPow_injective ℚ), ?_⟩
  have d : Module.finrank ℚ N ∣ Module.finrank ℚ L := by
    rw [IsCyclotomicExtension.finrank L (cyclotomic.irreducible_rat hq.pos), Nat.totient_prime hq]
    exact (Nat.modEq_iff_dvd' hq.pos).1 hm.symm
  refine Nat.dvd_of_mul_dvd_mul_left (Module.finrank_pos (R := ℚ) (M := N)) ?_
  rw [Module.finrank_mul_finrank ℚ N E, ← Module.finrank_mul_finrank ℚ L E]
  exact Nat.mul_dvd_mul_right d _
end WeilFormFiniteLevel

set_option linter.unusedVariables false in
open WeilFormFiniteLevel in
theorem s_level (h1 : St_ideles) (h2 : St_hecke) (h7 : St_rules) (h8 : St_cocycle) : St_level := fun F F' h h' N _ _ _ i => by
  obtain ⟨E, L, _, _, _, _, _, _, _, _, _, _, k, hk⟩ := fields N
  obtain ⟨j, rfl⟩ : ∃ j : E →+* Qbar, j.comp (algebraMap N E) = i := by
    let := i.toAlgebra
    exact ⟨(IsAlgClosed.lift : E →ₐ[N] Qbar), AlgHom.comp_algebraMap _⟩
  let := act h1 E
  have a := (extends_iff h1 h7 h h').1 (inflate (K := L) (j := j) h1 (cyclic h1 h2 h7 h h'))
  obtain ⟨c, a, b⟩ := descend (K := N) h1 h7 h h' ((extends_iff h1 h7 h h').2 (CocycleExtension₄.congr (CocycleExtension₄.zpow a k) fun u _ => by rw [hk, pow_mul, zpow_natCast]))
  exact build h1 h7 h h' _ c a b
end GeneralLinearForms.WeilForms
