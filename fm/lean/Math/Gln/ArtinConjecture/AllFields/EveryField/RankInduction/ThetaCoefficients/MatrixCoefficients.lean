import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
namespace ArtinAllFields.EF.RankInduction₂.ThetaCoefficients
open CategoryTheory TensorProduct Polynomial Function
open ArtinAllFields.OperatorCalculus (tens)
open Sh (Betti)
variable {A R k : Type} [CommRing A] [CommRing R] [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ} {r : ℤ → ℕ}

section
variable {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P] [Algebra A k] [Algebra A R]

theorem exists_lift (su : Surjective (algebraMap A k)) [Module.Projective A M] (f : k ⊗[A] M →ₗ[k] k ⊗[A] N) : ∃ g : M →ₗ[A] N, g.baseChange k = f := by
  obtain ⟨g, h⟩ := Module.projective_lifting_property (TensorProduct.mk A k N 1) (f.restrictScalars A ∘ₗ TensorProduct.mk A k M 1) (mk_surjective A N k su)
  exact ⟨g, by ext x; simpa using LinearMap.congr_fun h x⟩

theorem exists_zero (su : Surjective (algebraMap A k)) [Module.Projective A M] [Module.Projective A P] (f : M →ₗ[A] M) (d : N →ₗ[A] M) (δ : M →ₗ[A] P)
    (h : ∀ x, δ.baseChange k x = 0 → ∃ y, d.baseChange k y = f.baseChange k x) : ∃ (α : M →ₗ[A] N) (β : P →ₗ[A] M), (f - d ∘ₗ α - β ∘ₗ δ).baseChange k = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : k ⊗[A] P →ₗ[k] k ⊗[A] M, ∀ x, δ.baseChange k (γ (δ.baseChange k x)) = δ.baseChange k x := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property _ .id (δ.baseChange k).surjective_rangeRestrict
    obtain ⟨γ, rfl⟩ := s.exists_extend
    exact ⟨γ, fun x => congr(($hs ⟨_, x, rfl⟩).1)⟩
  obtain ⟨α, hα⟩ := Module.projective_lifting_property _ ((f.baseChange k ∘ₗ (.id - γ ∘ₗ δ.baseChange k)).codRestrict (LinearMap.range (d.baseChange k))
    fun x => h _ (by simp [hγ])) (d.baseChange k).surjective_rangeRestrict
  replace hα (x) : d.baseChange k (α x) = f.baseChange k (x - γ (δ.baseChange k x)) := congr(($hα x).1)
  obtain ⟨α, rfl⟩ := exists_lift su α
  obtain ⟨γ, rfl⟩ := exists_lift su γ
  exact ⟨α, f ∘ₗ γ, LinearMap.ext fun x => by simp [LinearMap.baseChange_comp, hα]⟩

theorem exists_rel [Module.Free A M] [Module.Finite A M] {m : Module.End A M} (z : m.baseChange k = 0) (L : Module.End A M →ₗ[A] R) {t : R}
    (h : ∀ n, L (m ^ n) = t ^ n) (le : ∀ a, algebraMap A R a = 0 → algebraMap A k a = 0) {a b} (e : algebraMap A R b * t = algebraMap A R a) : algebraMap A k a = 0 := by
  have c : m.charpoly.map (algebraMap A k) = X ^ m.charpoly.natDegree := by
    rw [← m.charpoly_monic.natDegree_map (algebraMap A k), ← m.charpoly_baseChange, z, LinearMap.charpoly_zero, natDegree_X_pow]
  have ro : aeval t m.charpoly = 0 := by simpa only [aeval_eq_sum_range, map_sum, map_smul, h, map_zero] using congrArg L m.aeval_self_charpoly
  have s : (m.charpoly.scaleRoots b).map (algebraMap A k) = X ^ m.charpoly.natDegree := by
    ext i
    rw [coeff_map, coeff_scaleRoots, map_mul, ← coeff_map, c, coeff_X_pow]
    split_ifs with h <;> simp [h]
  have := scaleRoots_eval₂_eq_zero (s := b) (algebraMap A R) ro
  rw [e, eval₂_at_apply] at this
  replace := le _ this
  rw [← eval₂_at_apply, ← Polynomial.eval_map, s, eval_pow, eval_X] at this
  exact eq_zero_of_pow_eq_zero this

theorem span_pow {E : Type*} [Ring E] [Algebra A E] {R : Type} [CommRing R] {ψ : A →+* R} (L : E →ₛₗ[ψ] R) (G : Submonoid E) (one : L 1 = 1)
    (mul : ∀ x ∈ G, ∀ y ∈ G, L (x * y) = L x * L y) {x y} (hx : x ∈ Algebra.adjoin A (G : Set E)) (hy : y ∈ Algebra.adjoin A (G : Set E)) (n : ℕ) :
    L ((x * y * x) ^ n) = (L x * L y * L x) ^ n := by
  have s (x : Algebra.adjoin A (G : Set E)) : x.1 ∈ Submodule.span A (G : Set E) := by
    have := (Algebra.adjoin_eq_span A (G : Set E)).le x.2
    rwa [G.closure_eq] at this
  let χ : Algebra.adjoin A (G : Set E) →* R := ⟨⟨fun x => L x, one⟩, fun x y => by
    refine Submodule.span_induction₂ (p := fun x y _ _ => L (x * y) = L x * L y) (fun x y a b => mul x a y b) ?_ ?_ ?_ ?_ ?_ ?_ (s x) (s y) <;>
      simp +contextual [add_mul, mul_add, mul_assoc, mul_left_comm]⟩
  exact (map_pow χ (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩) n).trans (by rw [map_mul, map_mul])
end

theorem exists_parts (h : Betti 1 Y r) (i j : ℤ) (e : j - 1 = i) : ∃ (a : Y.X j →ₗ[A] Y.X i) (s : Y.X j →ₗ[A] Fin (r j) → A) (t : (Fin (r j) → A) →ₗ[A] Y.X j),
    ∀ (R : Type) [CommRing R] [Algebra A R] x, (Y.d j (j + 1)).hom.baseChange R x = 0 →
      t.baseChange R (s.baseChange R x) = x - (Y.d i j).hom.baseChange R (a.baseChange R x) := by
  subst e
  obtain ⟨n, _, ⟨u, rfl⟩, a, b, s, t, m⟩ := h j
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at m
  refine ⟨u⁻¹.val • a.hom, s.hom, u⁻¹.val • t.hom, fun R _ _ x z => ?_⟩
  have := congrArg (u⁻¹.val • ·.hom.baseChange R x) m.symm
  simpa [LinearMap.baseChange_comp, z, smul_sub, smul_smul] using this

section
variable [Algebra A R]
theorem dd (i j l x) : (Y.d j l).hom.baseChange R ((Y.d i j).hom.baseChange R x) = 0 := by
  simpa [LinearMap.baseChange_comp, -HomologicalComplex.d_comp_d] using congrArg (·.hom.baseChange R x) (Y.d_comp_d i j l)

theorem d_comm (f : Y ⟶ Y) (i j x) : (Y.d i j).hom.baseChange R ((f.f i).hom.baseChange R x) = (f.f j).hom.baseChange R ((Y.d i j).hom.baseChange R x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply] using congrArg (·.hom.baseChange R x) (f.comm i j)
end

variable {ψ : A →+* R}

theorem exists_pair (c : Vec ((tens ψ).cx.obj Y) j) : letI := ψ.toAlgebra
    ∃ (v : R ⊗[A] Y.X j) (ℓ : R ⊗[A] Y.X j →ₗ[R] R), (Y.d j (j + 1)).hom.baseChange R v = 0 ∧ (∀ x, ℓ ((Y.d (j - 1) j).hom.baseChange R x) = 0) ∧
      ∀ f : Y ⟶ Y, c.val ((tens ψ).cx.map f) = ℓ ((f.f j).hom.baseChange R v) := ⟨c.v, c.ℓ, c.cyc, LinearMap.congr_fun c.cocyc, fun _ => rfl⟩

def matrixCoeffLinearMap (c : Vec Y j) : (Y ⟶ Y) →ₗ[A] A := ⟨⟨c.val, fun _ _ => c.ℓ.map_add _ _⟩, fun _ _ => c.ℓ.map_smul _ _⟩

theorem exists_fg (h : Betti 1 Y r) (c : Vec ((tens ψ).cx.obj Y) j) : letI := ψ.toAlgebra; ∃ N : Submodule A R, N.FG ∧ ∀ f, c.val ((tens ψ).cx.map f) ∈ N := by
  let := ψ.toAlgebra
  obtain ⟨v, ℓ, cy, co, va⟩ := exists_pair c
  obtain ⟨a, s, t, e⟩ := exists_parts h _ j rfl
  obtain ⟨L, hL⟩ : ∃ L : Module.End A (Fin (r j) → A) →ₗ[A] R, ∀ m, L m = ℓ (t.baseChange R (m.baseChange R (s.baseChange R v))) :=
    ⟨⟨⟨fun m => ℓ (t.baseChange R (m.baseChange R (s.baseChange R v))), by simp⟩, by simp⟩, fun _ => rfl⟩
  refine ⟨_, Submodule.fg_range L, fun f => ⟨s ∘ₗ (f.f j).hom ∘ₗ t, ?_⟩⟩
  simp only [hL, va, LinearMap.baseChange_comp, LinearMap.comp_apply, e R v cy]
  rw [e R _ (by rw [d_comm, map_sub, cy, dd, sub_zero, map_zero]), map_sub, co, map_sub, map_sub, ← d_comm, co, sub_zero, sub_zero]

theorem specialise (h : Betti 1 Y r) {φ : A →+* k} (su : Surjective φ) (le : ∀ a, ψ a = 0 → φ a = 0) {f : End Y}
    (z : ∀ x, (((tens φ).cx.obj Y).d j (j + 1)).hom x = 0 → ∃ y, (((tens φ).cx.obj Y).d (j - 1) j).hom y = (((tens φ).cx.map f).f j).hom x)
    (c : Vec ((tens ψ).cx.obj Y) j) {θ : R} (po : ∀ n : ℕ, c.val ((tens ψ).cx.map (f ^ n : End Y)) = θ ^ n) {a b} (eq : ψ b * θ = ψ a) : φ a = 0 := by
  let := ψ.toAlgebra
  let := φ.toAlgebra
  replace z : ∀ x, (Y.d j (j + 1)).hom.baseChange k x = 0 → ∃ y, (Y.d (j - 1) j).hom.baseChange k y = (f.f j).hom.baseChange k x := z
  obtain ⟨v, ℓ, cy, co, va⟩ := exists_pair c
  obtain ⟨u, s, t, e⟩ := exists_parts h _ j rfl
  obtain ⟨u', s', t', e'⟩ := exists_parts h j (j + 1) (by omega)
  obtain ⟨α, β, zm⟩ := exists_zero (k := k) su (s ∘ₗ (f.f j).hom ∘ₗ (t - u' ∘ₗ (Y.d j (j + 1)).hom ∘ₗ t)) (s ∘ₗ (Y.d (j - 1) j).hom) (s' ∘ₗ (Y.d j (j + 1)).hom ∘ₗ t) (by
    simp only [LinearMap.baseChange_comp, LinearMap.baseChange_sub, LinearMap.comp_apply, LinearMap.sub_apply]
    refine fun x h => (z _ ?_).imp fun _ => congrArg _
    rw [map_sub, ← e' k _ (dd ..), h, map_zero])
  obtain ⟨m, zm, st⟩ : ∃ m : Module.End A (Fin (r j) → A), m.baseChange k = 0 ∧ ∀ x, (Y.d j (j + 1)).hom.baseChange R x = 0 →
      ∃ y, m.baseChange R (s.baseChange R x) = s.baseChange R ((f.f j).hom.baseChange R x - (Y.d (j - 1) j).hom.baseChange R y) :=
    ⟨_, zm, fun x h => ⟨(f.f _).hom.baseChange R (u.baseChange R x) + α.baseChange R (s.baseChange R x), by
      simp [LinearMap.baseChange_comp, e R x h, h, dd, d_comm f, sub_sub]⟩⟩
  have cn (g : Y ⟶ Y) (y) : (Y.d j (j + 1)).hom.baseChange R ((g.f j).hom.baseChange R v - (Y.d (j - 1) j).hom.baseChange R y) = 0 := by
    rw [map_sub, dd, d_comm, cy, map_zero, sub_zero]
  refine exists_rel (R := R) zm ⟨⟨fun m => ℓ (t.baseChange R (m.baseChange R (s.baseChange R v))), by simp⟩, by simp⟩ (fun n => ?_) le eq
  obtain ⟨y, hy⟩ : ∃ y, (m ^ n).baseChange R (s.baseChange R v) = s.baseChange R (((f ^ n).f j).hom.baseChange R v - (Y.d (j - 1) j).hom.baseChange R y) := by
    induction n with
    | zero => exact ⟨0, by simp [LinearMap.baseChange_one]⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨w, hw⟩ := st _ (cn (f ^ n) y)
      refine ⟨(f.f _).hom.baseChange R y + w, ?_⟩
      rw [pow_succ', pow_succ', LinearMap.baseChange_mul, Module.End.mul_apply, hy, hw]
      simp [LinearMap.baseChange_comp, d_comm f, sub_sub]
  rw [LinearMap.coe_mk, AddHom.coe_mk, hy, e R _ (cn (f ^ n) y), map_sub, co, sub_zero, map_sub, co, sub_zero, ← po]
  exact (va _).symm

theorem bounds {c : Vec Y j} {e g} (h : c.IsProj e) (z : c.val g = 0) (x) (hx : (Y.d j (j + 1)).hom x = 0) : ∃ y, (Y.d (j - 1) j).hom y = ((e ≫ g ≫ e).f j).hom x := by
  obtain ⟨a, b, k⟩ := h.eq
  have cy : (Y.d j (j + 1)).hom (((e ≫ g).f j).hom x) = 0 := (congrArg (·.hom x) ((e ≫ g).comm j (j + 1))).trans (by simp [hx])
  have l : c.ℓ (((e ≫ g).f j).hom x) = 0 := (InductionComplexes.proj_pair h hx (InductionComplexes.cocyc c g)).trans (mul_eq_zero_of_right _ z)
  change ∃ y, _ = (e.f j).hom (((e ≫ g).f j).hom x)
  generalize ((e ≫ g).f j).hom x = y at cy l
  exact ⟨a.hom y, by simp [k, cy, l]⟩

theorem matrixCoeffLinearMap_apply (c : Vec Y j) (f) : matrixCoeffLinearMap c f = c.val f := rfl

theorem val_htpy (c : Vec Y j) {f g : Y ⟶ Y} (H : Homotopy f g) : c.val f = c.val g := by
  have co (x) : c.ℓ ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
  rw [Vec.val, H.comm, dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)]
  simp [c.cyc, co, Vec.val]

theorem val_inner {c : Vec Y j} {e} (h : c.IsProj e) (f g) : c.val (f ≫ e ≫ g) = c.val g * c.val f :=
  (InductionComplexes.proj_pair h (InductionComplexes.cyc c f) (InductionComplexes.cocyc c g)).trans (mul_comm _ _)

theorem val_outer {c : Vec Y j} {e} (h : c.IsProj e) (c' : Vec Y j) (f) : c'.val (e ≫ f ≫ e) = c.ℓ c'.v * c'.ℓ c.v * c.val f := by
  rw [mul_assoc]
  exact (InductionComplexes.proj_pair h c'.cyc (InductionComplexes.cocyc c' (f ≫ e))).trans (congrArg _ ((InductionComplexes.proj_pair h (InductionComplexes.cyc c f) c'.cocyc).trans (mul_comm _ _)))

theorem vec_carry {E : Type*} {Y' : ArtinAllFields.OperatorCalculus.Cx A} {a : E → (Y ⟶ Y)} {b : E → (Y' ⟶ Y')} {e : E →₀ A} {θ : E → A} (i : Y ≅ Y') (h : ∀ T, a T ≫ i.hom = i.hom ≫ b T) :
    (∃ c : Vec Y j, c.IsProj (Finsupp.linearCombination A a e) ∧ ∀ T, c.val (a T) = θ T) →
      ∃ c : Vec Y' j, c.IsProj (∑ U ∈ e.support, e U • b U) ∧ ∀ T, c.val (b T) = θ T := fun ⟨c, pr, k⟩ =>
  (InductionComplexes.vec_iso c i).imp fun _ l => ⟨(l _ _ (by simp [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum, h])).2 pr,
    fun T => (l _ _ (h T)).1.trans (k T)⟩

theorem char_mono {E : Type*} [Ring E] (h : Betti 1 Y r) {φ : A →+* k} (su : Surjective φ) (le : ∀ a, ψ a = 0 → φ a = 0) {op : E → (Y ⟶ Y)}
    (hom : ∃ ρ : E →+* End Y, ⇑ρ = op) {G : Subring E} {c : Vec ((tens ψ).cx.obj Y) j} {c' : Vec ((tens φ).cx.obj Y) j} {θ : E → R} {θ' e : E → k} {s : Finset E}
    (v : ∀ T, c.val ((tens ψ).cx.map (op T)) = θ T) (v' : ∀ T, c'.val ((tens φ).cx.map (op T)) = θ' T) (pr : c'.IsProj (∑ U ∈ s, e U • (tens φ).cx.map (op U)))
    (one : ∑ U ∈ s, e U * θ' U = 1) (mul : ∀ U ∈ G, ∀ T, θ (T * U) = θ T * θ U) (hs : ∀ U ∈ s, U ∈ G ∧ ∃ t, θ U = ψ t ∧ θ' U = φ t) {T a b} (hT : T ∈ G)
    (H : ψ b * θ T = ψ a) : φ b * θ' T = φ a := by
  obtain ⟨ρ, rfl⟩ := hom
  choose! mem t ht ht' using hs
  choose σ hσ using id su
  have lin {R : Type} [CommRing R] (ψ : A →+* R) : ∃ F : End Y →ₛₗ[ψ] ((tens ψ).cx.obj Y ⟶ (tens ψ).cx.obj Y), ∀ f : End Y, (tens ψ).cx.map f = F f :=
    ⟨⟨⟨(tens ψ).cx.map, fun _ _ => (tens ψ).cx.map_add⟩, (tens ψ).coeffComplex_map_smul⟩, fun _ => rfl⟩
  obtain ⟨⟨F, hF⟩, F', hF'⟩ := And.intro (lin ψ) (lin φ)
  obtain ⟨L, hL⟩ : ∃ L : End Y →ₛₗ[ψ] R, ∀ f : End Y, c.val ((tens ψ).cx.map f) = L f := ⟨(matrixCoeffLinearMap c).comp F, fun f => congrArg c.val (hF f)⟩
  replace v (T) : L (ρ T) = θ T := (hL _).symm.trans (v T)
  simp only [hF'] at v' pr
  have ad {U} (m : U ∈ G) : ρ U ∈ Algebra.adjoin A ((G.map ρ).toSubmonoid : Set (End Y)) := Algebra.subset_adjoin ⟨U, m, rfl⟩
  have l1 : L 1 = 1 := (hL 1).symm.trans ((congrArg c.val ((tens ψ).cx.map_id Y)).trans c.one)
  have l1' : c'.val (F' 1) = 1 := (congrArg c'.val ((hF' 1).symm.trans ((tens φ).cx.map_id Y))).trans c'.one
  obtain ⟨ε, u, mε, pr, lu, u1⟩ : ∃ ε u, ε ∈ Algebra.adjoin A ((G.map ρ).toSubmonoid : Set (End Y)) ∧ c'.IsProj (F' ε) ∧ L ε = ψ u ∧ φ u = 1 :=
    ⟨∑ U ∈ s, σ (e U) • ρ U, ∑ U ∈ s, σ (e U) * t U, sum_mem fun U m => Subalgebra.smul_mem _ (ad (mem U m)) _, by simpa only [map_sum, map_smulₛₗ, hσ] using pr,
      by simp +contextual only [map_sum, map_smulₛₗ, v, ht, map_mul, smul_eq_mul], by rw [← one]; simp +contextual only [map_sum, ht', map_mul, hσ]⟩
  have po := span_pow L (G.map ρ).toSubmonoid l1 (by rintro _ ⟨x, -, rfl⟩ _ ⟨y, m, rfl⟩; rw [← map_mul, v, v, v, mul y m]) mε
    (sub_mem (ad hT) (Subalgebra.smul_mem _ (one_mem _) (σ (θ' T))))
  have z := bounds (g := F' (ρ T - σ (θ' T) • 1)) pr (by
    rw [← matrixCoeffLinearMap_apply, map_sub, map_smulₛₗ, map_sub, map_smul, matrixCoeffLinearMap_apply, matrixCoeffLinearMap_apply, v', l1', hσ, smul_eq_mul, mul_one, sub_self])
  rw [← hF', ← hF', ← Functor.map_comp, ← Functor.map_comp] at z
  have := specialise h su le (f := ε * (ρ T - σ (θ' T) • 1) * ε) z c (fun n => (hL _).trans (po n)) (a := u * (a - b * σ (θ' T)) * u) (b := b) (by
    simp only [map_sub, map_mul, map_smulₛₗ, lu, l1, v, ← H]; ring)
  symm; simpa [u1, hσ, sub_eq_zero] using this

end ArtinAllFields.EF.RankInduction₂.ThetaCoefficients
