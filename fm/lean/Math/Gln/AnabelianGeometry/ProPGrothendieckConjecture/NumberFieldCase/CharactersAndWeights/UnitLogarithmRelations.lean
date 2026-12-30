import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part05
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.KummerCharacters₂.E Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem rank_le_rank_of_ker_le_of_le_map {K Z P Q : Type} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] (F : Z →ₗ[K] P) (l : Z →ₗ[K] Q)
    (W : Submodule K Z) (I : Submodule K P) (S : Submodule K Q) (h : ∀ z, F z = 0 → l z = 0) (hS : S ≤ W.map l) (hI : ∀ z ∈ W, F z ∈ I) : Module.rank K S ≤ Module.rank K I := by
  obtain ⟨g, hg⟩ := (((LinearMap.ker F).liftQ l h).comp F.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine (Submodule.rank_mono (hS.trans ?_)).trans (rank_map_le g I)
  rintro _ ⟨z, m, rfl⟩
  refine ⟨F z, hI z m, (LinearMap.congr_fun hg ⟨F z, z, rfl⟩).trans ?_⟩
  exact congrArg ((LinearMap.ker F).liftQ l h) (F.quotKerEquivRange_symm_apply_image z _)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
theorem finrank_le_rank_bc {X : Type} [Fintype X] (A : Submodule ℚ (X → ℚ)) : (finrank ℚ A : Cardinal) ≤ Module.rank ℂ_[p] (bc (p := p) A) := by
  let b := Module.finBasis ℚ A
  have h : LinearIndependent ℂ_[p] fun i => algebraMap ℚ ℂ_[p] ∘ (b i).1 := linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' A.subtype A.ker_subtype)
  have := (LinearIndependent.of_comp (v := fun i => (⟨_, Submodule.subset_span ⟨_, (b i).2, rfl⟩⟩ : bc (p := p) A)) (bc A).subtype h).cardinal_le_rank
  simpa using this
theorem exists_padicInt_common_denominator (c : ι → ℚ_[p]) : ∃ (m : ℚ_[p]) (c' : ι → ℤ_[p]), m ≠ 0 ∧ ∀ i, (c' i : ℚ_[p]) = m * c i := by
  obtain ⟨m, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) c
  choose c' h using h
  exact ⟨(m : ℤ_[p]), c', by simp, h⟩
theorem dual_apply_sum_mul_algebraMap (φ : Dual ℚ_[p] ℂ_[p]) (c : ι → ℂ_[p]) (k : ι → ℚ_[p]) : φ (∑ i, c i * algebraMap ℚ_[p] ℂ_[p] (k i)) = ∑ i, φ (c i) * k i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem sum_dual_smul_eq_zero_of_galois_relation (l : ι → PadicAlgCl p) (c : ι → ℂ_[p]) (h : ∀ σ : padicAbsGaloisGroup p, ∑ i, c i * (σ (l i) : PadicAlgCl p) = 0) (φ : Dual ℚ_[p] ℂ_[p]) : ∑ i, φ (c i) • l i = 0 := by
  let L := IntermediateField.adjoin ℚ_[p] (Set.range l)
  have : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let m (i) : L := ⟨l i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have : ∑ i, φ (c i) • m i = 0 := (traceForm_nondegenerate ℚ_[p] L).1 _ fun y => by
    have : ∑ i, c i * algebraMap ℚ_[p] ℂ_[p] (Algebra.trace ℚ_[p] L (m i * y)) = 0 := by
      simp only [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], trace_eq_sum_embeddings, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      have := h (AlgEquiv.ofBijective (s.liftNormal (PadicAlgCl p)) (AlgHom.normal_bijective ℚ_[p] _ _ _))
      have e (i) : s.liftNormal (PadicAlgCl p) (l i) = s (m i) := s.liftNormal_commutes _ (m i)
      simp only [AlgEquiv.coe_ofBijective, e] at this
      exact mul_eq_zero_of_left this _
    have := congrArg φ this
    rw [dual_apply_sum_mul_algebraMap] at this
    simpa [Finset.sum_mul] using this
  simpa using congrArg L.val this
theorem map_prod_zpow_eq_sum_of_additive {E : Type} [CommGroup E] (f : E → ℂ_[p]) (h : ∀ u v, f (u * v) = f u + f v) (ε : ι → E) (a : ι → ℤ) : f (∏ i, ε i ^ a i) = ∑ i, a i * f (ε i) := by
  let g : E →* Multiplicative ℂ_[p] := .mk' (fun u => .ofAdd (f u)) fun u v => congrArg _ (h u v)
  have := congrArg Multiplicative.toAdd (map_prod g (fun i => ε i ^ a i) Finset.univ)
  simp only [map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul] at this
  exact this
variable {Ω : Type} [Field Ω]
theorem ringOfIntegers_unit_coe_ne_zero (u : (𝓞 Ω)ˣ) : ((u : 𝓞 Ω) : Ω) ≠ 0 := by simp
theorem isOfFinOrder_prod_iff_sum_log_eq_zero {lg : ℂ_[p] → ℂ_[p]} (H : IsPadicLogOnNormOne lg) (τ : Ω →+* ℂ_[p]) (ε : ι → (𝓞 Ω)ˣ) (a : ι → ℤ) : IsOfFinOrder (∏ i, ε i ^ a i) ↔ ∑ i, a i * lg (τ (ε i : 𝓞 Ω)) = 0 := by
  rw [← map_prod_zpow_eq_sum_of_additive (fun u : (𝓞 Ω)ˣ => lg (τ (u : 𝓞 Ω))) fun u v => by simp [H.1 _ _ (norm_embedding_unit_eq_one₂ τ u) (norm_embedding_unit_eq_one₂ τ v)], ((padic_log_existence p).2 lg H).2.1 _ (norm_embedding_unit_eq_one₂ τ _)]
  exact (Function.Injective.isOfFinOrder_iff (f := (τ.comp (algebraMap (𝓞 Ω) Ω)).toMonoidHom.comp (Units.coeHom _)) ((τ.injective.comp Subtype.val_injective).comp Units.val_injective)).symm
variable [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p2 : p ≠ 2) {κ : Ω → RatGaloisGroup Ω → ℤ_[p]} (k : Km κ)
include p2 k
theorem sum_kappa_eq_zero_of_isOfFinOrder (g : RatGaloisGroup Ω) (h : cy p ℚ Ω g = 1) (ε : ι → (𝓞 Ω)ˣ) (e : ∀ i, g ((ε i : 𝓞 Ω) : Ω) = (ε i : 𝓞 Ω)) (a : ι → ℤ) (o : IsOfFinOrder (∏ i, ε i ^ a i)) :
    ∑ i, a i * algebraMap ℚ_[p] ℂ_[p] (κ (ε i : 𝓞 Ω) g) = 0 := by
  let j : (𝓞 Ω)ˣ →* Ω := (algebraMap (𝓞 Ω) Ω).toMonoidHom.comp (Units.coeHom _)
  let S := ((g : Ω →* Ω).comp j).toHomUnits.eqLocus j.toHomUnits
  have s (u : S) : g ((u.1 : 𝓞 Ω) : Ω) = (u.1 : 𝓞 Ω) := congrArg Units.val u.2
  have y (u : S) := (KY_holds p Ω p2 κ k _ (ringOfIntegers_unit_coe_ne_zero u.1)).2 g h (s u)
  rw [← map_prod_zpow_eq_sum_of_additive (fun u : S => algebraMap ℚ_[p] ℂ_[p] (κ (u.1 : 𝓞 Ω) g)) (fun u v => by simp [(y u).2.1 _ (ringOfIntegers_unit_coe_ne_zero v.1) (s v)]) fun i => ⟨ε i, Units.ext (e i)⟩]
  rw [(y _).2.2.1 (j.isOfFinOrder (by simpa using o))]
  simp
theorem sum_mul_eq_zero_of_kummer_sum_eq_zero (Φ : Fr p Ω) (V : OpenSubgroup (RatGaloisGroup Ω)) (ε : ι → (𝓞 Ω)ˣ) (e : ∀ g ∈ V, ∀ i, g ((ε i : 𝓞 Ω) : Ω) = (ε i : 𝓞 Ω)) (c : ι → ℂ_[p])
    (h : ∀ g ∈ V, cy p ℚ Ω g = 1 → ∑ i, c i * algebraMap ℚ_[p] ℂ_[p] (κ (ε i : 𝓞 Ω) g) = 0) (w : ι → ℂ_[p])
    (hw : ∀ a : ι → ℤ, IsOfFinOrder (∏ i, ε i ^ a i) → ∑ i, a i * w i = 0) : ∑ i, c i * w i = 0 := by
  classical
  let v (i) := Φ.lg (Φ.τ (ε i : 𝓞 Ω))
  obtain ⟨J, a, ia, sp, li⟩ := exists_linearIndependent' ℚ v
  have := Finite.of_injective a ia
  obtain ⟨n, ⟨t⟩⟩ := Finite.exists_equiv_fin J
  replace li : LinearIndependent ℚ (v ∘ a ∘ t.symm) := li.comp _ t.symm.injective
  replace sp : Submodule.span ℚ (Set.range (v ∘ a ∘ t.symm)) = Submodule.span ℚ (Set.range v) := by rw [← sp, ← Function.comp_assoc, t.symm.surjective.range_comp]
  generalize a ∘ t.symm = b at li sp
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (Submodule.subset_span ⟨i, rfl⟩))
  replace hq (i) : v i = ∑ j, q i j * v (b j) := by simpa [Algebra.smul_def] using (hq i).symm
  have R (w : ι → ℂ_[p]) (hw : ∀ a : ι → ℤ, IsOfFinOrder (∏ i, ε i ^ a i) → ∑ i, a i * w i = 0) : ∑ i, c i * w i = ∑ j, (∑ i, q i j * c i) * w (b j) := by
    have (i : ι) : w i = ∑ j, q i j * w (b j) := by
      let d : ι → ℚ := Pi.single i 1 - ∑ j, Pi.single (b j) (q i j)
      have hd (u : ι → ℂ_[p]) : ∑ i, (d i : ℂ_[p]) * u i = u i - ∑ j, q i j * u (b j) := by
        simp only [d, Pi.sub_apply, Finset.sum_apply, Rat.cast_sub, Rat.cast_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ_[p])]
      obtain ⟨m, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) d
      choose d' h using h
      replace h (i) : (d' i : ℂ_[p]) = (m : ℤ) * d i := by simpa using congrArg (Rat.cast : ℚ → ℂ_[p]) (h i)
      have := hw d' ((isOfFinOrder_prod_iff_sum_log_eq_zero Φ.hl Φ.τ ε d').2 (by
        simp only [h, mul_assoc, ← Finset.mul_sum]
        exact mul_eq_zero_of_right _ ((hd v).trans (sub_eq_zero.2 (hq i)))))
      simp only [h, mul_assoc, ← Finset.mul_sum, hd] at this
      simpa [sub_eq_zero] using this
    rw [Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (this i)]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm (c _)]
    exact Finset.sum_comm
  rw [R w hw]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => ?_) _
  obtain ⟨m, c', m0, hc⟩ := exists_padicInt_common_denominator fun j => φ (∑ i, q i j * c i)
  have := KN_of_KY KY_holds p Ω p2 κ V n (ε ∘ b) c' k (fun g u j => e g u _) (fun a o => funext fun j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun j => a j) (by
    simpa [Rat.smul_def] using (isOfFinOrder_prod_iff_sum_log_eq_zero Φ.hl Φ.τ _ a).1 o) j)) fun g u x => by
      have := congrArg φ ((R _ (sum_kappa_eq_zero_of_isOfFinOrder p2 k g x ε (e g u))).symm.trans (h g u x))
      rw [dual_apply_sum_mul_algebraMap, map_zero] at this
      apply Subtype.ext
      simpa [hc, mul_assoc, ← Finset.mul_sum, m0] using this
  simpa [this, m0] using hc j
theorem kummer_sum_eq_zero_on_decomposition (Φ : Fr p Ω) (ε : ι → (𝓞 Ω)ˣ) (c : ι → ℂ_[p]) (h : ∀ d ∈ Φ.D, ∑ i, c i * Φ.lg (Φ.τ (d (ε i : 𝓞 Ω))) = 0) (g : RatGaloisGroup Ω) (m : g ∈ Φ.D) (x : cy p ℚ Ω g = 1)
    (e : ∀ i, g ((ε i : 𝓞 Ω) : Ω) = (ε i : 𝓞 Ω)) : ∑ i, c i * algebraMap ℚ_[p] ℂ_[p] (κ (ε i : 𝓞 Ω) g) = 0 := by
  obtain ⟨-, -, l1, l2⟩ := (padic_log_existence p).2 _ Φ.hl
  have (i : ι) : ∃ l : PadicAlgCl p, (l : ℂ_[p]) = Φ.lg (Φ.τ (ε i : 𝓞 Ω)) := by
    have a : IsIntegral ℚ_[p] (Φ.τ (ε i : 𝓞 Ω)) := (ε i : 𝓞 Ω).isIntegral_coe.map_of_comp_eq (Int.castRingHom _) Φ.τ (Subsingleton.elim _ _)
    have f : FiniteDimensional ℚ_[p] (Algebra.adjoin ℚ_[p] {Φ.τ (ε i : 𝓞 Ω)}) := Module.Finite.iff_fg.2 a.fg_adjoin_singleton
    have := (IsIntegral.of_mem_of_fg _ a.fg_adjoin_singleton _ (l2 _ _ f (Algebra.self_mem_adjoin_singleton _ _) (norm_embedding_unit_eq_one₂ _ _))).tower_top (A := PadicAlgCl p)
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))
  choose l hl using this
  refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => ?_
  have := sum_dual_smul_eq_zero_of_galois_relation l c (fun σ => by
    let s := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ
    have n (z) : ‖s z‖ = ‖z‖ := show ‖σ • z‖ = _ by simpa [show σ • (0 : ℂ_[p]) = 0 from map_zero s] using dist_padicAbsGalois_smul σ z 0
    obtain ⟨d, hd⟩ := (padic_log_lemma_five p Ω).2.1 Φ.τ (s.comp Φ.τ)
    replace hd (z) : s (Φ.τ z) = Φ.τ (d z) := DFunLike.congr_fun hd z
    rw [← h d (by
      refine inv_mem_iff.1 (Ideal.ext fun z => ?_)
      rw [Ideal.mem_inv_pointwise_smul_iff, Φ.hw, Φ.hw, ← n (Φ.τ z), hd]; rfl)]
    exact Finset.sum_congr rfl fun i _ => by rw [← hd, l1 s _ n (norm_embedding_unit_eq_one₂ _ _), ← hl, ← padicAbsGalois_smul_coe]; rfl) φ
  obtain ⟨r, c', r0, hc⟩ := exists_padicInt_common_denominator fun j => φ (c j)
  let t := (Fintype.equivFin ι).symm
  have := kummerCharacterUnitLogarithm_of_properties KY_holds p Ω p2 κ Φ.lg Φ.τ Φ.w _ (ε ∘ t) (c' ∘ t) g k Φ.hl Φ.hw m x (fun _ => e _) ((t.sum_comp fun i => (c' i : ℚ_[p]) • Φ.lg (Φ.τ (ε i : 𝓞 Ω))).trans (by
    have := congrArg (fun z => r • algebraMap (PadicAlgCl p) ℂ_[p] z) this
    simp only [map_sum, map_zero, smul_zero, Finset.smul_sum, Algebra.smul_def (φ _), map_mul, ← IsScalarTower.algebraMap_apply] at this
    simp only [hc, mul_smul, ← hl, Algebra.smul_def (φ _)]
    exact this))
  have := congrArg Subtype.val ((t.sum_comp fun i => c' i * κ (ε i : 𝓞 Ω) g).symm.trans this)
  rw [dual_apply_sum_mul_algebraMap]
  simpa [hc, mul_assoc, ← Finset.mul_sum, r0] using this
end ProPGrothendieck.NumberFieldCase₂
