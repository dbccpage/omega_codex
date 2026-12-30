import Mathlib

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.IsAlgebraic R S]

theorem injective_of_comp_algebraMap_of_isAlgebraic {A T : Type} [CommRing A] [CommRing T] [IsDomain T] [Algebra A T]
    (f : T →+* ℂ) (hf : Function.Injective (f.comp (algebraMap A T)))
    (halg : ∀ x : T, IsAlgebraic A x) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  refine Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker f) hx0 (RingHom.mem_ker.mpr hx)
    (halg x) ?_
  refine eq_bot_iff.mpr fun a ha => ?_
  rw [Ideal.mem_bot]
  have h1 : f (algebraMap A T a) = 0 := ha
  exact hf (by simp [h1])

theorem exists_injective_extension_of_isAlgebraic {A T : Type} [CommRing A] [IsDomain A] [CommRing T] [IsDomain T] [Algebra A T]
    [FaithfulSMul A T] [Algebra.IsAlgebraic A T] (ψ : A →+* ℂ) (hψ : Function.Injective ψ) :
    ∃ φ : T →+* ℂ, Function.Injective φ ∧ ∀ a, φ (algebraMap A T a) = ψ a := by
  letI : Algebra A ℂ := ψ.toAlgebra
  haveI : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr hψ
  let f : T →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨f.toRingHom, injective_of_comp_algebraMap_of_isAlgebraic (A := A) f.toRingHom ?_ Algebra.IsAlgebraic.isAlgebraic,
    fun a => f.commutes a⟩
  intro a b hab
  simpa using hab

theorem hom_ext (j : R →+* ℂ) (hj : Function.Injective j) : ∃ φ : S →+* ℂ, Function.Injective φ ∧ ∀ r, φ (algebraMap R S r) = j r :=
  exists_injective_extension_of_isAlgebraic j hj

theorem exists_injective_ringHom_map_eq_root [IsIntegrallyClosed R] (j : R →+* ℂ) (hj : Function.Injective j) {h : S}
    (hh : IsIntegral R h) {α : ℂ} (hα : ((minpoly R h).map j).IsRoot α) :
    ∃ φ : S →+* ℂ, Function.Injective φ ∧ φ h = α ∧ ∀ r, φ (algebraMap R S r) = j r := by
  letI : Algebra R ℂ := j.toAlgebra
  let A := Algebra.adjoin R ({h} : Set S)
  let pb := Algebra.adjoin.powerBasis' hh
  have hy : aeval α (minpoly R pb.gen) = 0 := by
    rw [← Algebra.adjoin.powerBasis'_minpoly_gen hh, aeval_def, eval₂_eq_eval_map]
    exact hα
  let g : A →ₐ[R] ℂ := pb.lift α hy
  have hgen : g ⟨h, Algebra.subset_adjoin (Set.mem_singleton h)⟩ = α := by
    rw [← Algebra.adjoin.powerBasis'_gen hh]
    exact pb.lift_gen α hy
  have hinjR : Function.Injective (algebraMap R A) := by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective R S
    exact congrArg Subtype.val hab
  have hginj : Function.Injective g.toRingHom := by
    refine injective_of_comp_algebraMap_of_isAlgebraic (A := R) g.toRingHom ?_ fun x => ?_
    · intro a b hab
      apply hj
      simp at hab
      exact hab
    · exact Subalgebra.isAlgebraic_iff_isAlgebraic_val.mpr (Algebra.IsAlgebraic.isAlgebraic (R := R) x.1)
  haveI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr Subtype.val_injective
  haveI : Algebra.IsAlgebraic A S :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := R) x).extendScalars hinjR⟩
  obtain ⟨φ, hφ, hφA⟩ := exists_injective_extension_of_isAlgebraic (A := A) (T := S) g.toRingHom hginj
  refine ⟨φ, hφ, ?_, fun r => ?_⟩
  · have := hφA ⟨h, Algebra.subset_adjoin (Set.mem_singleton h)⟩
    rw [show algebraMap A S ⟨h, Algebra.subset_adjoin (Set.mem_singleton h)⟩ = h from rfl] at this
    rw [this]
    exact hgen
  · have := hφA (algebraMap R A r)
    rw [show algebraMap A S (algebraMap R A r) = algebraMap R S r from rfl] at this
    rw [this]
    exact g.commutes r

theorem hom_root [IsIntegrallyClosed R] (j : R →+* ℂ) (hj : Function.Injective j) {h : S} (hh : IsIntegral R h) {α : ℂ}
    (hα : ((minpoly R h).map j).IsRoot α) : ∃ φ : S →+* ℂ, φ h = α ∧ ∀ r, φ (algebraMap R S r) = j r := by
  obtain ⟨φ, -, h1, h2⟩ := exists_injective_ringHom_map_eq_root j hj hh hα
  exact ⟨φ, h1, h2⟩

theorem map_minpolyDiv_of_injective {T U : Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
    (f : T →ₐ[R] U) (hf : Function.Injective f) (x : T) :
    (minpolyDiv R x).map (f : T →+* U) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (monic_X_sub_C x), Polynomial.map_map, AlgHom.comp_algebraMap,
    Polynomial.map_sub, map_X, map_C, minpoly.algHom_eq f hf]
  rfl

theorem coord [IsIntegrallyClosed R] [CharZero R] {θ : S} (hθ : IsIntegral R θ) : ∃ c : Fin (minpoly R θ).natDegree → S,
    (∀ i, IsIntegral R (c i)) ∧ ∀ η, IsIntegral R η → (∃ r : R, r ≠ 0 ∧ r • η ∈ Algebra.adjoin R {θ}) →
      ∃ P : Fin (minpoly R θ).natDegree → R, aeval θ (minpoly R θ).derivative * η = ∑ i, P i • θ ^ (i : ℕ) ∧
        ∀ j : R →+* ℂ, Function.Injective j → ∀ i (B : ℝ), (∀ φ : S →+* ℂ, Function.Injective φ → (∀ r, φ (algebraMap R S r) = j r) →
          ‖φ (η * c i)‖ ≤ B) → ‖j (P i)‖ ≤ (minpoly R θ).natDegree * B := by
  classical
  letI : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R (FractionRing S)
  haveI : IsScalarTower R (FractionRing R) (FractionRing S) :=
    FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  haveI : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let ι : S →ₐ[R] FractionRing S := IsScalarTower.toAlgHom R S (FractionRing S)
  have hι : Function.Injective ι := IsFractionRing.injective S (FractionRing S)
  have hθ'R : IsIntegral R (ι θ) := hθ.map ι
  have hθ'F : IsIntegral (FractionRing R) (ι θ) := hθ'R.tower_top
  let pb := IntermediateField.adjoin.powerBasis hθ'F
  haveI : FiniteDimensional (FractionRing R) (IntermediateField.adjoin (FractionRing R) {ι θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ'F
  let v : IntermediateField.adjoin (FractionRing R) {ι θ} →ₐ[FractionRing R] FractionRing S :=
    IsScalarTower.toAlgHom _ _ _
  have hv : Function.Injective v := Subtype.val_injective
  have hg : v pb.gen = ι θ := rfl
  have hgR : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff (v.restrictScalars R) hv]
    exact hθ'R
  have hminR : minpoly R pb.gen = minpoly R θ := by
    rw [← minpoly.algHom_eq (v.restrictScalars R) hv pb.gen, ← minpoly.algHom_eq ι hι θ]
    rfl
  have hminF : minpoly (FractionRing R) pb.gen = (minpoly R θ).map (algebraMap R (FractionRing R)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R) hgR, hminR]
  have hdim : pb.dim = (minpoly R θ).natDegree := by
    rw [← pb.natDegree_minpoly, hminF, (minpoly.monic hθ).natDegree_map]
  have hmpd : minpolyDiv (FractionRing R) pb.gen = minpolyDiv R pb.gen :=
    (minpolyDiv_eq_of_isIntegrallyClosed (FractionRing R) hgR).symm
  have hc : ∀ k, v ((minpolyDiv (FractionRing R) pb.gen).coeff k) = ι ((minpolyDiv R θ).coeff k) := by
    intro k
    have h1 := map_minpolyDiv_of_injective (v.restrictScalars R) hv pb.gen
    have h2 := map_minpolyDiv_of_injective ι hι θ
    have h1' : (v.restrictScalars R) pb.gen = ι θ := hg
    rw [h1', ← h2] at h1
    rw [hmpd]
    have := congrArg (fun q => Polynomial.coeff q k) h1
    simpa [Polynomial.coeff_map] using this
  have hderiv : v (aeval pb.gen (derivative (minpoly (FractionRing R) pb.gen))) =
      ι (aeval θ (derivative (minpoly R θ))) := by
    rw [hminF, derivative_map, aeval_map_algebraMap]
    rw [← AlgHom.restrictScalars_apply (R := R), ← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply]
    rfl
  have hA'ne : aeval pb.gen (derivative (minpoly (FractionRing R) pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (FractionRing R) pb.gen).aeval_derivative_ne_zero
      (minpoly.aeval _ _)
  have hcint : ∀ k, IsIntegral R ((minpolyDiv R θ).coeff k) := fun k =>
    adjoin_le_integralClosure hθ (coeff_minpolyDiv_mem_adjoin θ k)
  refine ⟨fun i => (minpolyDiv R θ).coeff i, fun i => hcint i, ?_⟩
  rintro η hη ⟨r, hr0, hrη⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hrη
  obtain ⟨p, hp⟩ := hrη
  have hrE : algebraMap R (FractionRing S) r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R S (FractionRing S)]
    exact (map_ne_zero_iff _ hι).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hr0)
  let ηL : IntermediateField.adjoin (FractionRing R) {ι θ} :=
    (algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) r))⁻¹ * aeval pb.gen p
  have hηL : v ηL = ι η := by
    have e1 : ι (r • η) = aeval (ι θ) p := by
      rw [← hp]; exact (Polynomial.aeval_algHom_apply ι θ p).symm
    have e2 : v (aeval pb.gen p) = aeval (ι θ) p := by
      have := Polynomial.aeval_algHom_apply (v.restrictScalars R) pb.gen p
      rw [show (v.restrictScalars R) pb.gen = ι θ from hg] at this
      exact this.symm
    rw [map_smul, Algebra.smul_def] at e1
    simp only [ηL, map_mul, map_inv₀, AlgHom.commutes, e2, ← e1]
    rw [← IsScalarTower.algebraMap_apply, inv_mul_cancel_left₀ hrE]
  have hηLint : IsIntegral R ηL := by
    rw [← isIntegral_algHom_iff (v.restrictScalars R) hv]
    exact (AlgHom.restrictScalars_apply (R := R) v ηL).symm ▸ hηL ▸ hη.map ι
  have hcLint : ∀ k, IsIntegral R ((minpolyDiv (FractionRing R) pb.gen).coeff k) := fun k => by
    rw [hmpd]
    exact adjoin_le_integralClosure hgR (coeff_minpolyDiv_mem_adjoin pb.gen k)
  have hQ : ∀ k, ∃ y : R, algebraMap R (FractionRing R) y =
      Algebra.trace (FractionRing R) _ (ηL * (minpolyDiv (FractionRing R) pb.gen).coeff k) := fun k =>
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace ((hηLint.mul (hcLint k))))
  choose P' hP' using hQ
  have hsumL : aeval pb.gen (derivative (minpoly (FractionRing R) pb.gen)) * ηL =
      ∑ k ∈ Finset.range (minpoly R θ).natDegree, P' k • pb.gen ^ k := by
    rw [← pb.basis.sum_repr (aeval pb.gen (derivative (minpoly (FractionRing R) pb.gen)) * ηL)]
    rw [← hdim, ← Fin.sum_univ_eq_sum_range (fun k => P' k • pb.gen ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := pb.basis.traceDual.traceDual_repr_apply
      (aeval pb.gen (derivative (minpoly (FractionRing R) pb.gen)) * ηL) k
    rw [Module.Basis.traceDual_traceDual, Module.Basis.traceDual_powerBasis_eq] at h1
    rw [h1, PowerBasis.coe_basis, Algebra.traceForm_apply, ← algebraMap_smul (FractionRing R) (P' k), hP' k]
    congr 2
    field_simp
  refine ⟨fun i => P' i, ?_, ?_⟩
  · apply hι
    have h3 := congrArg v hsumL
    rw [map_mul, hderiv, hηL, map_sum] at h3
    rw [map_mul, h3, map_sum, ← Fin.sum_univ_eq_sum_range (fun k => v (P' k • pb.gen ^ k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← algebraMap_smul (FractionRing R) (P' k) (pb.gen ^ (k : ℕ)), map_smul, map_pow, hg,
      algebraMap_smul, map_smul, map_pow]
  · intro j hj i B hB
    let jF : FractionRing R →+* ℂ := IsFractionRing.lift hj
    letI : Algebra (FractionRing R) ℂ := jF.toAlgebra
    haveI algFE : Algebra.IsAlgebraic (FractionRing R) (FractionRing S) := by
      have := (IsFractionRing.isAlgebraic_iff' R S (FractionRing S)).1 inferInstance
      exact ⟨fun x => (IsFractionRing.isAlgebraic_iff R (FractionRing R) (FractionRing S)).1
        (Algebra.IsAlgebraic.isAlgebraic x)⟩
    have hσ : ∀ σ : IntermediateField.adjoin (FractionRing R) {ι θ} →ₐ[FractionRing R] ℂ,
        ‖σ (ηL * (minpolyDiv (FractionRing R) pb.gen).coeff i)‖ ≤ B := by
      intro σ
      letI : Algebra (IntermediateField.adjoin (FractionRing R) {ι θ}) ℂ := σ.toRingHom.toAlgebra
      haveI : Algebra.IsAlgebraic (IntermediateField.adjoin (FractionRing R) {ι θ}) (FractionRing S) :=
        Algebra.IsAlgebraic.tower_top (K := FractionRing R) (IntermediateField.adjoin (FractionRing R) {ι θ})
      haveI : Module.IsTorsionFree (IntermediateField.adjoin (FractionRing R) {ι θ}) ℂ :=
        DivisionSemiring.to_moduleIsTorsionFree
      haveI : Module.IsTorsionFree (IntermediateField.adjoin (FractionRing R) {ι θ}) (FractionRing S) :=
        DivisionSemiring.to_moduleIsTorsionFree
      let ψ : FractionRing S →ₐ[IntermediateField.adjoin (FractionRing R) {ι θ}] ℂ := IsAlgClosed.lift
      have hψ : ∀ y, ψ (v y) = σ y := fun y => ψ.commutes y
      have key := hB (ψ.toRingHom.comp (algebraMap S (FractionRing S)))
        (ψ.toRingHom.injective.comp (IsFractionRing.injective S (FractionRing S))) (fun r => ?_)
      · have e : (ψ.toRingHom.comp (algebraMap S (FractionRing S))) (η * (minpolyDiv R θ).coeff i) =
            σ (ηL * (minpolyDiv (FractionRing R) pb.gen).coeff i) := by
          rw [← hψ, map_mul v, hηL, hc, ← map_mul ι]
          rfl
        rw [← e]
        exact key
      · change ψ (algebraMap S (FractionRing S) (algebraMap R S r)) = j r
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S)]
        have : algebraMap (FractionRing R) (FractionRing S) (algebraMap R (FractionRing R) r) =
            v (algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) r)) := (v.commutes _).symm
        rw [this, hψ, σ.commutes]
        exact IsFractionRing.lift_algebraMap hj r
    have htr := trace_eq_sum_embeddings (K := FractionRing R)
      (L := IntermediateField.adjoin (FractionRing R) {ι θ}) (E := ℂ)
      (x := ηL * (minpolyDiv (FractionRing R) pb.gen).coeff i)
    have hjP : j (P' i) = algebraMap (FractionRing R) ℂ
        (Algebra.trace (FractionRing R) _ (ηL * (minpolyDiv (FractionRing R) pb.gen).coeff i)) := by
      rw [← hP' i]
      exact (IsFractionRing.lift_algebraMap hj (P' i)).symm
    change ‖j (P' i)‖ ≤ _
    rw [hjP, htr]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun σ _ => hσ σ).trans (le_of_eq ?_)
    rw [Finset.card_univ, AlgHom.card, pb.finrank, hdim, nsmul_eq_mul]

end MumfordTateTateForms.LG
