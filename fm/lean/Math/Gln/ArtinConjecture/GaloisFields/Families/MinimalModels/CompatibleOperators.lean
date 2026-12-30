import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.ReductionOfCochains
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.CochainModelStabilisers
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞' 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
  {h : 𝔞' ≤ 𝔞} {hT : TwAt D c W0 n 𝔞' cc}

theorem fn_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {ρ : Representation R U M} (f : Fu D U ρ) : Rep.fn D (0 : FuR D U ρ ⟶ FuR D U ρ) f = 0 := rfl

theorem comp_zero : CompatibleWithReduction h hT 0 0 := fun f => by
  rw [fn_zero, fn_zero, map_zero]

theorem comp_of_sum {ψ' : LevelFunctionRep₂ D c W0 n cc 𝔞' ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞'} {ψ : LevelFunctionRep₂ D c W0 n cc 𝔞 ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞}
    (Rs : Finset (FiniteAdelicGL₁₁ D)) (A' : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞' → LatticeCoefficientModule D c W0 n 𝔞') (A : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞 → LatticeCoefficientModule D c W0 n 𝔞)
    (hA : ∀ x m, coefficientModuleReduction W0 h (A' x m) = A x (coefficientModuleReduction W0 h m))
    (h' : ∀ f g, (Rep.fn D ψ' f).1 g = ∑ x ∈ Rs, A' x (f.1 (g * x)))
    (hψ : ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, A x (f.1 (g * x))) : CompatibleWithReduction h hT ψ' ψ := fun f =>
  Subtype.ext (funext fun g => by
    show coefficientModuleReduction W0 h ((Rep.fn D ψ' f).1 g) = _
    rw [h', hψ, map_sum]
    exact Finset.sum_congr rfl fun x _ => hA x _)

include hT in
theorem compF_doubleCoset_operator {ψ' : LevelFunctionRep₂ D c W0 n cc 𝔞' ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞'} {ψ : LevelFunctionRep₂ D c W0 n cc 𝔞 ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞} {t : FiniteAdelicGL₁₁ D}
    {A' : LatticeCoefficientModule D c W0 n 𝔞' →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞'] LatticeCoefficientModule D c W0 n 𝔞'} {A : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞}
    (hA : ∀ m, coefficientModuleReduction W0 h (A' m) = A (coefficientModuleReduction W0 h m)) (h' : IsDoubleCosetOperatorOnReps D _ _ t A' ψ') (hψ : IsDoubleCosetOperatorOnReps D _ _ t A ψ)
    {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hR' : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc) :
    CompatibleWithReduction h hT ψ' ψ :=
  comp_of_sum Rs _ _ (fun x m => by
    by_cases hx : x * t⁻¹ ∈ LevelSubgroup D n cc
    · simp only [dif_pos hx, LinearMap.comp_apply]
      rw [qM_coefficientModuleRep₂ hT h, hA]
    · simp only [dif_neg hx, LinearMap.zero_apply, map_zero]) (h' Rs hR hR') (hψ Rs hR hR')

theorem pair {P' : (LevelFunctionRep₂ D c W0 n cc 𝔞' ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞') → Prop}
    {P : (LevelFunctionRep₂ D c W0 n cc 𝔞 ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞) → Prop} (e' : ∃ ψ, P' ψ) (e : ∃ ψ, P ψ) (Adm : Prop)
    (h1 : Adm → ∀ ψ' ψ, P' ψ' → P ψ → CompatibleWithReduction h hT ψ' ψ) (h0 : ¬ Adm → P' 0 ∧ P 0) :
    ∃ ψ' ψ, P' ψ' ∧ P ψ ∧ CompatibleWithReduction h hT ψ' ψ := by
  by_cases ha : Adm
  · obtain ⟨ψ', hψ'⟩ := e'
    obtain ⟨ψ, hψ⟩ := e
    exact ⟨ψ', ψ, hψ', hψ, h1 ha ψ' ψ hψ' hψ⟩
  · exact ⟨0, 0, (h0 ha).1, (h0 ha).2, comp_zero⟩

theorem pair_top {w : RamanujanSelberg.Pl D.K} {i : ℕ} (e' : ∃ ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w i ψ)
    (e : ∃ ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ) :
    ∃ ψ' ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w i ψ' ∧
      IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ ∧ CompatibleWithReduction h hT ψ' ψ :=
  pair e' e (∃ π, IsUnif π ∧ ∃ t, IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t ∧
      ∃ Rs, IsReps D (LevelSubgroup D n cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc)
    (fun ⟨π, hπ, t, ht, Rs, hR, hR'⟩ _ _ a b =>
      compF_doubleCoset_operator (fun _ => rfl) (a π hπ t ht) (b π hπ t ht) hR hR')
    fun hn => ⟨fun π hπ t ht Rs hR hR' => absurd ⟨π, hπ, t, ht, Rs, hR, hR'⟩ hn,
      fun π hπ t ht Rs hR hR' => absurd ⟨π, hπ, t, ht, Rs, hR, hR'⟩ hn⟩

theorem pair_inv {w : RamanujanSelberg.Pl D.K} (e' : ∃ ψ, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w ψ)
    (e : ∃ ψ, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ) :
    ∃ ψ' ψ, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w ψ' ∧
      IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ ∧ CompatibleWithReduction h hT ψ' ψ :=
  pair e' e (∃ π, IsUnif π ∧ ∃ t, IsLocAt D w (Matrix.diagonal fun _ => π⁻¹) t ∧
      ∃ Rs, IsReps D (LevelSubgroup D n cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc)
    (fun ⟨π, hπ, t, ht, Rs, hR, hR'⟩ _ _ a b =>
      compF_doubleCoset_operator (fun _ => rfl) (a π hπ t ht) (b π hπ t ht) hR hR')
    fun hn => ⟨fun π hπ t ht Rs hR hR' => absurd ⟨π, hπ, t, ht, Rs, hR, hR'⟩ hn,
      fun π hπ t ht Rs hR hR' => absurd ⟨π, hπ, t, ht, Rs, hR, hR'⟩ hn⟩

theorem exists_compatible_isUpOperator {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : IsUnif π)
    (e' : ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞' w π) ψ)
    (e : ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ) :
    ∃ ψ' ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞' w π) ψ' ∧
      IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ ∧ CompatibleWithReduction h hT ψ' ψ :=
  pair e' e (∃ t, IsLocAt D w (Matrix.diagonal fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) t ∧
      ∃ Rs, IsReps D (LevelSubgroup D n cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc)
    (fun ⟨t, ht, Rs, hR, hR'⟩ _ _ a b => compF_doubleCoset_operator (reduction_normalizedActionOnCoefficients h w π) (a.2 t ht) (b.2 t ht) hR hR')
    fun hn => ⟨⟨hπ, fun t ht Rs hR hR' => absurd ⟨t, ht, Rs, hR, hR'⟩ hn⟩,
      ⟨hπ, fun t ht Rs hR hR' => absurd ⟨t, ht, Rs, hR, hR'⟩ hn⟩⟩

theorem exists_compatible_heckeAlgebraOperator_pair {hh : RamifiedHeckeFunction D c W0} (e' : ∃ ψ, IsHeckeAlgebraOperator D c W0 n 𝔞' cc hh ψ) (e : ∃ ψ, IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) :
    ∃ ψ' ψ, IsHeckeAlgebraOperator D c W0 n 𝔞' cc hh ψ' ∧ IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ ∧ CompatibleWithReduction h hT ψ' ψ :=
  pair e' e (∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D)
    (fun ⟨Rs, hR, hR'⟩ _ _ a b => comp_of_sum Rs
      (fun x m => scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞') ((hh.h x : c.O) : DworkFamily.St.Ql B.p) (pPart D x) m)
      (fun x m => scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : DworkFamily.St.Ql B.p) (pPart D x) m)
      (fun x m => reduction_scAct h _ (pPart D x) m) (a Rs hR hR') (b Rs hR hR'))
    fun hn => ⟨fun Rs hR hR' => absurd ⟨Rs, hR, hR'⟩ hn, fun Rs hR hR' => absurd ⟨Rs, hR, hR'⟩ hn⟩

theorem pair_pos {w : RamanujanSelberg.Pl D.K} {k : ℕ}
    (e' : ∃ ψ, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w k (positiveMonoidAction D c W0 n 𝔞') ψ)
    (e : ∃ ψ, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k (positiveMonoidAction D c W0 n 𝔞) ψ) :
    ∃ ψ' ψ, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) w k (positiveMonoidAction D c W0 n 𝔞') ψ' ∧
      IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k (positiveMonoidAction D c W0 n 𝔞) ψ ∧ CompatibleWithReduction h hT ψ' ψ :=
  pair e' e (∃ (m : ℕ) (j : Fin D.r), PlaceLiesAbove w (D.q j m) ∧ ∃ e : (D.q j m).adicCompletion D.F →+* w.adicCompletion D.K,
      (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧ ∃ t, IsLocAt D w (Matrix.diagonal fun j' : Fin D.N =>
        if j'.val < k then (if Str D w then e (D.unif j m) else (e (D.unif j m))⁻¹) else 1) t ∧
        ∃ Rs, IsReps D (LevelSubgroup D n cc) t Rs)
    (fun ⟨m, j, hv, e, he, t, ht, Rs, hR⟩ _ _ a b =>
      comp_of_sum Rs (fun x m => positiveMonoidAction D c W0 n 𝔞' x m) (fun x m => positiveMonoidAction D c W0 n 𝔞 x m)
        (fun x m => reduction_positiveMonoidAction h x m) (a m j hv e he t ht Rs hR) (b m j hv e he t ht Rs hR))
    fun hn => ⟨fun m j hv e he t ht Rs hR => absurd ⟨m, j, hv, e, he, t, ht, Rs, hR⟩ hn,
      fun m j hv e he t ht Rs hR => absurd ⟨m, j, hv, e, he, t, ht, Rs, hR⟩ hn⟩

theorem transposeInverse_transposeInverse {k : Type} [Fintype k] [DecidableEq k] {R : Type} [CommRing R] (X : GL k R) : inverseTransposeHom₄ (inverseTransposeHom₄ X) = X :=
  Units.ext (by
    simp [inverseTransposeHom₄, Matrix.transpose_nonsing_inv])

theorem gA_surjective (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : DworkFamily.St.AbsGaloisRat) :
    Function.Surjective (gA D a γ) := by
  have hm : Function.Surjective
      (Matrix.GeneralLinearGroup.map (n := Fin D.N) (a : _ →+* _) : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D) := fun X =>
    ⟨Matrix.GeneralLinearGroup.map (a.symm : _ →+* _) X, Units.ext (Matrix.ext fun i j => a.apply_symm_apply _)⟩
  unfold gA
  split_ifs
  · exact hm
  · intro X
    obtain ⟨Y, hY⟩ := hm (inverseTransposeHom₄ X)
    exact ⟨Y, (congrArg inverseTransposeHom₄ hY).trans (transposeInverse_transposeInverse X)⟩

theorem pair_gal {γ : DworkFamily.St.AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}
    (e' : ∃ φ, IsGalOpI D c W0 n 𝔞' cc γ hγ hγ' φ) (e : ∃ φ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ) :
    ∃ φ' φ, IsGalOpI D c W0 n 𝔞' cc γ hγ hγ' φ' ∧ IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ ∧
      ∀ f, fRed h hT (φ'.hom.toLinearMap f) = φ.hom.toLinearMap (fRed h hT f) := by
  by_cases hA : ∃ a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K,
    ∃ P : AmbientWeightTensorSpace (WFb W0) →ₗ[DworkFamily.St.Ql B.p] AmbientWeightTensorSpace (WFb W0), ∃ _ : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0,
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧ Continuous a ∧ IsPermV D W0 γ hγ P
  · obtain ⟨a, P, hP, h1, h2, h3⟩ := hA
    obtain ⟨φ', hφ'⟩ := e'
    obtain ⟨φ, hφ⟩ := e
    refine ⟨φ', φ, hφ', hφ, fun f => Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨g, rfl⟩ := gA_surjective a γ g
    show coefficientModuleReduction W0 h ((φ'.hom.toLinearMap f).1 (gA D a γ g)) = _
    rw [hφ' a P hP h1 h2 h3, hφ a P hP h1 h2 h3, reduction_baseChange]
    rfl
  · exact ⟨0, 0, fun a P hP h1 h2 h3 => absurd ⟨a, P, hP, h1, h2, h3⟩ hA,
      fun a P hP h1 h2 h3 => absurd ⟨a, P, hP, h1, h2, h3⟩ hA,
      fun f => map_zero (fRed h hT)⟩

theorem map_ringZpow_of_isUnit_map {R S : Type} [CommRing R] [CommRing S] (q : R →+* S) (hu : ∀ x, IsUnit (q x) → IsUnit x) (x : R) (e : ℤ) :
    q (ringZPow x e) = ringZPow (q x) e := by
  unfold ringZPow
  split_ifs
  · exact map_pow q _ _
  · rw [map_pow]
    congr 1
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [Ring.inverse_unit]
      exact (Ring.inverse_unit (Units.map q.toMonoidHom u)).symm
    · rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ (fun he => hx (hu x he)), map_zero]

end ArtinGaloisProofs.MinimalComplexReduction
