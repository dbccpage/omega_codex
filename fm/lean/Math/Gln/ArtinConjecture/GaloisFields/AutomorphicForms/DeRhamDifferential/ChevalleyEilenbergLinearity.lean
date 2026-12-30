import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.ChevalleyEilenbergHorizontal
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem smooth_fun_add₂ {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) : IsSmoothAtInfinity₂ D j (fun x => F x + G x) :=
  fun x0 => (hF x0).add (hG x0)

theorem smooth_const_mul_adelic (c : ℂ) {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) : IsSmoothAtInfinity₂ D j (fun x => c * F x) :=
  fun x0 => contDiff_const.mul (hF x0)

theorem smooth_finset_sum_adelic {ι' : Type} (s : Finset ι') {F : ι' → RamanujanSelberg.G D.K D.N → ℂ} (h : ∀ i ∈ s, IsSmoothAtInfinity₂ D j (F i)) :
    IsSmoothAtInfinity₂ D j (fun x => ∑ i ∈ s, F i x) :=
  fun x0 => ContDiff.sum fun i hi => h i hi x0

theorem smooth_ite_adelic (p : Prop) [Decidable p] {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) :
    IsSmoothAtInfinity₂ D j (fun x => if p then F x else 0) := by
  by_cases hp : p
  · simp only [hp, if_true]; exact hF
  · simp only [hp, if_false]; exact fun _ => contDiff_const

section props
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

def derivedActionFunctional (hE : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) : Module.Dual ℂ V where
  toFun v := dRho D ρi Z v ℓ
  map_add' v v' := dRho_add_v D j hE Z v v' ℓ
  map_smul' c v := dRho_smul_v D j hE Z c v ℓ

theorem smooth_ceR (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n)
    (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) :
    IsSmoothAtInfinity₂ D j (fun x => diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x) := by
  unfold diagonalChevalleyEilenbergValue
  refine smooth_fun_add₂ D j (smooth_finset_sum_adelic D j _ fun i _ => smooth_const_mul_adelic D j _ (smooth_fun_add₂ D j
    (smooth_dC₂ D j _ (hω.2.1 _ ℓ) _) (hω.2.1 _ (derivedActionFunctional D j hE (X i) ℓ)))) ?_
  cases n with
  | zero => simp only [chevalleyEilenbergPairTerm, map_zero]; exact fun _ => contDiff_const
  | succ k =>
    simp only [chevalleyEilenbergPairTerm, map_sum, apply_ite, map_zero, map_smul, smul_eq_mul]
    exact smooth_finset_sum_adelic D j _ fun i _ => smooth_finset_sum_adelic D j _ fun m _ => smooth_ite_adelic D j _ (smooth_const_mul_adelic D j _ (hω.2.1 _ ℓ))

theorem dR_mul_right_invariant {F : RamanujanSelberg.G D.K D.N → ℂ} {h : RamanujanSelberg.G D.K D.N} (hc : ∀ Y, ex D j Y * h = h * ex D j Y)
    (hF : ∀ y, F (y * h) = F y) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) : rightDerivative₃ D j F W (x * h) = rightDerivative₃ D j F W x := by
  unfold rightDerivative₃
  congr 2
  funext Y
  rw [mul_assoc, ← hc, ← mul_assoc, hF]

theorem dC_mul_right_invariant {F : RamanujanSelberg.G D.K D.N → ℂ} {h : RamanujanSelberg.G D.K D.N} (hc : ∀ Y, ex D j Y * h = h * ex D j Y)
    (hF : ∀ y, F (y * h) = F y) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) : dC D j F Z (x * h) = dC D j F Z x := by
  unfold dC; rw [dR_mul_right_invariant D j hc hF, dR_mul_right_invariant D j hc hF]

theorem exp_commute_of_isFinPartA {u : FiniteAdelicGL₁₁ D} {h : RamanujanSelberg.G D.K D.N} (hh : IsFinPartA D u h) (Y : RealLieAlgebraCoordinates D j) :
    ex D j Y * h = h * ex D j Y := by
  refine fin_comm D (ex_fin D j Y) ?_
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, Matrix.one_apply]
  exact (hh a b).1

theorem chevalleyEilenbergValue_mul_finitePart {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U)
    (h : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) : diagonalChevalleyEilenbergValue D j ρi n ω X ℓ (x * h) = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := by
  have e : ∀ X' y, ω X' (y * h) = ω X' y := fun X' y => hω.2.2.1 X' u hu h y hh
  unfold diagonalChevalleyEilenbergValue
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [dC_mul_right_invariant D j (exp_commute_of_isFinPartA D j hh) (fun y => by simp only [e]), e]
  · cases n with
    | zero => rfl
    | succ k => simp only [chevalleyEilenbergPairTerm, e]

theorem chevalleyEilenbergValue_leftTranslate {n : ℕ} (ω : Alt D V n) (γ : GL (Fin D.N) D.K)
    (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n (ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) n γ ω) X ℓ x = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ ((rationalPointsToAdelic D γ)⁻¹ * x) := by
  have e : ∀ X' y, (ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) n γ ω) X' y = ω X' ((rationalPointsToAdelic D γ)⁻¹ * y) := fun _ _ => rfl
  unfold diagonalChevalleyEilenbergValue
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    congr 2
    unfold dC rightDerivative₃
    simp only [mul_assoc]
  · cases n with
    | zero => rfl
    | succ k => simp only [chevalleyEilenbergPairTerm, e]

theorem chevalleyEilenbergValue_add_form (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω ω' ω'' : Alt D V n)
    (hω : ω ∈ Om D j ρi U n) (hω' : ω' ∈ Om D j ρi U n) (hs : ∀ X' y, ω'' X' y = ω X' y + ω' X' y)
    (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω'' X ℓ x = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x + diagonalChevalleyEilenbergValue D j ρi n ω' X ℓ x := by
  have hp : ℓ (chevalleyEilenbergPairTerm D n ω'' X x) = ℓ (chevalleyEilenbergPairTerm D n ω X x) + ℓ (chevalleyEilenbergPairTerm D n ω' X x) := by
    rw [← map_add]; congr 1
    cases n with
    | zero => simp [chevalleyEilenbergPairTerm]
    | succ k =>
      simp only [chevalleyEilenbergPairTerm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [smul_add, hs]
  have h1 : ∀ i : Fin (n + 1), dC D j (fun y => ℓ (ω'' (Fin.removeNth i X) y)) (X i) x =
      dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x +
        dC D j (fun y => ℓ (ω' (Fin.removeNth i X) y)) (X i) x := by
    intro i
    rw [← complexDeriv_fun_add D j (hω.2.1 _ ℓ) (hω'.2.1 _ ℓ)]
    congr 1; funext y; rw [hs, map_add]
  unfold diagonalChevalleyEilenbergValue
  rw [hp, add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, hs, dRho_add_v D j hE]
  ring

theorem chevalleyEilenbergValue_smul_form (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (c : ℂ) (ω ω'' : Alt D V n)
    (hω : ω ∈ Om D j ρi U n) (hs : ∀ X' y, ω'' X' y = c • ω X' y) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω'' X ℓ x = c * diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := by
  have hp : ℓ (chevalleyEilenbergPairTerm D n ω'' X x) = c * ℓ (chevalleyEilenbergPairTerm D n ω X x) := by
    rw [← smul_eq_mul, ← map_smul]; congr 1
    cases n with
    | zero => simp [chevalleyEilenbergPairTerm]
    | succ k =>
      simp only [chevalleyEilenbergPairTerm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [smul_comm c, hs]
  have h1 : ∀ i : Fin (n + 1), dC D j (fun y => ℓ (ω'' (Fin.removeNth i X) y)) (X i) x =
      c * dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x := by
    intro i
    rw [← complexDeriv_const_mul D j (hω.2.1 _ ℓ)]
    congr 1; funext y; rw [hs, map_smul, smul_eq_mul]
  unfold diagonalChevalleyEilenbergValue
  rw [hp, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, hs, dRho_smul_v D j hE]
  ring

theorem chevalleyEilenbergValue_add_dual (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n)
    (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ ℓ' : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω X (ℓ + ℓ') x = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x + diagonalChevalleyEilenbergValue D j ρi n ω X ℓ' x := by
  have h1 : ∀ i : Fin (n + 1), dC D j (fun y => (ℓ + ℓ') (ω (Fin.removeNth i X) y)) (X i) x =
      dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x +
        dC D j (fun y => ℓ' (ω (Fin.removeNth i X) y)) (X i) x :=
    fun i => complexDeriv_fun_add D j (hω.2.1 _ ℓ) (hω.2.1 _ ℓ') _ _
  unfold diagonalChevalleyEilenbergValue
  rw [LinearMap.add_apply, add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, dRho_add_l D j hE]
  ring

theorem chevalleyEilenbergValue_smul_dual (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n)
    (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (c : ℂ) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω X (c • ℓ) x = c * diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := by
  have h1 : ∀ i : Fin (n + 1), dC D j (fun y => (c • ℓ) (ω (Fin.removeNth i X) y)) (X i) x =
      c * dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x :=
    fun i => complexDeriv_const_mul D j (hω.2.1 _ ℓ) c _ _
  unfold diagonalChevalleyEilenbergValue
  rw [LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, dRho_smul_l D j hE]
  ring

end props

end ArtinGaloisProofs.drd
