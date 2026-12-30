import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.SmoothVectorFunctions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem alternating_eq_zero_of_cons_eq_zero {k : ℕ} (f : Alt D V (k + 1)) (z : ComplexLieAlgebraCoordinates D) (h : ∀ X, f (Fin.cons z X) = 0) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D)
    (m : Fin (k + 1)) (hm : X m = z) : f X = 0 := by
  by_cases h0 : m = 0
  · subst h0; rw [← Fin.cons_self_tail X, hm, h]
  · have e := f.map_swap X (Ne.symm h0)
    have e' : X ∘ Equiv.swap 0 m = Fin.cons z (Fin.tail (X ∘ Equiv.swap 0 m)) := by
      conv_lhs => rw [← Fin.cons_self_tail (X ∘ Equiv.swap 0 m)]
      simp [hm]
    rw [e', h] at e
    exact neg_eq_zero.1 e.symm

theorem differential_central_of_horizontal {k : ℕ} (ω : Alt D V k) (hh : ∀ X m, X m = zV D j → ω X = 0) (hE : IsArchimedeanExtension D j σ ρi)
    (X : Fin k → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi k ω (Fin.cons (zV D j) X) ℓ x =
      dC D j (fun y => ℓ (ω X y)) (zV D j) x + dRho D ρi (zV D j) (ω X x) ℓ := by
  unfold diagonalChevalleyEilenbergValue
  have hp : chevalleyEilenbergPairTerm D k ω (Fin.cons (zV D j) X) x = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [chevalleyEilenbergPairTerm]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · rcases eq_or_ne a 0 with rfl | ha
        · rw [Fin.cons_zero, bracket_centralVector]
          rw [ω.map_coord_zero (i := 0) (by simp)]
          simp
        · have hb : 2 ≤ (b : ℕ) := by
            have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
            have := Fin.lt_def.1 hab
            omega
          cases k with
          | zero => exact absurd b.isLt (by omega)
          | succ k =>
            rw [hh _ (Fin.succ 0)]
            · simp
            · simp only [Fin.cons_succ, Fin.removeNth_apply]
              have e1 : Fin.succAbove (⟨(b : ℕ) - 1, by have := b.isLt; omega⟩ : Fin (k + 2)) 0 = 0 :=
                Fin.succAbove_ne_zero_zero (fun h => by have := congrArg Fin.val h; simp at this; omega)
              rw [e1, Fin.succAbove_ne_zero_zero ha, Fin.cons_zero]
      · rfl
  rw [hp, map_zero, add_zero, Fin.sum_univ_succ]
  have h0 : Fin.removeNth 0 (Fin.cons (zV D j) X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) = X := by simp
  rw [h0, Finset.sum_eq_zero fun i _ => ?_]
  · simp
  · cases k with
    | zero => exact i.elim0
    | succ k =>
      rw [hh _ 0 (by simp [Fin.removeNth_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)])]
      simp [dC, rightDerivative₃, ArtinGaloisProofs.drd.dRho_zero_v D j hE]

variable [FiniteDimensional ℂ V]

theorem central (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1))
    (hd : IsChevalleyEilenbergOnForms D j ρi U d) {k : ℕ} (ω : Om D j ρi U k) (hc : d k ω = 0)
    (hh : ∀ X m, X m = zV D j → (ω : Alt D V k) X = 0) (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) (t : ℝ) :
    ρi (cK D j t) ((ω : Alt D V k) X (x * cA D j t)) = (ω : Alt D V k) X x := by
  refine eq_of_forall_dual_eq₃ fun ℓ => ?_
  have h0 : ∀ (y : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V), HasDerivAt
      (fun s : ℝ => ℓ (ρi (cK D j s) ((ω : Alt D V k) X (y * cA D j s)))) 0 0 := fun y ℓ => by
    have h := rho_line D j hE ⟨(ω : Alt D V k) X, fun ℓ => ω.2.2.1 X ℓ⟩ y ℓ
    have e := hd k ω (Fin.cons (zV D j) X) y ℓ
    rw [hc, differential_central_of_horizontal D j _ hh hE X ℓ y] at e
    simpa [← e] using h
  have hall : ∀ s0 : ℝ, HasDerivAt (fun s : ℝ => ℓ (ρi (cK D j s) ((ω : Alt D V k) X (x * cA D j s)))) 0 s0 := fun s0 => by
    have h1 := h0 (x * cA D j s0) (ℓ ∘ₗ ρi (cK D j s0))
    have h2 := h1.scomp_of_eq s0 ((hasDerivAt_id s0).sub_const s0) (by simp)
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, LinearMap.comp_apply, id]
    rw [← Module.End.mul_apply, ← map_mul, ← cK_add_eq_mul, mul_assoc, auxiliaryMap_add, add_sub_cancel]
  have := is_const_of_deriv_eq_zero (fun s => (hall s).differentiableAt) (fun s => (hall s).deriv) t 0
  simpa [cK_zero_eq_one, cA_zero_eq_one] using this

def IsCentralHeight (U : Subgroup (FiniteAdelicGL₁₁ D)) (τ : RamanujanSelberg.G D.K D.N → ℝ) : Prop :=
  (∀ x, ContDiff ℝ ArtinGaloisProofs.drd.sm (fun Y : RealLieAlgebraCoordinates D j => τ (x * ex D j Y))) ∧
    (∀ x t, τ (x * cA D j t) = τ x + t) ∧ (∀ γ x, τ (rationalPointsToAdelic D γ * x) = τ x) ∧
    (∀ u ∈ U, ∀ h x, IsFinPartA D u h → τ (x * h) = τ x) ∧
    ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ x, τ (x * h) = τ x

theorem basic {wt : (D.K →+* ℂ) → Fin D.N → ℤ} (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi)
    {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : Lev D U Uw S) (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d)
    (τ : RamanujanSelberg.G D.K D.N → ℝ) (hτ : IsCentralHeight D j U τ) (hsq : DeRhamSqZero) (i : ℕ) {H : Type} [AddCommGroup H] [Module ℂ H]
    (cl : Om D j ρi U i → H)
    (hlin : ∀ (t : ℂ) v v', (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (∀ γ, DifferentialFormsRep D j ρi U i γ v' = v') →
      d i v' = 0 → cl (t • v + v') = t • cl v + cl v')
    (hker : ∀ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → ∀ k (u : Om D j ρi U k) (hk : k + 1 = i),
      (∀ γ, DifferentialFormsRep D j ρi U k γ u = u) → (hk ▸ d k u) = v → cl v = 0)
    (v : Om D j ρi U i) (hv : ∀ γ, DifferentialFormsRep D j ρi U i γ v = v) (hcv : d i v = 0) :
    ∃ ω : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω) ∧ d i ω = 0 ∧
      (∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → (ω : Alt D V i) X = 0) ∧ cl ω = cl v ∧
      ∀ X x t, ρi (cK D j t) ((ω : Alt D V i) X (x * cA D j t)) = (ω : Alt D V i) X x := by
  cases i with
  | zero => exact ⟨v, hv, hcv, fun X m => m.elim0, rfl, central D j hE d hd v hcv (fun X m => m.elim0)⟩
  | succ k =>
    let η : Om D j ρi U k := ⟨eta D j τ hE v, eta_mem D j τ hE v hτ.1 hτ.2.2.2.1 hτ.2.2.2.2⟩
    have hη : ∀ γ, DifferentialFormsRep D j ρi U k γ η = η := fun γ =>
      Subtype.ext (eta_LT D j τ hE v γ (congrArg Subtype.val (hv γ)) hτ.2.2.1)
    have hadd : ∀ n (a b : Om D j ρi U n), d n (a + b) = d n a + d n b := fun n a b => by
      refine Subtype.ext (AlternatingMap.ext fun X => funext fun x => eq_of_forall_dual_eq₃ fun ℓ => ?_)
      show ℓ ((d n (a + b) : Alt D V (n + 1)) X x) = ℓ ((d n a : Alt D V (n + 1)) X x + (d n b : Alt D V (n + 1)) X x)
      rw [map_add, hd n, hd n, hd n]
      exact ArtinGaloisProofs.drd.chevalleyEilenbergValue_add_form D j hE _ _ _ a.2 b.2 (fun _ _ => rfl) X ℓ x
    have hdη : ∀ γ, DifferentialFormsRep D j ρi U (k + 1) γ (d k η) = d k η := fun γ => by
      refine Subtype.ext (AlternatingMap.ext fun X => funext fun x => eq_of_forall_dual_eq₃ fun ℓ => ?_)
      show ℓ ((d k η : Alt D V (k + 1)) X ((rationalPointsToAdelic D γ)⁻¹ * x)) = _
      rw [hd k, hd k, ← ArtinGaloisProofs.drd.chevalleyEilenbergValue_leftTranslate D j (η : Alt D V k) γ X ℓ x, show ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) k γ (η : Alt D V k) = η from congrArg Subtype.val (hη γ)]
    have hddη : d (k + 1) (d k η) = 0 := hsq D j wt σ ρi hW hE U Uw S hL d hd k η
    let ω : Om D j ρi U (k + 1) := v - d k η
    have hsum : v = d k η + ω := Subtype.ext (add_sub_cancel (d k η : Alt D V (k + 1)) (v : Alt D V (k + 1))).symm
    have hω : ∀ γ, DifferentialFormsRep D j ρi U (k + 1) γ ω = ω := fun γ => by
      refine Subtype.ext ?_
      show ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) (k + 1) γ ((v : Alt D V (k + 1)) - (d k η : Alt D V (k + 1))) = (v : Alt D V (k + 1)) - (d k η : Alt D V (k + 1))
      rw [map_sub]
      exact congrArg₂ (· - ·) (congrArg Subtype.val (hv γ)) (congrArg Subtype.val (hdη γ))
    have hcω : d (k + 1) ω = 0 := by
      have := congrArg (d (k + 1)) hsum
      rw [hadd, hcv, hddη, zero_add] at this
      exact this.symm
    have hhor : ∀ X, (ω : Alt D V (k + 1)) (Fin.cons (zV D j) X) = 0 := fun X => funext fun x => eq_of_forall_dual_eq₃ fun ℓ => by
      show ℓ ((v : Alt D V (k + 1)) (Fin.cons (zV D j) X) x - (d k η : Alt D V (k + 1)) (Fin.cons (zV D j) X) x) = ℓ 0
      rw [map_sub, map_zero, hd k, differential_central_of_horizontal D j _ (eta_eq_zero_of_centralDirection D j τ hE v) hE X ℓ x, eta_apply]
      exact sub_eq_zero.2 (Lie_Ih D j τ hE hτ.1 hτ.2.1 (centralContraction D j v X) x ℓ).symm
    refine ⟨ω, hω, hcω, fun X m c hc => ?_, ?_,
      central D j hE d hd ω hcω (alternating_eq_zero_of_cons_eq_zero D _ _ hhor)⟩
    · have e : X = Function.update X m (c • zV D j) := by rw [← hc, Function.update_eq_self]
      rw [e, AlternatingMap.map_update_smul, alternating_eq_zero_of_cons_eq_zero D _ _ hhor (Function.update X m (zV D j)) m (by simp), smul_zero]
    · have h0 : cl (d k η) = 0 := hker (d k η) hdη hddη k η rfl hη rfl
      have h1 := hlin 1 (d k η) ω hdη hddη hω hcω
      rw [one_smul, one_smul, h0, zero_add, ← hsum] at h1
      exact h1.symm

end ArtinGaloisProofs.CentralOneFormRepresentative
