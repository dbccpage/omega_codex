import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.ShuffleCount
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.FormIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.TopPairing
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.OmegaSignIdentity
open ArtinGalois.Z ArtinGaloisProofs.KernelOperatorEquivariance

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ProductBasisVectors : X.ι ⊕ X.ι → X.H × X.H := Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i))

def KernelSummandOfAssignment (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (π : ShuffleSlots (Fin X.q') (Fin X.q) X.ι → X.ι ⊕ X.ι) : ℂ :=
  X.dlog x (ProductBasisVectors X (π (.inl ()))).1 *
    (Matrix.of fun i j : X.ι => X.du x x' l (ProductBasisVectors X (π (.inr (.inr (.inl i))))) j.1 j.2.1 j.2.2).det *
    (α (fun i => (ProductBasisVectors X (π (.inr (.inl i)))).1) ⬝ᵥ X.Q x x' l *ᵥ β fun i => (ProductBasisVectors X (π (.inr (.inr (.inr i))))).2)

def thetaPermutationSum (x x' : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (v : Fin X.q → X.H) : X.δ → ℂ :=
  ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' l (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' l *ᵥ β fun i => (w (.inr i)).2

def ex (x x' : X.H) (l : GL (Fin N) K) : ℂ := cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace)
def cO : ℂ := (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹
def setupShuffleSign : ℤˣ := shuffleSign X.b₀ X.b₂

theorem omI_eq (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (z : X.Z) :
    ArtinGalois.QuotientStokesForms.omI X φ η x a v z =
      cO X • ∑' l, (φ (a⁻¹ * iK K N l * z.2.out).val * ex X x z.1 l) • thetaPermutationSum X x z.1 l (η z.1 z.2.out) v := rfl

theorem dlog_zero (x : X.H) : X.dlog x 0 = 0 := by
  unfold Setup.dlog
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : hm ((0 : X.H) σ) = 0 := by ext a b; simp [hm]
  rw [this, Matrix.mul_zero, Matrix.trace_zero]

theorem exists_inl_of_Fk_ne_zero (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (π : ShuffleSlots (Fin X.q') (Fin X.q) X.ι → X.ι ⊕ X.ι) (h : KernelSummandOfAssignment X x x' l α β π ≠ 0) :
    (∃ i, π (.inl ()) = .inl i) ∧ ∀ j, ∃ i, π (.inr (.inl j)) = .inl i := by
  constructor
  · rcases hπ : π (.inl ()) with i | k
    · exact ⟨i, rfl⟩
    · exfalso; apply h
      have : (ProductBasisVectors X (π (.inl ()))).1 = 0 := by rw [hπ]; rfl
      simp only [KernelSummandOfAssignment, this, dlog_zero, zero_mul]
  · intro j
    rcases hπ : π (.inr (.inl j)) with i | k
    · exact ⟨i, rfl⟩
    · exfalso; apply h
      have : α (fun i => (ProductBasisVectors X (π (.inr (.inl i)))).1) = 0 :=
        α.map_coord_zero j (by simp only [hπ]; rfl)
      simp only [KernelSummandOfAssignment, this, zero_dotProduct, mul_zero]

theorem dot_sum {ι : Type} [Fintype ι] (c : X.δ → ℂ) (f : ι → X.δ → ℂ) : c ⬝ᵥ ∑ t, f t = ∑ t, c ⬝ᵥ f t := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem EvW (ρ : Equiv.Perm (TT (Fin X.q') (Fin X.q))) (r : RemainingSlots (Fin X.q) X.ι) :
    ProductBasisVectors X (ShuffleRemainderMap X.b₀ ρ r) = Sum.elim (fun i => (0, X.e i)) (fun i => (X.e (X.b₀ (ρ (.inr (.inr i)))), 0)) r := by
  rcases r with _ | _ <;> rfl

theorem ker_eq (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l α β = ((setupShuffleSign X : ℤ) : ℂ) * topPairingFun X x α (fun v => (cO X * ex X x x' l) • thetaPermutationSum X x x' l β v) := by
  have hs := shuffle X.b₀ X.b₂ (KernelSummandOfAssignment X x x' l α β) (exists_inl_of_Fk_ne_zero X x x' l α β)
  have hL : X.ker x x' l α β = ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      ex X x x' l * kS X.b₂ (KernelSummandOfAssignment X x x' l α β) := by
    unfold Setup.ker kS
    congr 1
    refine Eq.trans ?_ (sum_sign_bridge (fun a b => Classical.propDecidable (a = b)) _ inferInstance _ _)
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only
    rw [mul_assoc, mul_assoc]
    simp only [KernelSummandOfAssignment, ProductBasisVectors]
    ring
  have key : ∀ ρ τ, KernelSummandOfAssignment X x x' l α β (ShuffleAssignment X.b₀ ρ τ) = X.dlog x (X.e (X.b₀ (ρ (.inl ())))) *
      (Matrix.of fun i j : X.ι => X.du x x' l (Sum.elim (fun i => (0, X.e i))
        (fun i => (X.e (X.b₀ (ρ (.inr (.inr i)))), 0)) (τ (.inl i))) j.1 j.2.1 j.2.2).det *
      (α (fun i => X.e (X.b₀ (ρ (.inr (.inl i))))) ⬝ᵥ X.Q x x' l *ᵥ β fun i => (Sum.elim (fun i => (0, X.e i))
        (fun i => (X.e (X.b₀ (ρ (.inr (.inr i)))), 0)) (τ (.inr i))).2) := by
    intro ρ τ
    simp only [KernelSummandOfAssignment, ShuffleAssignment, EvW]
    rfl
  have hR : topPairingFun X x α (fun v => (cO X * ex X x x' l) • thetaPermutationSum X x x' l β v) =
      ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * (cO X * ex X x x' l) *
        ∑ ρ : Equiv.Perm (TT (Fin X.q') (Fin X.q)), ∑ τ : Equiv.Perm (RemainingSlots (Fin X.q) X.ι),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * KernelSummandOfAssignment X x x' l α β (ShuffleAssignment X.b₀ ρ τ) := by
    unfold topPairingFun
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [thetaPermutationSum, dotProduct_smul, smul_eq_mul, dot_sum, Finset.mul_sum, key]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  unfold setupShuffleSign
  rw [hL, hR, hs]
  have hε : ((shuffleSign X.b₀ X.b₂ : ℤ) : ℂ) * ((shuffleSign X.b₀ X.b₂ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [Fintype.card_fin]
  have h1 : ((X.q'.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (((Fintype.card X.ι).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((X.q.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  unfold cO
  push_cast
  field_simp
  linear_combination (-(ex X x x' l * kS X.b₂ (KernelSummandOfAssignment X x x' l α β))) * hε

end X
end ArtinGaloisProofs.OmegaSignIdentity
