import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.Estimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}

def riemann (𝔰 : Stage Q K F) (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) (m : ℕ) : ℂ_[p] :=
  ∑ c : Dir K N N → Fin (𝔰.j ^ (2 * m)),
    let ξ : SquareMatrix₁₃ N K := ∑ d, ((c d : ℕ) / (𝔰.j : ℚ) ^ m) • single d.1 d.2.1 (integralBasis K d.2.2)
    if 𝔰.pt l ξ ∈ Y then
      (𝔰.j : ℂ_[p]) ^ (N * padicValRat 𝔰.j (Algebra.norm ℚ ξ.det) - m * Fintype.card (Dir K N N)) * 𝔰.e (Algebra.trace ℚ K (ξ * l).trace) else 0

theorem fourier_spec (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) (l : SquareMatrix₁₃ N K) :
    ∀ᶠ m : ℕ in atTop, ((𝔰.fourier Y l : Witt p) : ℂ_[p]) = riemann 𝔰 Y l m := by
  obtain ⟨m₀, hsupp, hconst⟩ := core 𝔰 h l
  have hj𝕜 : (𝔰.j : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 𝔰.prime.ne_zero
  have hev := gridSum_eventually 𝔰.j 𝔰.prime hj𝕜 (fval 𝔰 Y l) m₀ hsupp hconst
  have heq : ∀ m, riemann 𝔰 Y l m = gridSum 𝔰.j (fval 𝔰 Y l) m := fun m => by
    unfold riemann gridSum
    refine Finset.sum_congr rfl fun c _ => ?_
    change (if 𝔰.pt l (xi (gridPt 𝔰.j m fun d => (c d : ℕ))) ∈ Y then
      (𝔰.j : ℂ_[p]) ^ ((N : ℤ) * padicValRat 𝔰.j (Algebra.norm ℚ (xi (gridPt 𝔰.j m fun d => (c d : ℕ))).det) - (m : ℤ) * Fintype.card (Dir K N N)) *
        𝔰.e (Algebra.trace ℚ K (xi (gridPt 𝔰.j m fun d => (c d : ℕ)) * l).trace) else 0) = _
    unfold fval
    split_ifs
    · rw [zpow_sub₀ hj𝕜, _root_.zpow_neg]; ring
    · rw [mul_zero]
  have hmem : gridSum 𝔰.j (fval 𝔰 Y l) m₀ ∈ Witt p :=
    Subring.sum_mem _ fun c _ => mul_mem (zpow_mem_witt 𝔰 _) (fval_mem_witt 𝔰 Y l _)
  have hex : ∃ w : Witt p, ∀ᶠ m : ℕ in atTop, (w : ℂ_[p]) = riemann 𝔰 Y l m :=
    ⟨⟨_, hmem⟩, (eventually_ge_atTop m₀).mono fun m hm => by rw [heq, hev m hm]⟩
  exact Classical.epsilon_spec hex

end ArtinAllFieldsProofs.AdelicMatrixGridSums
