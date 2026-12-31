import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.MatrixCoefficients
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.NotFinite
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LarsenInfiniteImage
open LarsenMatrixCoefficients
variable {E : Type} [Field E] [CharZero E] {G : Type} [Group G]

theorem avg [Fintype G] {ι : Type} [Fintype ι] [DecidableEq ι] (σ : G →* Matrix ι ι E) :
    ∑ g, (σ g).trace * (σ g⁻¹).trace = Fintype.card G * Module.finrank E (Subalgebra.centralizer E (Set.range σ)) := by
  let τ : Representation E G (Matrix ι ι E) :=
    { toFun := fun g => LinearMap.mulLeftRight E (σ g, σ g⁻¹)
      map_one' := by ext1 X; simp
      map_mul' := fun g h => by refine LinearMap.ext fun X => ?_; simp [mul_assoc] }
  have h0 : (Nat.card G : E) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let _ := invertibleOfNonzero h0
  have h1 := τ.card_inv_mul_sum_char_eq_finrank
  have h2 : τ.invariants = (Subalgebra.centralizer E (Set.range σ)).toSubmodule := by
    ext X
    rw [Representation.mem_invariants, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    refine forall_congr' fun g => ?_
    show σ g * X * σ g⁻¹ = X ↔ _
    constructor
    · intro h; conv_rhs => rw [← h, mul_assoc, ← map_mul]
      simp
    · intro h; rw [h, mul_assoc, ← map_mul]; simp
  have h3 : ∀ g, τ.character g = (σ g).trace * (σ g⁻¹).trace := by
    intro g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace E (Matrix.stdBasis E ι ι), trace, trace, trace, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single]
    have : ∀ M : Matrix ι ι E, (Matrix.stdBasis E ι ι).repr M (a, b) = M a b := fun M => by simp [stdBasis]
    rw [this]
    show (σ g * single a b 1 * σ g⁻¹ : Matrix ι ι E) a b = _
    simp [Matrix.mul_apply, single, ite_and]
  rw [h2, Subalgebra.finrank_toSubmodule] at h1
  rw [← h1, Fintype.card_eq_nat_card, mul_inv_cancel_left₀ h0]
  simp [h3]

theorem not_fin (io : E →+* ℂ) {N : ℕ} {d : Fin N → ℕ} (ρ : (i : Fin N) → G →* Matrix (Fin (d i)) (Fin (d i)) E) (i : Fin N)
    (hr : ∀ k ≤ 12, Module.finrank E (Subalgebra.centralizer E (Set.range (wd ρ fun _ : Fin k => i))) = k.factorial) :
    ¬ Finite (G ⧸ (ρ i).ker) := by
  intro hf
  have := Fintype.ofFinite (G ⧸ (ρ i).ker)
  let ρ' := QuotientGroup.lift (ρ i).ker (ρ i) le_rfl
  let ρc := (io.mapMatrix : Matrix (Fin (d i)) (Fin (d i)) E →+* _).toMonoidHom.comp ρ'
  have hc : ∀ g, (ρc g).trace = io (ρ' g).trace := fun g => (AddMonoidHom.map_trace io _).symm
  refine LogSumLowerBound.core ρc fun k hk => ?_
  let σ := QuotientGroup.lift (ρ i).ker (wd ρ fun _ : Fin k => i) (by
    intro g hg
    have : ρ i g = ρ i 1 := by rw [map_one]; exact hg
    show _ = 1
    rw [← map_one (wd ρ fun _ : Fin k => i)]
    simp only [wd, MonoidHom.coe_mk, OneHom.coe_mk, this])
  have h1 : Set.range σ = Set.range (wd ρ fun _ : Fin k => i) := by
    rw [← (QuotientGroup.mk_surjective (s := (ρ i).ker)).range_comp σ]; rfl
  have h2 : ∀ g, (σ g).trace = (ρ' g).trace ^ k := by
    intro g
    induction g using QuotientGroup.induction_on with
    | H g =>
      show ∑ u : Fin k → Fin (d i), ∏ s, ρ i g (u s) (u s) = (∑ a, ρ i g a a) ^ k
      rw [Fintype.sum_pow]
  have h3 := congrArg io (avg σ)
  rw [h1, hr k hk] at h3
  simp only [h2, map_sum, map_mul, map_pow, ← hc, LogSumLowerBound.tr_inv, ← mul_pow, Complex.mul_conj, map_natCast, Complex.normSq_eq_norm_sq] at h3
  simp only [pow_mul]
  exact_mod_cast h3
end PadicSections.G.FunctionFieldLanglands.LarsenInfiniteImage
