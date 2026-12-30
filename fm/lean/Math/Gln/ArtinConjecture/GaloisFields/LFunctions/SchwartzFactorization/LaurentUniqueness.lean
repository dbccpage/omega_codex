import Gln.ArtinConjecture.GaloisFields.LFunctions.SchwartzFactorization.Defs
set_option autoImplicit false
open MeasureTheory Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.z6fact2

theorem eq_zero_of_invariant_pairing_left {x : LF} {n : ℕ} {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (hB : B ≠ 0)
    (hBi : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) (v : σ.V) (hv : ∀ b, B v b = 0) : v = 0 := by
  let S : Subrepresentation σ.π :=
    ⟨{ carrier := {w | ∀ b, B w b = 0}
       add_mem' := fun {a c} ha hc b => by simp [ha b, hc b]
       zero_mem' := fun b => by simp
       smul_mem' := fun r w hw b => by simp [hw b] }, by
      intro g w hw b
      have h1 : τ.π g (τ.π g⁻¹ b) = b := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have := hBi g w (τ.π g⁻¹ b)
      rw [h1] at this
      show B (σ.π g w) b = 0
      rw [this]; exact hw _⟩
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
  · have hvS : v ∈ S := hv
    rw [h] at hvS
    exact (Submodule.mem_bot ℂ).1 hvS
  · exfalso; apply hB; ext a b
    have haS : a ∈ S := by rw [h]; exact Submodule.mem_top
    exact haS b

theorem sep {x : LF} {n : ℕ} {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (hB : B ≠ 0)
    (hBi : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) {X : Type} [AddCommGroup X] [Module ℂ X]
    (w : σ.V ⊗[ℂ] X) (hw : ∀ b, TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) w = 0) :
    w = 0 := by
  let 𝒞 := Module.Free.chooseBasis ℂ X
  apply (TensorProduct.equivFinsuppOfBasisRight 𝒞).injective
  rw [map_zero]; ext j
  apply eq_zero_of_invariant_pairing_left B hB hBi
  intro b
  have key : ∀ w : σ.V ⊗[ℂ] X, B (TensorProduct.equivFinsuppOfBasisRight 𝒞 w j) b =
      𝒞.coord j (TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v y => simp [mul_comm]
    | add w1 w2 h1 h2 => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, h1, h2]
  rw [key, hw, map_zero]

theorem q_gt (x : LF) : 1 < x.q := by
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  show 1 < Ideal.absNorm x.v.asIdeal
  omega

theorem det_decomp (x : LF) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (y : x.Kˣ) :
    ∃ (u : x.Kˣ) (d : ℤ), ‖u.val‖ = 1 ∧ y = u * ϖ ^ d := by
  have hy : Valued.v y.val ≠ 0 := by simp
  set e := WithZero.log (Valued.v y.val)
  refine ⟨y * ϖ ^ e, -e, ?_, by rw [mul_assoc, ← _root_.zpow_add]; simp⟩
  have hv : Valued.v ((y * ϖ ^ e : x.Kˣ) : x.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
    unfold RamanujanSelberg.Unif at hϖ
    rw [hϖ, ← WithZero.exp_log hy, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp [e]
  apply le_antisymm
  · exact (Valued.toNormedField.norm_le_one_iff).2 hv.le
  · exact (Valued.toNormedField.one_le_norm_iff).2 hv.ge

theorem laurent_eq (q : ℝ) (hq : 1 < q) (f : ℤ →₀ ℂ) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → (f.sum fun k r => r * (q : ℂ) ^ (-(k * s))) = 0) : f = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ f.support, -(N : ℤ) ≤ k := by
    refine ⟨(f.support.sup fun k => (-k).toNat), fun k hk => ?_⟩
    have : (-k).toNat ≤ f.support.sup fun k => (-k).toNat := Finset.le_sup (f := fun k => (-k).toNat) hk
    omega
  let p : ℂ[X] := f.sum fun k r => C r * X ^ (k + N).toNat
  have hq0 : (0 : ℂ) ≠ (q : ℂ) := by exact_mod_cast (by linarith : (0:ℝ) ≠ q)
  have heval : ∀ j : ℕ, p.eval (((q : ℂ) ^ j)⁻¹) = ((q : ℂ) ^ j)⁻¹ ^ N *
      (f.sum fun k r => r * (q : ℂ) ^ (-(k * (j : ℂ)))) := by
    intro j
    simp only [p, Finsupp.sum, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := hN k hk
    have e1 : (-((k : ℂ) * (j : ℂ))) = ((-(k * j) : ℤ) : ℂ) := by push_cast; ring
    rw [e1, Complex.cpow_intCast]
    have hqj : ((q : ℂ) ^ j) ≠ 0 := pow_ne_zero _ hq0.symm
    have e2 : (((q : ℂ) ^ j)⁻¹) ^ (k + N).toNat = (((q : ℂ) ^ j)⁻¹) ^ ((k + N : ℤ)) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [e2, zpow_add₀ (inv_ne_zero hqj), zpow_natCast]
    have e3 : (q : ℂ) ^ (-(k * (j : ℤ))) = (((q : ℂ) ^ j)⁻¹) ^ k := by
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul]; ring_nf
    rw [e3]; ring
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    obtain ⟨J, hJ⟩ := exists_nat_gt c
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((q : ℂ) ^ (j + J))⁻¹) ?_ ?_
    · intro a b hab
      simp only [inv_inj] at hab
      have := congrArg norm hab
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < q)] at this
      have := pow_right_injective₀ (by linarith : (0:ℝ) < q) (by linarith : q ≠ 1) this
      omega
    · intro j
      show IsRoot p _
      rw [IsRoot, heval, h]; · simp
      simp; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  ext k
  by_cases hk : k ∈ f.support
  · have hc := congrArg (fun p : ℂ[X] => p.coeff (k + N).toNat) hp
    simp only [p, Finsupp.sum, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro k' hk' hne
      have := hN k' hk'; have := hN k hk
      rw [if_neg]; omega
    · intro h'; exact absurd hk h'
  · simpa using hk
end ArtinGaloisProofs.z6fact2
