import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [Fact p.Prime] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem nullColMatrix_val_nsmul {J : Type} (Z : nullColMatrix Cb J) (n : ℕ) : (n • Z).1 = n • Z.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, nullColMatrix_val_add, ih, succ_nsmul]

theorem matrixSupNorm_cocycle_pow_prime_pow_sub_le (TD : CyclotomicTiltData p Cb) {J : Type} [Nonempty J]
    (hEm : normFieldLevelProps p TD) (descentField2 : gammaActionOnNormField p TD) (hit : charPIterateSubOne p)
    (m u : ℕ) (γ : baseGaloisGroup p) (hm : 1 ≤ m) (hγ : cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]))
    (Ut : baseGaloisGroup p → J → J → Cb) (hUt : ∀ n : ℕ, isNullColMatrix (Ut (γ ^ n)))
    (hU0 : Ut 1 = infiniteIdentityMatrix)
    (hcoc : ∀ n : ℕ, Ut (γ ^ (n + 1)) = tsumMatrixMul (Ut γ) (fun i j => γ • Ut (γ ^ n) i j))
    (g Y : J → J → Cb) (hg : isNullColMatrix g) (hg1 : matrixSupNorm g ≤ 1) (hY : isNullColMatrix Y)
    (hYE : ∀ i j, Y i j ∈ normFieldLevel p TD m) (hY1 : matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ)⁻¹)
    (hrel : tsumMatrixMul (Ut γ) (fun i j => γ • g i j) = tsumMatrixMul g Y) :
    ∀ k : ℕ, matrixSupNorm (tsumMatrixMul (Ut (γ ^ (p ^ k))) (fun i j => γ ^ (p ^ k) • g i j) - g) ≤
      (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
  classical
  letI : MulSemiringAction (baseGaloisGroup p) (nullColMatrix Cb J) := nullColMatrixAction (baseGaloisGroup p) TD.isom
  have hact : ∀ (σ : baseGaloisGroup p) (a : nullColMatrix Cb J), (σ • a).1 = fun i j => σ • a.1 i j :=
    fun _ _ => rfl
  obtain ⟨h0E, h1E, hopE, -⟩ := hEm m hm
  obtain ⟨-, hγE, hγc⟩ := descentField2 m u γ hm hγ
  set E := normFieldLevel p TD m with hEdef
  have hEcl : IsClosed E := isClosed_closure
  let ut : ℕ → nullColMatrix Cb J := fun n => ⟨Ut (γ ^ n), hUt n⟩
  let gM : nullColMatrix Cb J := ⟨g, hg⟩
  let YM : nullColMatrix Cb J := ⟨Y, hY⟩
  let T : nullColMatrix Cb J →+ nullColMatrix Cb J :=
    AddMonoidHom.mk' (fun Z => YM * (γ • Z)) (fun a b => by rw [smul_add, mul_add])
  have hTdef : ∀ Z, T Z = YM * (γ • Z) := fun _ => rfl
  have hut0 : ut 0 = 1 := by
    apply Subtype.ext
    show Ut (γ ^ 0) = infiniteIdentityMatrix
    rw [pow_zero, hU0]
  have hut : ∀ n, ut (n + 1) = ut 1 * (γ • ut n) := by
    intro n; apply Subtype.ext
    show Ut (γ ^ (n + 1)) = tsumMatrixMul (Ut (γ ^ 1)) (fun i j => γ • Ut (γ ^ n) i j)
    rw [pow_one]; exact hcoc n
  have hrelM : ut 1 * (γ • gM) = gM * YM := by
    apply Subtype.ext
    show tsumMatrixMul (Ut (γ ^ 1)) (fun i j => γ • g i j) = tsumMatrixMul g Y
    rw [pow_one]; exact hrel
  have hclaim : ∀ n, ut n * (γ ^ n • gM) = gM * (⇑T)^[n] 1 := by
    intro n
    induction n with
    | zero => rw [hut0, pow_zero, one_smul, one_mul, Function.iterate_zero_apply, mul_one]
    | succ n ih =>
      rw [hut n, Function.iterate_succ_apply', pow_succ', mul_smul, mul_assoc, ← smul_mul', ih,
        smul_mul', ← mul_assoc, hrelM, mul_assoc, hTdef]
  let A : AddSubgroup (nullColMatrix Cb J) :=
    { carrier := {Z | ∀ i j, Z.1 i j ∈ E}
      zero_mem' := fun i j => by rw [nullColMatrix_val_zero]; exact h0E
      add_mem' := fun {a b} ha hb i j => (hopE _ (ha i j) _ (hb i j)).1
      neg_mem' := fun {a} ha i j => (hopE _ (ha i j) _ (ha i j)).2.2.1 }
  have hsmulA : ∀ Z ∈ A, γ • Z ∈ A := fun Z hZ i j => by
    rw [hact]; exact hγE _ (hZ i j)
  have hmulA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := by
    intro a ha b hb i j
    have hs := nullColMatrix_hasSum_mul a b i j
    exact hEcl.mem_of_tendsto hs (Eventually.of_forall fun s =>
      Finset.sum_induction _ (· ∈ E) (fun x y hx hy => (hopE x hx y hy).1) h0E
        (fun k _ => (hopE _ (ha i k) _ (hb k j)).2.1))
  have hYA : YM ∈ A := hYE
  have hTA : ∀ Z ∈ A, T Z ∈ A := fun Z hZ => hmulA _ hYA _ (hsmulA Z hZ)
  have h1A : (1 : nullColMatrix Cb J) ∈ A := by
    intro i j
    show infiniteIdentityMatrix i j ∈ E
    unfold infiniteIdentityMatrix
    split_ifs
    exacts [h1E, h0E]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hsmul_norm : ∀ Z : nullColMatrix Cb J, ‖γ • Z‖ = ‖Z‖ := by
    intro Z
    rw [nullColMatrix_norm_eq, nullColMatrix_norm_eq, hact]
    simp only [matrixSupNorm, TD.isom]
  have hcontr : ∀ Z ∈ A, ‖T Z - Z‖ ≤ (p : ℝ)⁻¹ * ‖Z‖ := by
    intro Z hZ
    have e : T Z - Z = (YM - 1) * (γ • Z) + (γ • Z - Z) := by
      rw [hTdef]; noncomm_ring
    rw [e]
    have h1 : ‖(YM - 1) * (γ • Z)‖ ≤ (p : ℝ)⁻¹ * ‖Z‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [hsmul_norm]
      exact mul_le_mul_of_nonneg_right (by rw [nullColMatrix_norm_eq]; exact hY1) (norm_nonneg _)
    have h2 : ‖γ • Z - Z‖ ≤ (p : ℝ)⁻¹ * ‖Z‖ := by
      refine nullColMatrix_norm_le_of_forall_le _ _ (mul_nonneg hpinv0 (norm_nonneg _)) fun i j => ?_
      show ‖(γ • Z).1 i j - Z.1 i j‖ ≤ _
      rw [hact]
      exact (hγc _ (hZ i j)).trans (mul_le_mul_of_nonneg_left (nullColMatrix_norm_entry_le Z i j) hpinv0)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hchar : ∀ Z : nullColMatrix Cb J, p • Z = 0 := by
    intro Z
    apply Subtype.ext
    rw [nullColMatrix_val_nsmul]
    funext i j
    simp [nsmul_eq_mul, CharP.cast_eq_zero]
  intro k
  have hk := hit (nullColMatrix Cb J) A T (p : ℝ)⁻¹ hchar hTA hpinv0 hcontr k 1 h1A
  rw [norm_one, mul_one] at hk
  have hval : tsumMatrixMul (Ut (γ ^ (p ^ k))) (fun i j => γ ^ (p ^ k) • g i j) - g =
      (ut (p ^ k) * (γ ^ (p ^ k) • gM) - gM).1 := rfl
  rw [hval, ← nullColMatrix_norm_eq, hclaim, ← mul_sub_one]
  refine (norm_mul_le _ _).trans ?_
  have hgn : ‖gM‖ ≤ 1 := hg1
  have hcast : ((p : ℝ) ^ k) = ((p ^ k : ℕ) : ℝ) := by push_cast; ring
  calc ‖gM‖ * ‖(⇑T)^[p ^ k] 1 - 1‖ ≤ 1 * ((p : ℝ)⁻¹ ^ (p ^ k)) :=
        mul_le_mul hgn hk (norm_nonneg _) zero_le_one
    _ = (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
      rw [one_mul, hcast, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
