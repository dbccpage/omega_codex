import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.BlockMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

section Ring

variable {K : Type} [NormedCommRing K] [NormOneClass K] [IsUltrametricDist K] [CompleteSpace K]
variable {I : Type} [Nonempty I]

theorem nullColMatrix_norm_inv_le_one (b b' : nullColMatrix K I) (h : b' * b = 1) (hb : ‖b - 1‖ < 1) :
    ‖b'‖ ≤ 1 := by
  have e : b' = 1 - b' * (b - 1) := by rw [mul_sub, h, mul_one]; abel
  by_contra hc'
  have hc := not_le.mp hc'
  have h1 : ‖b'‖ ≤ max ‖(1 : nullColMatrix K I)‖ ‖b' * (b - 1)‖ := by
    conv_lhs => rw [e]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (le_of_eq (by rw [norm_neg]))
  rw [norm_one] at h1
  have h2 : ‖b' * (b - 1)‖ < ‖b'‖ :=
    (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (b - 1)])
  rcases le_max_iff.1 h1 with h3 | h3 <;> linarith

theorem nullColMatrix_eq_one_of_idempotent (u : nullColMatrix K I) (h : u * u = u) (hu : ‖u - 1‖ < 1) : u = 1 := by
  have h1 : ‖1 - u‖ < 1 := by rwa [norm_sub_rev]
  let w := Units.oneSub (1 - u) h1
  have hw : (w : nullColMatrix K I) = u := by simp [w, Units.val_oneSub]
  have : (w : nullColMatrix K I) * (u - 1) = 0 := by rw [hw, mul_sub, h, mul_one, sub_self]
  have h0 : u - 1 = 0 := by
    have := congrArg (fun x => (↑w⁻¹ : nullColMatrix K I) * x) this
    simpa [← mul_assoc] using this
  exact sub_eq_zero.1 h0

theorem nullColMatrix_norm_le_one (b : nullColMatrix K I) (hb : ‖b - 1‖ ≤ 1) : ‖b‖ ≤ 1 := by
  have : b = (b - 1) + 1 := by abel
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb (le_of_eq norm_one))

end Ring

section Gal

open Classical

variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def tiltEntrywiseSmul {J : Type} (σ : baseGaloisGroup p) (Z : J → J → Cb) : J → J → Cb :=
  fun i j => σ • Z i j

variable {p}

theorem tiltEntrywiseSmul_isMat (TD : CyclotomicTiltData p Cb) {J : Type} (σ : baseGaloisGroup p) {Z : J → J → Cb} (hZ : isNullColMatrix Z) :
    isNullColMatrix (tiltEntrywiseSmul p σ Z) :=
  isMat_map (fun x => σ • x) (TD.isom σ) ⟨Z, hZ⟩

theorem tiltEntrywiseSmul_mul (TD : CyclotomicTiltData p Cb) {J : Type} (σ : baseGaloisGroup p) {a b : J → J → Cb} (ha : isNullColMatrix a)
    (hb : isNullColMatrix b) :
    tiltEntrywiseSmul p σ (tsumMatrixMul a b) =
      tsumMatrixMul (tiltEntrywiseSmul p σ a) (tiltEntrywiseSmul p σ b) := by
  funext i j
  exact map_nullColMatrix_mul_apply (MulSemiringAction.toRingHom _ Cb σ) (TD.isom σ) ⟨a, ha⟩ ⟨b, hb⟩ i j

theorem tiltEntrywiseSmul_norm (TD : CyclotomicTiltData p Cb) {J : Type} (σ : baseGaloisGroup p) (Z : J → J → Cb) :
    matrixSupNorm (tiltEntrywiseSmul p σ Z) = matrixSupNorm Z := by
  simp only [matrixSupNorm, tiltEntrywiseSmul, TD.isom]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem tiltEntrywiseSmul_sub {J : Type} (σ : baseGaloisGroup p) (a b : J → J → Cb) :
    tiltEntrywiseSmul p σ (a - b) = tiltEntrywiseSmul p σ a - tiltEntrywiseSmul p σ b := by
  funext i j; simp [tiltEntrywiseSmul, smul_sub]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem tiltEntrywiseSmul_add {J : Type} (σ : baseGaloisGroup p) (a b : J → J → Cb) :
    tiltEntrywiseSmul p σ (a + b) = tiltEntrywiseSmul p σ a + tiltEntrywiseSmul p σ b := by
  funext i j; simp [tiltEntrywiseSmul, smul_add]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem tiltEntrywiseSmul_one {J : Type} (σ : baseGaloisGroup p) :
    tiltEntrywiseSmul p σ (infiniteIdentityMatrix : J → J → Cb) = infiniteIdentityMatrix := by
  funext i j; simp only [tiltEntrywiseSmul, infiniteIdentityMatrix]; split_ifs <;> simp

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem tiltEntrywiseSmul_act {J : Type} (σ τ : baseGaloisGroup p) (Z : J → J → Cb) :
    tiltEntrywiseSmul p σ (tiltEntrywiseSmul p τ Z) = tiltEntrywiseSmul p (σ * τ) Z := by
  funext i j; simp [tiltEntrywiseSmul, mul_smul]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem tiltEntrywiseSmul_D {I : Type} {n : ℕ} (σ : baseGaloisGroup p) (M : I → I → Cb) :
    tiltEntrywiseSmul p σ (blockDiagonalOf (n := n) M) = blockDiagonalOf (tiltEntrywiseSmul p σ M) := by
  funext r c; simp only [tiltEntrywiseSmul, blockDiagonalOf]; split_ifs <;> simp

theorem cocycle_one_eq_one_of_close {I : Type} [Nonempty I] (H1 : Subgroup (baseGaloisGroup p))
    (U : baseGaloisGroup p → I → I → Cb) (hU : isIntegralContinuousCocycle p H1 U)
    (hU4 : ∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))) :
    U 1 = infiniteIdentityMatrix := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm := (hU.1 1 H1.one_mem).1
  let u : nullColMatrix Cb I := ⟨U 1, hm⟩
  have hc := hU.2.1 1 H1.one_mem 1 H1.one_mem
  rw [mul_one] at hc
  have hact : (fun i j => (1 : baseGaloisGroup p) • U 1 i j) = U 1 := by funext i j; simp
  rw [hact] at hc
  have huu : u * u = u := Subtype.ext hc.symm
  have hlt : ‖u - 1‖ < 1 := by
    show matrixSupNorm (U 1 - infiniteIdentityMatrix) < 1
    refine (hU4 1 H1.one_mem).trans_lt ?_
    exact zpow_lt_one_of_neg₀ hp1 (by norm_num)
  exact congrArg Subtype.val (nullColMatrix_eq_one_of_idempotent u huu hlt)

end Gal

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
