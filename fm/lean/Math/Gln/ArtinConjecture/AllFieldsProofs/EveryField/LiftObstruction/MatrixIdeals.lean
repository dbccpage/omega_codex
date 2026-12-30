import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {n : ℕ} {R : Type} [CommRing R]


theorem mul_right_mem {K : Ideal R} {e : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (a : ArtinAllFields.Gal.Mat n R) : e * a ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  refine Submodule.smul_induction_on (p := fun e => e * a ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) he ?_ ?_
  · intro r hr m _
    rw [Matrix.smul_mul]; exact Submodule.smul_mem_smul hr trivial
  · intro x y hx hy
    rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy

theorem mul_left_mem {K : Ideal R} {e : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (a : ArtinAllFields.Gal.Mat n R) : a * e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  refine Submodule.smul_induction_on (p := fun e => a * e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) he ?_ ?_
  · intro r hr m _
    rw [Matrix.mul_smul]; exact Submodule.smul_mem_smul hr trivial
  · intro x y hx hy
    rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy

theorem mul_mem_mul {K L : Ideal R} {e f : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (hf : f ∈ (L • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : e * f ∈ ((K * L) • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  refine Submodule.smul_induction_on (p := fun e => e * f ∈ ((K * L) • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) he ?_ ?_
  · intro r hr m _
    refine Submodule.smul_induction_on (p := fun f => r • m * f ∈ ((K * L) • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) hf ?_ ?_
    · intro s hs m' _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial
    · intro x y hx hy
      rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  · intro x y hx hy
    rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy

theorem mono {K L : Ideal R} (h : K ≤ L) {e : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : e ∈ (L • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) :=
  Submodule.smul_mono_left h he

theorem scal_mem {K L : Ideal R} {r : R} (h : ∀ i ∈ K, r * i ∈ L) {e : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : r • e ∈ (L • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  refine Submodule.smul_induction_on (p := fun e => r • e ∈ (L • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) he ?_ ?_
  · intro s hs m _
    rw [smul_smul]; exact Submodule.smul_mem_smul (h s hs) trivial
  · intro x y hx hy
    rw [smul_add]; exact Submodule.add_mem _ hx hy

theorem mem_of_entries {K : Ideal R} {e : ArtinAllFields.Gal.Mat n R} (h : ∀ i j, e i j ∈ K) : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  classical
  rw [Matrix.matrix_eq_sum_single e]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (e i j) = e i j • Matrix.single i j (1 : R) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]; exact Submodule.smul_mem_smul (h i j) trivial

theorem pow_mem {K : Ideal R} {e : ArtinAllFields.Gal.Mat n R} (he : e ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (k : ℕ) : e ^ (k + 1) ∈ ((K ^ (k + 1)) • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  induction k with
  | zero => simpa using he
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_mem_mul ih he

theorem exists_idem [Finite R] (𝔫 : Ideal R) : ∃ ε : R, IsIdempotentElem ε ∧ ε ∈ 𝔫 ∧
    ∀ b : ArtinAllFields.Gal.Mat n R, b - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) → IsUnit (ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • b) := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R)
    ⟨fun k => OrderDual.toDual (𝔫 ^ (k + 1)), fun a b h => Ideal.pow_le_pow_right (by omega)⟩
  have e1 : 𝔫 ^ (N + 1) = 𝔫 ^ (2 * N + 1 + 1) := congrArg OrderDual.ofDual (hN (2 * N + 1) (by omega))
  have idem : IsIdempotentElem (𝔫 ^ (N + 1)) := by
    show 𝔫 ^ (N + 1) * 𝔫 ^ (N + 1) = 𝔫 ^ (N + 1)
    rw [← pow_add, show N + 1 + (N + 1) = 2 * N + 1 + 1 by ring, ← e1]
  obtain ⟨ε, hε, hJ⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 idem
  have εmem : ε ∈ 𝔫 ^ (N + 1) := hJ ▸ Submodule.mem_span_singleton_self ε
  refine ⟨ε, hε, Ideal.pow_le_self (by omega) εmem, fun b hb => ?_⟩
  set K : Ideal R := Ideal.span {1 - ε} * 𝔫
  have hK : K ^ (N + 1) = ⊥ := by
    rw [mul_pow, eq_bot_iff]
    refine (Ideal.mul_mono_left (Ideal.pow_le_self (by omega))).trans ?_
    rw [hJ, Ideal.span_singleton_mul_span_singleton]
    intro z hz
    rw [Ideal.mem_span_singleton'] at hz
    obtain ⟨a, rfl⟩ := hz
    have : (1 - ε) * ε = 0 := by rw [sub_mul, one_mul, hε.eq, sub_self]
    simp [this]
  have hv : (1 - ε) • (b - 1) ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) :=
    scal_mem (fun i hi => Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hi) hb
  have nil : IsNilpotent ((1 - ε) • (b - 1)) := ⟨N + 1, by
    have := pow_mem hv N
    rw [hK, Submodule.bot_smul] at this
    simpa using this⟩
  have : ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • b = 1 + (1 - ε) • (b - 1) := by
    rw [smul_sub, sub_smul (1 : R) ε (1 : ArtinAllFields.Gal.Mat n R), one_smul]; abel
  rw [this]; exact nil.isUnit_one_add

theorem Cong.sub_mem {K : Ideal R} {a b : ArtinAllFields.Gal.Mat n R} (h : Cong ((K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) a b) : a - b ∈ (K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  obtain ⟨e, he, rfl⟩ := h
  rw [add_mul, one_mul, add_sub_cancel_left]; exact mul_right_mem he b

theorem cong_refl (K : Ideal R) (a : ArtinAllFields.Gal.Mat n R) : Cong ((K • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) a a := ⟨0, Submodule.zero_mem _, by simp⟩

theorem cong_split {𝔫 I J : Ideal R} {ε : R} (hε : IsIdempotentElem ε) (hεI : ∀ i ∈ I, ε * i ∈ J)
    (hu : ∀ b : ArtinAllFields.Gal.Mat n R, b - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) → IsUnit (ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • b))
    {a₀ b₀ a b : ArtinAllFields.Gal.Mat n R} (h₀ : Cong ((I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) a₀ b₀) (ha : ε • a = ε • a₀) (hb : ε • b = ε • b₀)
    (hd : (1 - ε) • (a - b) ∈ (J • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (hb1 : b - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : Cong ((J • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) a b := by
  obtain ⟨e₀, he₀, rfl⟩ := h₀
  obtain ⟨U, hU⟩ := hu b hb1
  set W : ArtinAllFields.Gal.Mat n R := ↑U⁻¹
  have hWU : W * (ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • b) = 1 := by rw [← hU]; exact U.inv_mul
  refine ⟨ε • e₀ + (1 - ε) • (a - b) * W, Submodule.add_mem _ (scal_mem hεI he₀) (mul_right_mem hd W), ?_⟩
  have hεP : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, hε.eq, sub_self]
  have k1 : ε • e₀ * b = ε • a - ε • b := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, hb, Matrix.mul_smul, ← Matrix.smul_mul, ha, ← smul_sub]
    rw [add_mul, one_mul, add_sub_cancel_left, Matrix.smul_mul]
  have k2 : (1 - ε) • (a - b) * W * b = (1 - ε) • (a - b) := by
    have e2 : (1 - ε) • (W * b) = 1 - ε • W := by
      rw [← Matrix.mul_smul, eq_sub_iff_add_eq, ← hWU, Matrix.mul_add]
      simp only [Matrix.mul_smul, Matrix.mul_one]; abel
    calc (1 - ε) • (a - b) * W * b = (1 - ε) • ((1 - ε) • ((a - b) * (W * b))) := by
          rw [smul_smul, ← sq, show (1 - ε) ^ 2 = 1 - ε by
            rw [sq, sub_mul, one_mul, mul_sub, mul_one, hε.eq, sub_self, sub_zero]]
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 - ε) • (a - b) := by
          rw [← Matrix.mul_smul, e2, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_sub, smul_smul,
            mul_comm, hεP, zero_smul, sub_zero]
  rw [add_mul, one_mul, add_mul, k1, k2, sub_smul, one_smul, smul_sub]; abel

section Split
variable {ε : R} (hε : IsIdempotentElem ε)
include hε

theorem idem_P : (1 - ε) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, mul_one, hε.eq, sub_self, sub_zero]
theorem idem_εP : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, hε.eq, sub_self]
theorem idem_Pε : (1 - ε) * ε = 0 := by rw [sub_mul, one_mul, hε.eq, sub_self]

theorem eps_part (X Z : ArtinAllFields.Gal.Mat n R) : ε • (ε • X + (1 - ε) • Z) = ε • X := by
  rw [smul_add, smul_smul, smul_smul, hε.eq, idem_εP hε, zero_smul, add_zero]

theorem P_part (X Z : ArtinAllFields.Gal.Mat n R) : (1 - ε) • (ε • X + (1 - ε) • Z) = (1 - ε) • Z := by
  rw [smul_add, smul_smul, smul_smul, idem_Pε hε, idem_P hε, zero_smul, zero_add]

theorem mul_split (X Z X' Z' : ArtinAllFields.Gal.Mat n R) :
    (ε • X + (1 - ε) • Z) * (ε • X' + (1 - ε) • Z') = ε • (X * X') + (1 - ε) • (Z * Z') := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε.eq, idem_εP hε, idem_Pε hε,
    idem_P hε, zero_smul, add_zero, zero_add]

theorem split_near {𝔫 : Ideal R} {X Z : ArtinAllFields.Gal.Mat n R} (hX : X - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (hZ : Z - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    ε • X + (1 - ε) • Z - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  have : ε • X + (1 - ε) • Z - 1 = ε • (X - 1) + (1 - ε) • (Z - 1) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [this]
  exact add_mem (scal_mem (fun i hi => 𝔫.mul_mem_left _ hi) hX) (scal_mem (fun i hi => 𝔫.mul_mem_left _ hi) hZ)

theorem idem_part {𝔫 J : Ideal R}
    (hu : ∀ b : ArtinAllFields.Gal.Mat n R, b - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) → IsUnit (ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • b))
    {t : ArtinAllFields.Gal.Mat n R} (ht : t - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (htt : t - t * t ∈ (J • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : (1 - ε) • (t - 1) ∈ (J • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  obtain ⟨U, hU⟩ := hu t ht
  have e1 : (1 - ε) • (t - 1) * (ε • (1 : ArtinAllFields.Gal.Mat n R) + (1 - ε) • t) = (1 - ε) • (-(t - t * t)) := by
    rw [Matrix.smul_mul, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, smul_smul,
      idem_Pε hε, idem_P hε, zero_smul, zero_add, sub_mul, one_mul, neg_sub]
  have e2 : (1 - ε) • (t - 1) = (1 - ε) • (-(t - t * t)) * ↑U⁻¹ := by
    rw [← e1, ← hU, mul_assoc, U.mul_inv, mul_one]
  rw [e2]
  exact mul_right_mem (scal_mem (fun i hi => J.mul_mem_left _ hi) (neg_mem htt)) _

end Split

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
