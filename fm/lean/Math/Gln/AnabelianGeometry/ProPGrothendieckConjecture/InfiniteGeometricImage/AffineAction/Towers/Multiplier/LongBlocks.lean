import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part14

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module ProPGrothendieck.SO.P
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {S N : End k V} {L c : k}
theorem b0_sh (cm : N * S - S * N = L • N) (a : k) (m : ℕ) : (S - (a - L) • 1) ^ m * N = N * (S - a • 1) ^ m := by
  have e : (S - (a - L) • 1) * N = N * (S - a • 1) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_smul]
    linear_combination (norm := abel) -cm
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, e, ← mul_assoc, ih, mul_assoc, ← pow_succ]
theorem sub_smul_pow_mul_pow_of_commutator₂ (cm : N * S - S * N = L • N) (a : k) (r m : ℕ) : (S - (a - r * L) • 1) ^ m * N ^ r = N ^ r * (S - a • 1) ^ m := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', ← mul_assoc, show a - ((r + 1 : ℕ) : k) * L = a - r * L - L by push_cast; ring, b0_sh cm, mul_assoc, ih, mul_assoc]
theorem b0_sk {ω : LinearMap.BilinForm k V} (hN : ∀ u v, ω (N u) v + ω u (N v) = 0) (r : ℕ) : ∀ x y, ω ((N ^ r) x) y = (-1) ^ r * ω x ((N ^ r) y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro x y
    rw [pow_succ, End.mul_apply, ih, eq_neg_of_add_eq_zero_left (hN x _), ← End.mul_apply, ← pow_succ', pow_succ]
    ring
theorem pow_apply_mem_maxGenEigenspace (cm : N * S - S * N = L • N) {a : k} (r : ℕ) {x : V} (h : x ∈ S.maxGenEigenspace a) : (N ^ r) x ∈ S.maxGenEigenspace (a - r * L) := by
  obtain ⟨m, e⟩ := (End.mem_maxGenEigenspace _ _ _).1 h
  refine (End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩
  have := LinearMap.congr_fun (sub_smul_pow_mul_pow_of_commutator₂ cm a r m) x
  rwa [End.mul_apply, End.mul_apply, e, map_zero] at this
theorem mapsTo_ker_pow_of_commutator (cm : N * S - S * N = L • N) (r : ℕ) : ∀ x ∈ LinearMap.ker (N ^ r), S x ∈ LinearMap.ker (N ^ r) := fun x hx => by
  have h := LinearMap.congr_fun (sub_smul_pow_mul_pow_of_commutator₂ cm 0 r 1) x
  simp only [pow_one, zero_smul, sub_zero, End.mul_apply] at h
  rw [LinearMap.mem_ker.1 hx, map_zero] at h
  exact LinearMap.mem_ker.2 h.symm
theorem mapsTo_range_pow_of_commutator (cm : N * S - S * N = L • N) (r : ℕ) : ∀ x ∈ LinearMap.range (N ^ r), S x ∈ LinearMap.range (N ^ r) := by
  rintro _ ⟨v, rfl⟩
  have h := LinearMap.congr_fun (sub_smul_pow_mul_pow_of_commutator₂ cm (r * L) r 1) v
  simp only [pow_one, sub_self, zero_smul, sub_zero, End.mul_apply] at h
  exact ⟨_, h.symm⟩
theorem le_of_maxGenEigenspace_parts_mem [IsAlgClosed k] [FiniteDimensional k V] {W T : Submodule k V} (hW : ∀ x ∈ W, S x ∈ W) (h : ∀ μ, ∀ y ∈ W, y ∈ S.maxGenEigenspace μ → y ∈ T) : W ≤ T := by
  rw [Submodule.eq_iSup_inf_genEigenspace (p := W) (f := S) ⊤ hW (End.iSup_maxGenEigenspace_eq_top S)]
  exact iSup_le fun μ y hy => h μ y hy.1 hy.2
variable [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] {ω : LinearMap.BilinForm k V}
theorem b0_core (nd : ω.Nondegenerate) (hN : ∀ u v, ω (N u) v + ω u (N v) = 0) (hS : ∀ u v, ω (S u) v + ω u (S v) = c * ω u v) (cm : N * S - S * N = L • N) (L0 : L ≠ 0) {r : ℕ} (hc : c = (r + 2) * L)
    (bw : ∀ x β, N x ≠ 0 → N (N x) = 0 → N x ∈ S.maxGenEigenspace β → ∃ b : ℤ, -1 ≤ b ∧ b ≤ 1 ∧ β = b * L) {j : ℕ} (jr : j + 1 ≤ r) {x : V} {β : k} (h1 : N ((N ^ (j + 1)) x) = 0)
    (h2 : (N ^ (j + 1)) x ∈ S.maxGenEigenspace β) (h3 : (N ^ (j + 1)) x ∉ LinearMap.range (N ^ (j + 2))) : j + 1 = r ∧ β = L := by
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_le_ker_of_notMem h3
  have hz : ∀ v, ω ((ω.toDual nd).symm φ) v = φ v := fun v => LinearMap.BilinForm.apply_toDual_symm_apply φ v
  generalize (ω.toDual nd).symm φ = z at hz
  have z1 : z ∈ LinearMap.ker (N ^ (j + 2)) := LinearMap.mem_ker.2 (nd.1 _ fun v => by rw [b0_sk hN, hz, LinearMap.mem_ker.1 (f2 ⟨v, rfl⟩), mul_zero])
  obtain ⟨γ, z', k1, k2, k3⟩ : ∃ γ z', z' ∈ LinearMap.ker (N ^ (j + 2)) ∧ z' ∈ S.maxGenEigenspace γ ∧ ω z' ((N ^ (j + 1)) x) ≠ 0 := by
    by_contra! h
    have := le_of_maxGenEigenspace_parts_mem (T := LinearMap.ker (ω.flip ((N ^ (j + 1)) x))) (mapsTo_ker_pow_of_commutator cm (j + 2)) (fun μ y a b => h μ y a b) z1
    exact f1 ((hz _).symm.trans this)
  have w0 : N ((N ^ j) z') ≠ 0 := fun o => k3 (by
    have := b0_sk hN (j + 1) z' x
    rw [show (N ^ (j + 1)) z' = N ((N ^ j) z') by rw [pow_succ', End.mul_apply], o, map_zero, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by norm_num)))
  have w1 : N (N ((N ^ j) z')) = 0 := by
    have := LinearMap.mem_ker.1 k1
    rwa [pow_succ', pow_succ', End.mul_apply, End.mul_apply] at this
  have w2 : N ((N ^ j) z') ∈ S.maxGenEigenspace (γ - (j + 1 : ℕ) * L) := by
    have := pow_apply_mem_maxGenEigenspace cm (j + 1) k2
    rwa [pow_succ', End.mul_apply] at this
  have y0 : N ((N ^ j) x) ≠ 0 := fun o => k3 (by rw [pow_succ', End.mul_apply, o, map_zero])
  rw [pow_succ', End.mul_apply] at h1 h2
  obtain ⟨b, b1, b2, hb⟩ := bw _ _ y0 h1 h2
  obtain ⟨b', b3, b4, hb'⟩ := bw _ _ w0 w1 w2
  have og : γ - (c - β) = 0 := not_not.1 (mt (bilinear_eq_zero_of_mem_maxGenEigenspace hS k2 (by rw [pow_succ', End.mul_apply]; exact h2)) k3)
  have e : (((r : ℤ) + 2 : ℤ) : k) = ((b + b' + (j + 1 : ℕ) : ℤ) : k) := by
    push_cast
    refine mul_right_cancel₀ L0 ?_
    push_cast at hb'
    linear_combination -og - hc + hb + hb'
  have e' := Int.cast_injective e
  have : b = 1 := by omega
  exact ⟨by omega, by rw [hb, this]; simp⟩
theorem blocks_long_or_trivial (nd : ω.Nondegenerate) (hN : ∀ u v, ω (N u) v + ω u (N v) = 0) (hS : ∀ u v, ω (S u) v + ω u (S v) = c * ω u v) (cm : N * S - S * N = L • N) (L0 : L ≠ 0) {r : ℕ} (hc : c = (r + 2) * L)
    (bw : ∀ x β, N x ≠ 0 → N (N x) = 0 → N x ∈ S.maxGenEigenspace β → ∃ b : ℤ, -1 ≤ b ∧ b ≤ 1 ∧ β = b * L) (r0 : r ≠ 0) (nil : N ^ (r + 1) = 0) :
    (∀ x, (N ^ r) x ∈ S.maxGenEigenspace L) ∧ ∀ x, (N ^ r) x = 0 → ∃ x', N x = N (N x') := by
  have iv : ∀ j, ∀ x ∈ LinearMap.ker N ⊓ LinearMap.range (N ^ j), S x ∈ LinearMap.ker N ⊓ LinearMap.range (N ^ j) := fun j x hx =>
    ⟨by simpa using mapsTo_ker_pow_of_commutator cm 1 x (by simpa using hx.1), mapsTo_range_pow_of_commutator cm j x hx.2⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r0
  refine ⟨fun x => le_of_maxGenEigenspace_parts_mem (iv (r + 1)) (fun μ y hy hμ => ?_) ⟨LinearMap.mem_ker.2 (by rw [← End.mul_apply, ← pow_succ', nil]; rfl), x, rfl⟩, ?_⟩
  · obtain ⟨hy, x, rfl⟩ := hy
    by_cases y0 : (N ^ (r + 1)) x = 0
    · rw [y0]; exact zero_mem _
    · exact (b0_core nd hN hS cm L0 hc bw le_rfl (LinearMap.mem_ker.1 hy) hμ (by rintro ⟨v, hv⟩; rw [nil] at hv; exact y0 hv.symm)).2 ▸ hμ
  have C : ∀ j, j + 1 < r + 1 → LinearMap.ker N ⊓ LinearMap.range (N ^ (j + 1)) ≤ LinearMap.range (N ^ (j + 2)) := fun j hj => le_of_maxGenEigenspace_parts_mem (iv (j + 1)) fun μ y hy hμ => by
    obtain ⟨hy, x, rfl⟩ := hy
    by_contra h3
    exact absurd (b0_core nd hN hS cm L0 hc bw hj.le (LinearMap.mem_ker.1 hy) hμ h3).1 hj.ne
  have I : ∀ i, i ≤ r + 1 → ∀ x, (N ^ i) x = 0 → ∃ x', N x = N (N x') := by
    intro i
    induction i with
    | zero => exact fun _ x h => ⟨0, by rw [show x = 0 from h]; simp⟩
    | succ i ih =>
      intro hi x h
      rcases i with _ | i
      · exact ⟨0, by rw [show N x = 0 by simpa using h]; simp⟩
      · obtain ⟨v, hv⟩ := C i hi ⟨LinearMap.mem_ker.2 (by rw [← End.mul_apply, ← pow_succ']; exact h), x, rfl⟩
        obtain ⟨x', e⟩ := ih (by omega) (x - N v) (by rw [map_sub, ← End.mul_apply, ← pow_succ, hv, sub_self])
        exact ⟨v + x', by rw [map_add, map_add, ← e, map_sub]; abel⟩
  exact I (r + 1) le_rfl
end ProPGrothendieck.SO.A.B
