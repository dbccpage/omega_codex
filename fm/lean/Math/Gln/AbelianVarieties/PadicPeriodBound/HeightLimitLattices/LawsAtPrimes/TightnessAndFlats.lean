import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.SingularPointCount

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem fst_most (R : Reg) : Tendsto (Sigma.fst : R.PrimePointIndex → ℕ) R.most R.U := fun s hs => by
  classical
  refine mem_generate_of_mem (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs] with j hj
  rw [Finset.filter_false_of_mem fun _ _ h => h hj]; simp
theorem one_le_logScale₂ (j) : 1 ≤ S.LevelLogScale j := by
  have : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  rw [Setup.LevelLogScale, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem levelLogScale_pos (j) : 0 < S.LevelLogScale j := one_pos.trans_le (one_le_logScale₂ j)
theorem P_top : Tendsto (fun j => (S.P₀ j : ℝ)) S.U atTop := (tendsto_natCast_atTop_atTop.comp S.P₀_top).mono_left S.le
theorem logScale_tendsto_atTop : Tendsto S.LevelLogScale S.U atTop := Real.tendsto_log_atTop.comp P_top
theorem sc_eq (j) : (S.sc j : ℝ) = (√(S.LevelLogScale j))⁻¹ := by
  rw [Setup.sc, NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ (levelLogScale_pos j).le]
theorem sc_ne (j) : S.sc j ≠ 0 := by
  rw [← NNReal.coe_ne_zero, sc_eq]; have := levelLogScale_pos (S := S) j; positivity
theorem sc_sqrt (j) (x : ℝ) : S.sc j * √x = √(x / S.LevelLogScale j) := by
  rw [sc_eq, Real.sqrt_div' _ (levelLogScale_pos j).le, div_eq_inv_mul]
theorem sc_sq (j) : (S.sc j : ℝ) ^ 2 = (S.LevelLogScale j)⁻¹ := by rw [sc_eq, inv_pow, Real.sq_sqrt (levelLogScale_pos j).le]
instance (j k) : NeZero (S.M j k) := ⟨by have := (S.M_ge j k).1; have := S.P₀_ge j; intro h; nlinarith⟩
instance (j) : Nonempty (S.Hat j) := ⟨((0, fun _ => 0), 0, 0)⟩

theorem nrm_le {Ω : Type} [Fintype Ω] {w} {ν : UniformizingLabelling Ω w} {F} [Field F] {W : LeveledPartitionPartyModel F} (h : NameLaws ν W) {m Y}
    (d : Det m ⊤ Y) : nrm (W.F (ν.par Y)) ≤ 2 * √(Real.log m) := by
  rw [nrm, ← h.top]
  refine h.det m _ _ (fun ω => ?_) d
  obtain ⟨s, a, b⟩ := d ω
  obtain ⟨x, hx, -⟩ := b ω trivial
  exact ⟨s, a, fun _ _ => ⟨x, hx, trivial⟩⟩
theorem sc_le (j) {x y C : ℝ} (h : x ≤ 2 * √y) (h' : y ≤ C * S.LevelLogScale j) : S.sc j * x ≤ 2 * √C := by
  have := mul_le_mul_of_nonneg_left h (S.sc j).2
  have := sc_sqrt (S := S) j y
  have := Real.sqrt_le_sqrt ((div_le_iff₀ (levelLogScale_pos j)).2 h')
  simp only [NNReal.val_eq_coe] at *
  linarith

abbrev partitionFamilyAtPrimes (A : Arith) (Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)) : S.reg.FamilyAtPrimes A :=
  fun i => S.sc i.1 • (A.res i.2.1).F ((S.ν i.1).par (Y i))
variable (hN : MonomialMatrixLimitStatement)
include hN
theorem tight_of {z : S.reg.FamilyAtPrimes A} {C : ℝ} (h : ∀ᶠ i in S.reg.most, nrm (z i) ≤ C)
    (h' : ∀ i, ∃ x : LeveledPartitionParty Name, x.Plus ∧ z i = S.sc i.1 • (A.res i.2.1).F x) : Tight z := fun ε hε => by
  obtain ⟨a, ha⟩ := hN.2.2 C ε hε
  refine ⟨a, h.mono fun i hi => ?_⟩
  obtain ⟨x, p, e⟩ := h' i
  rw [e] at hi ⊢
  exact ha _ _ x _ p hi
theorem tight_of_norm_le {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} {C : ℝ} (h : ∀ᶠ i in S.reg.most, nrm (partitionFamilyAtPrimes A Y i) ≤ C) :
    Tight (partitionFamilyAtPrimes A Y) := tight_of hN h fun i => ⟨_, (hN.2.1 _ _ _ _ (A.res i.2.1)).plus _, rfl⟩
theorem small_norm_bound {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y) :
    ∃ C, ∀ᶠ i in S.reg.most, nrm (partitionFamilyAtPrimes A Y i) ≤ C :=
  let ⟨C, h⟩ := h
  ⟨2 * √C, h.mono fun i ⟨_, a, b⟩ => by rw [nrm_smul]; exact sc_le _ (nrm_le (hN.2.1 _ _ _ _ _) b) a⟩
theorem tight_of_small {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y) : Tight (partitionFamilyAtPrimes A Y) :=
  let ⟨_, h⟩ := small_norm_bound hN h
  tight_of_norm_le hN h
theorem tight_near {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} {z : S.reg.FamilyAtPrimes A} {C : ℝ} (h : ∀ᶠ i in S.reg.most, nrm (z i) ≤ C)
    (d : Tendsto (fun i => dist (z i) (partitionFamilyAtPrimes A Y i)) S.reg.most (𝓝 0)) : Tight (partitionFamilyAtPrimes A Y) := by
  refine tight_of_norm_le hN (C := 1 + C) ?_
  filter_upwards [h, d.eventually (gt_mem_nhds one_pos)] with i a b
  have := dist_triangle (partitionFamilyAtPrimes A Y i) (z i) 0
  rw [dist_comm (partitionFamilyAtPrimes A Y i) (z i)] at this
  unfold nrm at *
  linarith

open Classical in
theorem flat_fin {ι : Type} [Fintype ι] {Γ : ι → S.reg.PrimePointIndex → Type} [∀ k i, Fintype (Γ k i)] (f : ∀ k i, S.Hat i.1 → Γ k i)
    (c : ι → ℝ) (hu : ∀ ε > 0, ∀ᶠ i in S.reg.most, IsNearUniform ε fun ω k => f k i ω)
    (hc : ∀ k, Tendsto (fun i => Real.log (card (Γ k i)) / S.LevelLogScale i.1) S.reg.most (𝓝 (c k))) :
    ∃ Ψ : (ι → ℝ≥0) → S.reg.FamilyAtPrimes A, (∀ a b i, Ψ (a + b) i = Ψ a i ⊞₂ Ψ b i) ∧ (∀ (t : ℝ≥0) a i, Ψ (t • a) i = t • Ψ a i) ∧
      (∀ k i, ∃ x : LeveledPartitionParty Name, x.Plus ∧ Ψ (Pi.single k 1) i = S.sc i.1 • (A.res i.2.1).F x) ∧
      (∀ a b, Tendsto (fun i => dist (Ψ a i) (Ψ b i) ^ 2) S.reg.most (𝓝 (∑ k, c k * ((a k : ℝ) - b k) ^ 2))) ∧
      ∀ J : Set ι, Tendsto (fun i => dist (Ψ (J.indicator 1) i) (partitionFamilyAtPrimes A (fun i => Setoid.ker fun ω (k : J) => f k i ω) i))
        S.reg.most (𝓝 0) := by
  have ne : ∀ k i, Nonempty (Γ k i) := fun k i => .map (f k i) inferInstance
  have : ∀ i : S.reg.PrimePointIndex, ∃ ε : ℝ, 0 ≤ ε ∧ ∀ δ, IsNearUniform δ (fun ω k => f k i ω) ↔ ε ≤ δ := fun i =>
    ⟨_, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ => Iff.rfl⟩
  choose ε ε0 hε using this
  have εt : Tendsto ε S.reg.most (𝓝 0) := tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (ε0 i),
    fun a ha => (hu (a / 2) (by positivity)).mono fun i h => ((hε i _).1 h).trans_lt (by linarith)⟩
  have lt : Tendsto (fun i : S.reg.PrimePointIndex => Real.log (card (∀ k, Γ k i)) / S.LevelLogScale i.1) S.reg.most (𝓝 (∑ k, c k)) := by
    refine (tendsto_finset_sum _ fun k _ => hc k).congr fun i => ?_
    rw [card_pi, Nat.cast_prod, Real.log_prod fun k _ => by exact_mod_cast card_ne_zero, Finset.sum_div]
  have cw : ∀ᶠ i in S.reg.most, card (∀ k, Γ k i) ≤ S.P₀ i.1 ^ S.P₀ i.1 := by
    filter_upwards [lt.eventually (gt_mem_nhds (lt_add_one _)),
      (fst_most S.reg).eventually (P_top.eventually_ge_atTop (∑ k, c k + 1))] with i a b
    have p : (0 : ℝ) < S.P₀ i.1 := by have := S.P₀_ge i.1; positivity
    have := (div_le_iff₀ (levelLogScale_pos _)).1 (a.le.trans b)
    rw [Setup.LevelLogScale, ← Real.log_pow, Real.log_le_log_iff (by exact_mod_cast card_pos) (by positivity)] at this
    exact_mod_cast this
  have : ∀ i : S.reg.PrimePointIndex, ∃ Ψ : (ι → ℝ≥0) → (A.res i.2.1).M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧ (∀ k, ∃ x : LeveledPartitionParty Name, x.Plus ∧ Ψ (Pi.single k 1) = (A.res i.2.1).F x) ∧
      (card (∀ k, Γ k i) ≤ S.P₀ i.1 ^ S.P₀ i.1 →
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, Real.log (card (Γ k i)) * ((a k : ℝ) - b k) ^ 2) ∧
      ∀ J : Set ι, dist (Ψ (J.indicator 1)) ((A.res i.2.1).F ((S.ν i.1).par (Setoid.ker fun ω (k : J) => f k i ω))) ≤
        2 * √(ε i * Real.log (card (∀ k, Γ k i)) + 1)) := fun i => by
    have L := hN.2.1 _ _ (S.ν i.1) _ (A.res i.2.1)
    by_cases h : card (∀ k, Γ k i) ≤ S.P₀ i.1 ^ S.P₀ i.1
    · obtain ⟨Ψ, a, b, d, e, g⟩ := L.flat (fun k => f k i) (ε i) h ((hε i _).2 le_rfl)
      exact ⟨Ψ, a, b, e, fun _ => ⟨d, g⟩⟩
    · exact ⟨fun _ => 0, by simp, by simp, fun _ => ⟨_, L.plus ⊤, L.top.symm⟩, fun h' => absurd h' h⟩
  choose Ψ h₁ h₂ h₃ h₄ using this
  refine ⟨fun a i => S.sc i.1 • Ψ i a, fun a b i => by simp only [h₁, smul_box], fun t a i => ?_,
    fun k i => (h₃ i k).imp fun x hx => ⟨hx.1, congrArg _ hx.2⟩, fun a b => ?_, fun J => ?_⟩
  · simp only [h₂, ← mul_smul, mul_comm]
  · refine (tendsto_finset_sum _ fun k _ => (hc k).mul_const _).congr' (cw.mono fun i h => ?_)
    simp only [HCone.dist_smul, mul_pow, (h₄ i h).1, sc_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have t := ((εt.mul lt).add (logScale_tendsto_atTop.comp (fst_most S.reg)).inv_tendsto_atTop).sqrt.const_mul 2
    simp only [zero_mul, add_zero, Real.sqrt_zero, mul_zero] at t
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (cw.mono fun i h => ?_) t
    simp only [HCone.dist_smul]
    refine sc_le _ ((h₄ i h).2 J) (le_of_eq ?_)
    have := (levelLogScale_pos (S := S) i.1).ne'
    simp only [Pi.inv_apply, Function.comp]
    field_simp

end Ba
end HeightLimitLattices
