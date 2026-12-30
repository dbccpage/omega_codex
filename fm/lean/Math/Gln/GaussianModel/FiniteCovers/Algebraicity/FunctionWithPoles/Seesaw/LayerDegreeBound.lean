import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.LevelIntegrals
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre

section
variable {G : Type} {Split : ℕ → Prop} {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [Averages G Split L] [Finite G] {C : ℕ × G → GaussianFoundations.Flag L} {b : ℝ}

theorem exists_regular (h : IsMarking Split C) (hb : (mass fun v => ‖C v‖) ≤ b) : ∃ r : GaussianFoundations.Flag L → ℝ, r 0 = 0 ∧
    (∀ x y, |r x - r y| ≤ b * dist x y) ∧ (∀ x y, r x + r y ≤ r (x + y : GaussianFoundations.Flag _)) ∧ (∀ x, ∀ t ≥ 0, t * r x ≤ r ((t : ℝ) • x : GaussianFoundations.Flag _)) ∧
    (∀ x, height x ≠ ⊤ → deg C x ≤ r x) ∧
    ∀ x a, a < r x → ∃ y, HeightLE y (loc C x - a - (b - mass fun v => ‖C v‖) * dist y x) := by
  have pos : 0 ≤ b := (mass_nonneg fun _ => GaussianFoundations.Flag.norm_nonneg _).trans hb
  have : Nonempty {y : GaussianFoundations.Flag L // height y ≠ ⊤} := ⟨0, by simp⟩
  have near (y x : GaussianFoundations.Flag L) := (le_abs_self _).trans (abs_loc_sub_right h y x)
  have top (x y : GaussianFoundations.Flag L) : deg C y - b * dist y x ≤ loc C x := by
    unfold deg; nlinarith [near y x, dist_nonneg (x := y) (y := x), (height y).toReal_nonneg]
  obtain ⟨r, key⟩ : ∃ r : GaussianFoundations.Flag L → ℝ, ∀ {x a}, r x ≤ a ↔ ∀ y, height y ≠ ⊤ → deg C y - b * dist y x ≤ a :=
    ⟨fun x => ⨆ y : {y : GaussianFoundations.Flag L // height y ≠ ⊤}, deg C y.1 - b * dist y.1 x, fun {x _} =>
      (ciSup_le_iff ⟨_, Set.forall_mem_range.2 fun _ => top x _⟩).trans Subtype.forall⟩
  have le (x) := key.1 (le_refl (r x))
  have self (x) (k : height x ≠ ⊤) : deg C x ≤ r x := by simpa using le x x k
  have zero : r 0 = 0 := le_antisymm (key.2 fun y _ => (top 0 y).trans (by simp)) (by simpa using self 0)
  have lip (x y) : r x ≤ r y + b * dist x y := key.2 fun z k => by nlinarith [le y z k, dist_triangle z x y]
  refine ⟨r, zero, fun x y => abs_sub_le_iff.2 ⟨by linarith [lip x y], by rw [dist_comm]; linarith [lip y x]⟩, fun x y => ?_,
    fun x t ht => ?_, self, fun x a lt => ?_⟩
  · refine le_sub_iff_add_le.1 (key.2 fun x' k => le_sub_comm.1 (key.2 fun y' k' => ?_))
    nlinarith [le (x + y : GaussianFoundations.Flag _) _ (height_add_le₂_ne_top k k'), deg_flag_add h k k', dist_coneAdd_le₂ x' y' x y]
  · rcases ht.le.eq_or_lt with rfl | ht
    · simp [zero]
    refine (le_div_iff₀' ht).1 (key.2 fun y k => (le_div_iff₀' ht).2 (le_trans ?_ (le _ _ (height_dil_ne_top k ht.le))))
    rw [deg_dil _ _ ht.le, dist_dil_all, max_eq_left ht.le]; linarith
  · obtain ⟨y, k, lt⟩ := by simpa using mt key.2 lt.not_ge
    exact ⟨y, k, by unfold deg at lt; linarith [near y x]⟩

end

variable {I : Index} {G : Type} {W : Ground G} {A : FinAb I} {Y : (W.generic I).State A} {H a b e : I.K}

theorem ht_of_near (h : ∀ ε : I.K, 0 < ε → ∀ᶠ i in I.𝒰, ∃ y : W.Flag (A i),
    dist (Y.flag.out i) y ^ 2 / I.U i ≤ ε.out i ∧ HeightLE y ((H.out i + ε.out i) * I.U i)) : Y.StateTrueHeightLE 0 H := by
  obtain ⟨c, pos, k⟩ := I.overspill (φ := fun _ (δ : ℝ) => δ⁻¹) (Q := fun i δ => 0 < δ → ∃ y : W.Flag (A i),
      dist (Y.flag.out i) y ^ 2 / I.U i ≤ δ ∧ HeightLE y ((H.out i + δ) * I.U i)) fun δ t => by
    obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt one_pos (I.st fun i => (δ i)⁻¹)
    filter_upwards [h ε pos, (t.is.mul ε.is_out).eventually_lt I.is_one lt] with i ⟨y, d, k⟩ lt pos
    have lt := (inv_mul_lt_one₀ pos).1 lt
    exact ⟨y, d.trans lt.le, k.1, k.2.trans (by nlinarith [I.U_pos i])⟩
  obtain ⟨y, k⟩ := I.eventually_exists.1 <| k.mono fun i k => k (I.U i ^ (-c))
    (by rw [Real.rpow_neg (I.U_pos i).le, inv_inv, abs_of_pos (Real.rpow_pos_of_pos (I.U_pos i) _)])
    (Real.rpow_pos_of_pos (I.U_pos i) _)
  refine ⟨y, _, Y.flag.is_out.of_near ((I.tiny_rpow pos).of_le (k.mono fun i k => ?_)),
    add_zero H ▸ H.is_out.add (Index.is_zero_iff.2 (I.tiny_rpow pos)), k.mono fun i k => by simpa using k.2⟩
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity)]; exact k.1

theorem exists_lipschitz {φ : Fibre I} {Ω : Space I} {r : ∀ i, (φ.S i).Flag (Ω i) → ℝ} {β : I → ℝ} {B}
    (hB : I.IsTameRepresentative (fun i => β i ^ 2 / I.U i) B) (zero : ∀ i, r i 0 = 0) (lip : ∀ i x y, |r i x - r i y| ≤ β i * dist x y) :
    ∃ ρ : φ.Flag Ω → I.K, Internal ρ ∧ (∀ {Y : φ.Flag Ω} {y}, Y.RepresentsFlag y → I.IsTameRepresentative (fun i => r i (y i) / I.U i) (ρ Y)) ∧
      ∀ Y Z, (ρ Y - ρ Z) ^ 2 ≤ B * Y.sqDist₂ Z := by
  have sq (i x y) : (r i x / I.U i - r i y / I.U i) ^ 2 ≤ β i ^ 2 / I.U i * (dist x y ^ 2 / I.U i) := by
    have := I.U_pos i
    calc _ = |r i x - r i y| ^ 2 / I.U i ^ 2 := by rw [sq_abs]; ring
      _ ≤ (β i * dist x y) ^ 2 / I.U i ^ 2 := by gcongr; exact lip i x y
      _ = _ := by ring
  have is {Y : φ.Flag Ω} {y} (h : Y.RepresentsFlag y) : I.IsTameRepresentative (fun i => r i (y i) / I.U i) (I.st fun i => r i (Y.out i) / I.U i) := by
    refine (Index.Tame.is ((hB.mul (Y.is_out.representsFlag_sqDist Flag.is_zero)).tame.sqrt.of_le (.of_forall fun i => Real.abs_le_sqrt ?_))).of_near
      (Index.is_zero_iff.1 (by simpa using hB.mul (h.representsFlag_sqDist Y.is_out))).sqrt (.of_forall fun i => Real.abs_le_sqrt (sq i _ _))
    simpa only [zero, zero_div, sub_zero] using sq i (Y.out i) 0
  exact ⟨_, ⟨fun ⟨y, h⟩ => ⟨fun i j => r i (y i j) / I.U i, fun j => is (h j)⟩⟩, is, fun Y Z =>
    (((is Y.is_out).sub (is Z.is_out)).pow 2).le (hB.mul (Y.is_out.representsFlag_sqDist Z.is_out)) (.of_forall fun i => sq i _ _)⟩

variable [Group G] [Finite G] (C : Marks W A)

theorem is_loc {y} (h : Y.RepresentsState y) : I.IsTameRepresentative (fun i => loc (C.flag i) (y i) / I.U i) (C.loc 0 Y) := by
  simpa using C.is_loc 0 h

theorem ht_of_layers (Λ : (W.generic I).State A) (ha : 0 ≤ a) (le : a ≤ b)
    (h : ∀ u > 0, ∃ N, Y.IsLayer u N ∧ N.StateTrueHeightLE 0 (C.loc 0 N - N.pair Λ + if u ∈ Set.Ioc a b then e else 0)) :
    Y.StateTrueHeightLE 0 (C.loc 0 Y - Y.pair Λ + (b - a) * e) := by
  refine ht_of_near fun ε pos => ?_
  set H := C.loc 0 Y - Y.pair Λ + (b - a) * e with hH
  obtain ⟨β, hβ, big⟩ : ∃ β : I.K, 0 < β ∧ (H + ε) ^ 2 < β * ε :=
    ⟨((H + ε) ^ 2 + 1) / ε, by positivity, by rw [div_mul_cancel₀ _ pos.ne']; linarith⟩
  choose r zero lip add dil self ex using fun i =>
    exists_regular (C.isMarking i) (le_add_of_nonneg_right (Real.sqrt_nonneg (β.out i * I.U i)))
  have tame : I.Tame fun i => ((mass fun v => ‖C.flag i v‖) + √(β.out i * I.U i)) ^ 2 / I.U i := by
    refine ((I.tame_const 2).mul (C.isTame.size.add β.is_out.tame)).of_le ((β.out_pos hβ).mono fun i k => ?_)
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity)]
    grw [add_sq_le, Real.sq_sqrt (by positivity)]
    field_simp; rfl
  obtain ⟨ρ, hρ, is, lip⟩ := exists_lipschitz (φ := W.generic I) (Ω := A) tame.is zero lip
  set B := I.st fun i => ((mass fun v => ‖C.flag i v‖) + √(β.out i * I.U i)) ^ 2 / I.U i
  have hB : 0 ≤ B := I.is_zero.le tame.is (.of_forall fun i => by have := I.U_pos i; positivity)
  have main : Y.pair Λ - ρ Y.flag ≤ (b - a) * e := by
    refine State.Seesaw.le_of_layers (σ := fun Y => Y.pair Λ - ρ Y.flag) (B := 2 * (Λ.pair Λ + B)) (by fun_prop)
      (by linarith [Λ.pair_nonneg Λ]) (fun Y u => ?_) (fun Y t ht => ?_) (fun Y Z => ?_) ha le fun u pos => ?_
    · have (Y Z : (W.generic I).State A) : ρ Y.flag + ρ Z.flag ≤ ρ (Y + Z).flag :=
        ((is Y.flag.is_out).add (is Z.flag.is_out)).le (is (Y.flag.is_out.add Z.flag.is_out))
          (.of_forall fun i => (add_div ..).symm.trans_le (div_le_div_of_nonneg_right (add i _ _) (I.U_pos i).le))
      have := this (Y ⊓ u • 1) (Y.above u)
      rw [State.below_add_above] at this
      linarith [State.pair_cut Y Λ u]
    · have := (t.is_out.mul (is Y.flag.is_out)).le (is (Y.flag.is_out.smul t.is_out)) ((t.out_nonneg ht).mono fun i k => by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (dil i _ _ k) (I.U_pos i).le)
      simp only [State.smul_pair ht, State.flag_smul]
      linarith
    · have : (Y.pair Λ - Z.pair Λ) ^ 2 ≤ _ * Λ.pair Λ := Flag.pair_sub_sq_le _ _ _
      linarith [lip Y.flag Z.flag, sq_nonneg (Y.pair Λ - Z.pair Λ + (ρ Y.flag - ρ Z.flag))]
    · obtain ⟨N, l, y, t, hy, ht, k⟩ := h u pos
      have := ((is_loc C hy).sub ht).le (is hy) <| k.mono fun i k => by
        have h₁ := self i _ k.1
        have h₂ := k.2
        simp only [deg, Pi.zero_apply, Real.exp_zero, one_mul] at h₁ h₂
        rw [sub_le_comm, ← sub_div, div_le_iff₀ (I.U_pos i)]
        linarith
      exact ⟨N, l, by linarith⟩
  have hε := H.is_out.add ε.is_out
  filter_upwards [((is_loc C Y.flag.is_out).sub hε).eventually_lt (is Y.flag.is_out) (by linarith),
    (hε.pow 2).eventually_lt (β.is_out.mul ε.is_out) big, β.out_pos hβ] with i lt big hβ
  have U := I.U_pos i
  rw [lt_div_iff₀ U, sub_mul, div_mul_cancel₀ _ U.ne'] at lt
  obtain ⟨y, fin, k⟩ := ex i _ _ lt
  rw [sub_sub_cancel, add_sub_cancel_left, dist_comm] at k
  have nn : 0 ≤ √(β.out i * I.U i) * dist (Y.flag.out i) y := by positivity
  refine ⟨y, ?_, fin, by linarith⟩
  have := pow_le_pow_left₀ nn (sub_nonneg.1 (ENNReal.toReal_nonneg.trans k)) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this
  grw [big] at this
  rw [div_le_iff₀ U]
  exact le_of_mul_le_mul_left (this.le.trans_eq (by ring)) (mul_pos hβ U)

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
