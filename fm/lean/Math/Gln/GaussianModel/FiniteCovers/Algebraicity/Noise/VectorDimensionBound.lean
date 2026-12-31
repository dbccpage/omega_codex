import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.BoxesClassicalNoises
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter
open scoped Pointwise

namespace FiniteCoverTheory.DivisibilityMarkings.Fibre.State
variable {I : Index} {φ : Fibre I} {A : FinAb I} {s F Ξ : ∀ i, Set (A i)} {Y : φ.State A} {c n ζ : I.K} {r : I → ℕ}

theorem Receives.sq_le (h : Y.Receives s) (le : Y ≤ 1) (cover : ∀ i x, x ∈ F i + s i)
    (hc : I.IsTameRepresentative (fun i => Real.log (F i).ncard / I.U i) c) : (A.size - Y.dim) ^ 2 ≤ 400000000 * c * A.size := by
  choose f hf g hg e using cover
  let γ (V : φ.Flag (A.prod A)) : φ.Flag (A.prod A) := V.move fun i => gate (f i)
  let V := (prod 1 Y).map ((FinAb.Hom.fst A A).prod (.coprod (.id A) (.id A)))
  have hV : V.flag = γ (prod 1 Y).flag := by
    have fix := h A g (.of_forall hg)
    rw [Flag.Mor] at fix
    rw [flag_shear, flag_prod, flag_one]
    conv_rhs => rw [← fix]
    exact (Flag.move_congr (.of_forall fun i x => by simpa [add_assoc, add_comm (g i _)] using (e i x.1).symm)).trans (Flag.move_move _).symm
  let E : φ.State (A.prod A) := prod 1 ⊥
  have near : (γ E.flag).sqDist₂ E.flag ≤ 200000000 * c := by
    have k := (is_read (φ := φ) (Ω := A) fun _ => isReading_top).oplus (is_read (Ω := A) fun _ => isReading_bot)
    have := ((k.move (Ω' := A.prod A) fun i => gate (f i)).representsFlag_sqDist k).le ((I.is_ofNat 200000000).mul hc) (.of_forall fun i => by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (I.U_pos i)]
      refine ((φ.S i).sheared_read_le isReading_top isReading_bot (k := (F i).ncard) fun x y => ?_).trans (by norm_num)
      exact (Set.ncard_image_le (Set.toFinite _)).trans <| (Set.ncard_le_ncard (t := (y + ·) '' F i)
        (by rintro _ ⟨x', y', -, rfl : y' = y, rfl⟩; exact ⟨_, hf i x', rfl⟩)).trans (Set.ncard_image_le (Set.toFinite _)))
    have e : E.flag = (φ.read A fun _ => ⊤).oplus (φ.read A fun _ => ⊥) + φ.one _ 1 := by
      rw [← Flag.one_oplus_one, Flag.oplus_add_oplus]
      simp [E]
    simp only [γ, e, Flag.move_add, Flag.move_one]
    exact (Flag.sqDist_add_le ..).trans this
  have p : E.pair V = Y.dim := by
    have d := V.dim_map_add_ker (.snd A A)
    rw [dim_ker, subgroup_ker, map_map, show (FinAb.Hom.snd A A).comp (.prod _ (.coprod (.id A) (.id A))) = .coprod (.id A) (.id A) from rfl,
      map_coprod, map_id, map_id, sup_eq_left.2 le, dim_one, ← one_prod_one,
      show State.pull (prod 1 1) (.snd A A) ⊥ = E from ext_mem fun x => by
        simp +contextual [E, mem_prod, -one_prod_one], State.pair_comm] at d
    have : V.dim = (prod (1 : φ.State A) Y).dim := by
      rw [dim, State.pair, hV, flag_one, ← Flag.move_one (Ω := A.prod A) (e := fun i => gate (f i))]
      exact Flag.pair_move _
    rw [dim_prod, dim_one] at this
    linarith
  have := Flag.pair_sub_sq_le (γ E.flag) E.flag V.flag
  rw [← State.pair, p, hV, Flag.pair_move, Flag.pair_move, ← State.pair, ← State.pair, pair_prod, pair_prod, bot_pair, add_zero,
    pair_one, dim_one] at this
  have q : Y.pair Y ≤ A.size := by simpa using pair_mono le le
  nlinarith [Flag.sqDist_nonneg₂ (γ E.flag) E.flag, Y.pair_nonneg Y]

variable (few : I.Tame fun i => r i) (roots : ∀ i, FewRoots (A i) (r i)) (pos : 0 < ζ)
  (h : ∀ α : ∀ i, A i, (∀ᶠ i in I.𝒰, α i ∈ Ξ i) → φ.ray α ζ ≤ Y) (hn : I.IsTameRepresentative (fun i => Real.log (Ξ i).ncard / I.U i) n)
include few roots pos h hn

private theorem size_le_add (le : Y ≤ 1) : ∃ e, n ≤ Y.dim + (I.st (r ·) + 1) * ζ + e ∧
    e ^ 2 ≤ 400000000 * ((I.st (r ·) + 1) * ζ) * A.size := by
  classical
  obtain ⟨L, two, hL⟩ := exists_nat_of_size pos.le
  have L0 (i) : 0 < L i := Nat.zero_lt_of_lt (two i)
  choose T _ free mem card using fun i => isFree_empty.extend (two i) (roots i) (Ξ i)
  choose T' sub free' _ card' using fun i => (free i).extend (two i) (roots i) .univ
  choose F small cover using fun i => (free' i).cover (L0 i)
  have log {a b : ℕ} (i) (h : a ≤ b) : Real.log a / I.U i ≤ Real.log b / I.U i := div_le_div_of_nonneg_right
    (a.eq_zero_or_pos.elim (fun e => by simp [e, Real.log_natCast_nonneg]) fun p => Real.log_le_log (mod_cast p) (mod_cast h)) (I.U_pos i).le
  have nn (a : ℕ) (i) : 0 ≤ Real.log a / I.U i := div_nonneg (Real.log_natCast_nonneg a) (I.U_pos i).le
  replace small (i) : Real.log (F i).ncard / I.U i + (T' i).card * (Real.log (L i) / I.U i) ≤ Real.log (Nat.card (A i)) / I.U i := by
    have := L0 i
    have : 0 < (F i).ncard := (Set.ncard_pos).2 (Set.Nonempty.of_add_left ⟨0, cover i 0⟩)
    refine le_of_eq_of_le ?_ (log i (small i))
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div, mul_div_assoc]
  have tF : I.Tame fun i => Real.log (F i).ncard / I.U i := A.tame.of_le (.of_forall fun i =>
    (abs_of_nonneg (nn ..)).trans_le (log i (Set.ncard_le_card _)))
  have tame (S : ∀ i, Finset (A i)) (k : ∀ i, S i ⊆ T' i) : I.Tame fun i => (S i).card :=
    (A.tame.is.div hL pos.ne').tame.of_le ((hL.eventually_pos pos).mono fun i p => by
      rw [Nat.abs_cast]
      exact (Nat.cast_le.2 (Finset.card_le_card (k i))).trans ((le_div_iff₀ p).2 (by linarith [small i, nn (F i).ncard i])))
  have bound {x m : I → ℕ} {a b} (ha : I.IsTameRepresentative (fun i => Real.log (x i) / I.U i) a) (hb : I.IsTameRepresentative (fun i => m i) b)
      (k : ∀ i, x i ≤ L i ^ (r i + 1) * (3 * L i) ^ m i) : a ≤ (I.st (r ·) + 1) * ζ + b * (0 + ζ) := by
    refine ha.le (((few.is.add I.is_one).mul hL).add (hb.mul ((Index.is_zero_iff.2 (I.tame_const (Real.log 3)).div_U).add hL)))
      (.of_forall fun i => (log i (k i)).trans_eq ?_)
    have := L0 i
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  have t₁ := tame T sub
  have t₂ := tame (fun i => T' i \ T i) fun _ => Finset.sdiff_subset
  have t := (t₂.is.add t₁.is).congr (g := fun i => (T' i).card) (.of_forall fun i => mod_cast Finset.card_sdiff_add_card_eq_card (sub i))
  obtain ⟨Z, noise, dim, -, spans⟩ := φ.exists_rays (J := fun i => ↥(T' i \ T i)) (by simpa only [Fintype.card_coe] using t₂)
    (fun _ a => a.1) (W := fun i _ => Real.log (L i)) ((t₂.is.mul hL).congr (.of_forall fun i => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, max_eq_left (Real.log_natCast_nonneg _), nsmul_eq_mul, mul_div_assoc]))
  have got : Y.Receives fun i => ∑ a ∈ T i, mults a (Real.exp (Real.log (L i))) :=
    Receives.sum t₁ fun α m => (spans_mults hL _).1 (h α (m.mono fun i m => by simpa using mem i _ m))
  have sq := (((spans (Y ⊔ Z)).1 le_sup_right).add (got.mono le_sup_left (.of_forall fun _ => subset_rfl))).sq_le
    (sup_le le noise.le_one) (fun i x => by
      rw [Real.exp_log (mod_cast L0 i), Finset.sum_coe_sort _ (mults · (L i)), Finset.sum_sdiff (sub i)]
      exact cover i x) tF.is
  refine ⟨_, ?_, sq.trans (mul_le_mul_of_nonneg_right ?_ (dim_one (φ := φ) ▸ dim_nonneg 1))⟩
  all_goals
    have : _ ≤ A.size := (tF.is.add (t.mul hL)).le A.tame.is (.of_forall small)
    have : A.size ≤ _ := bound A.tame.is t (by simpa using card')
    linarith [bound hn t₁.is card, I.is_zero.le tF.is (.of_forall fun _ => nn ..), Y.dim_sup_add_inf Z, (Y ⊓ Z).dim_nonneg]

theorem size_le_dim : n ≤ Y.dim := by
  refine le_trans (le_of_forall_pos_le_add fun ε ε0 => ?_) (dim_mono (inf_le_left (b := 1)))
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt (lt_min pos (lt_min (half_pos ε0) (pow_pos (half_pos ε0) 2)))
    (max 1 (max (I.st (r ·) + 1) (400000000 * (I.st (r ·) + 1) * A.size)))
  simp only [max_mul_of_nonneg _ _ δ0.le, lt_min_iff, max_lt_iff] at lt
  obtain ⟨e, a, b⟩ := size_le_add (Y := Y ⊓ 1) few roots δ0
    (fun α m => le_inf ((ray_mono (by linarith [lt.1.1])).trans (h α m)) isSelfPairedNoise_ray.le_one) hn inf_le_right
  have : e ≤ ε / 2 := le_of_sq_le_sq (by linarith [lt.2.2.2.2]) (half_pos ε0).le
  linarith [lt.2.1.2.1]

end FiniteCoverTheory.DivisibilityMarkings.Fibre.State
