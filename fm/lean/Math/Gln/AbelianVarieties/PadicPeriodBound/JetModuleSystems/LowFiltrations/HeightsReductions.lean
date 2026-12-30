import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.LowFiltrations.LongSums
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ReductionOfGrading
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradingBinaryCuts
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.TorsionOfCuts

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Kt
open PP PeriodBoundConeSystems PeriodBoundConeSystems.Gw PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq ValLat
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] {I : Finset Name} {H R : ℝ}
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [LinearOrder ι]
theorem mem_pcS {s : ι} {S : W.M.Sub ι} {y} : y ∈ (pcS s S).1 ↔ ∃ x ∈ S.1, (∀ a < s, x a = 0) ∧ y = fun _ => x s := by
  have e : ∀ x : ι → W.M.W, act W.M.W (fun (_ : Unit) b => if b = s then (1 : K) else 0) x = fun _ => x s := fun x => by
    ext; exact (act_apply _ _ _).trans (by simp [ite_smul])
  have z : ∀ x, x ∈ (Sub.comap (M := W.M.toPP) (fun a b : ι => if a = b ∧ a < s then (1 : K) else 0) ⊥).1 ↔ ∀ a < s, x a = 0 := fun x => by
    rw [← mem_vanishingSub (W := W) (E := (· < s)), zr, show pj K (· < s) = fun a b : ι => if a = b ∧ a < s then (1 : K) else 0 from
      funext₂ fun _ _ => by unfold pj; split_ifs <;> rfl]
  exact ⟨fun ⟨x, h, k⟩ => ⟨x, h.1, (z x).1 h.2, k.symm.trans (e x)⟩, fun ⟨x, h, h', k⟩ => ⟨x, ⟨h, (z x).2 h'⟩, (e x).trans k.symm⟩⟩
theorem directSum_pieces_eq_graded {d : ι → ℕ} (hd : StrictMono d) (S : W.M.Sub ι) : HarderNarasimhan.directSumSub (pcS · S) = grS d 1 S := by
  have o : ∀ T : W.M.Sub ι, PeriodBoundConeSystems.rn 1 T = T := fun T => W.act.one _ T
  refine le_antisymm (fun x hx => ?_) (iSup_le fun a => ?_)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => (le_grS a) ?_
    obtain ⟨y, h, h', e⟩ := mem_pcS.1 ((HarderNarasimhan.mem_directSumSub _ _).1 hx a)
    rw [Pi.one_apply, o]
    refine mem_gradedPiece.2 ⟨y, h, fun b l => h' b (hd.lt_iff_lt.1 l), fun b => ?_⟩
    simp only [hd.injective.eq_iff, Pi.single_apply]
    split_ifs with k
    exacts [k ▸ congrFun e (), rfl]
  · rw [Pi.one_apply, o]
    intro y hy
    obtain ⟨x, h, h', e⟩ := mem_gradedPiece.1 hy
    refine (HarderNarasimhan.mem_directSumSub _ _).2 fun b => ?_
    rw [e]; split_ifs with k
    exacts [mem_pcS.2 ⟨x, h, fun c l => h' c (k ▸ hd l), rfl⟩, Submodule.zero_mem _]
end
theorem word {S : A.M.Sub ι} (h : WOn I S) : A.Word S := PP.Word.mono (by rintro _ ⟨x, a, b, -, e⟩; exact .gen ⟨x, a, b, e⟩) h
theorem bij_iff {K : Type} [Field K] (e : ι ≃ κ) (t : Matrix κ ι ℤ) : Bij (intCastMatrix₂ K t) ↔ ((t.submatrix e id).det : K) ≠ 0 := by
  have : (intCastMatrix₂ K (t.submatrix e id)).mulVec = Equiv.arrowCongr e.symm (.refl K) ∘ (intCastMatrix₂ K t).mulVec := rfl
  rw [Bij, ← (Equiv.arrowCongr e.symm (.refl K)).comp_bijective, ← this, Function.Bijective, mulVec_injective_iff_isUnit,
    mulVec_surjective_iff_isUnit, and_self, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Int.cast_det, intCastMatrix₂]
theorem log_le [Nonempty ι] : Real.log (2 * card ι + 2) ≤ 2 + Real.log (card ι) := by
  have a : (1 : ℝ) ≤ card ι := Nat.one_le_cast.2 card_pos
  refine (Real.log_le_log (by positivity) (show _ ≤ 2 * 2 * (card ι : ℝ) by linarith)).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul two_ne_zero two_ne_zero]
  linarith [Real.log_two_lt_d9]
theorem word_interval_at_prime (dg : Degree A) (P : Nat.Primes) (d : ι → ℕ) : ∀ k (S : A.M.Sub ι), A.Word S → IsDyadicBlockInvariant (W := A.toLeveledPartitionPartyModel) d k S →
    d1 (grS d 1 (A.red P S)) (grS d 1 (A.red P (cuts (fun i a => d a / 2 ^ i % 2 = 0) k S))) ≤ 2 * tc P (fun i a => d a / 2 ^ i % 2 = 0) k S
  | 0, _, _, _ => (d1_self _).le.trans (by simp [tc])
  | k + 1, S, w, i => by
    have lgG : ∀ Y : (A.res P).M.Sub ι, lg (grS d 1 Y) = lg Y := fun Y => length_gradedSubobject fun _ _ _ => rfl
    have ih := word_interval_at_prime dg P d k _ (cut_word (E := fun a => d a / 2 ^ k % 2 = 0) w) (by rw [PeriodBoundGradedLattices.Gr.cut, rationalProjection_eq_projection]; exact i.ct)
    have i' : IsDyadicBlockInvariant d (k + 1) (A.red P S) := fun c => (reduction_map_projection_le P _ S).trans ((A.red P).monotone (by rw [rationalProjection_eq_projection]; exact i c))
    have l : lg (ct (fun a => d a / 2 ^ k % 2 = 0) (A.red P S)) = lg (A.red P S) :=
      (length_sup_map_projection inf_le_right).trans ((add_comm _ _).trans (length_eq_map_add_ker _ _).symm)
    have e : grS d 1 (A.red P S) = grS d 1 (ct _ (A.red P S)) :=
      eq_of_le_of_val_le (iSup_mono fun _ => Hom.mono _ (i'.pc _)) ((lgG _).trans (l.trans (lgG _).symm)).le
    have t := (d1_map_le (fun _ _ => graded_mono₂) lgG _ _).trans (latticeDist_le_val_add_val_sub (L := (A.res P).M.Sub ι) (a := ct (fun a => d a / 2 ^ k % 2 = 0) (A.red P S))
      (b := A.red P (cut (fun a => d a / 2 ^ k % 2 = 0) S)) (sup_le_sup (le_inf ((A.red P).monotone inf_le_left) (reduction_ker_le_vanishingSub P _ S)) le_rfl)
      (sup_le ((A.red P).monotone le_sup_left) ((reduction_map_projection_le P _ S).trans ((A.red P).monotone le_sup_right))))
    have q := red_cut dg P (fun a => d a / 2 ^ k % 2 = 0) w
    simp only [val_eq_length] at t
    rw [l, A.reduction_length, A.reduction_length, length_cut₂] at t
    rw [A.reduction_length, length_cut₂] at q
    rw [e, tc]
    exact (d1_triangle _ _ _).trans ((add_le_add t ih).trans (by linarith))
variable (T : TauLaws dg) (HL : HtLaws dg C)
include T HL
theorem sub_lat {S S' : A.M.Sub ι} (w : A.Word S) (w' : A.Word S') {h : ℝ} (l : -dg.deg S + -dg.deg S' + 42 * C * mu (card ι) ≤ h) :
    -dg.deg (S ⊔ S') ≤ h ∧ -dg.deg (S ⊓ S') ≤ h ∧ HasTotalWeightAtMost h fun q => lg (A.red q S ⊓ A.red q S') - lg (S ⊓ S') := by
  have a := fun s => sum_sup dg T HL s w w' euclideanForm_posDef
  have := (HL.plain _ w).2
  have := (HL.plain _ w').2
  have := (HL.plain _ (Arith.word_sup w w')).1
  have := (HL.plain _ (Arith.word_inf w w')).1
  have := dg.nonpos _ (Arith.word_sup w w')
  have := dg.nonpos _ (Arith.word_inf w w')
  have b := a ∅
  rw [Finset.sum_empty] at b
  refine ⟨by linarith, by linarith, fun s => le_trans (Finset.sum_congr rfl fun q _ => congrArg _ ?_).le ((le_sub_iff_add_le.2 (le_sub_iff_add_le.2 (a s))).trans (by linarith))⟩
  have u := modular S S'
  have v := modular (A.red q S) (A.red q S')
  simp only [val_eq_length, A.reduction_length] at u v ⊢
  linarith
theorem sub_gr [Nonempty ι] [LinearOrder ι] (l : Real.log (card ι) ^ 2 ≤ H) (H1 : 1 ≤ H) : ∃ f : A.M.Sub ι → Nat.Primes → ℝ, (∀ S q, 0 ≤ f S q) ∧ ∀ S, A.Word S →
    ∑ s, -dg.deg (pcS (W := A.toLeveledPartitionPartyModel) s S) ≤ -dg.deg S + 75 * C * (H * card ι) ∧ HasTotalWeightAtMost (-dg.deg S + 75 * C * (H * card ι)) (f S) ∧
    ∀ q, d1 (HarderNarasimhan.directSumSub fun s => pcS s (A.red q S)) (HarderNarasimhan.directSumSub fun s => A.red q (pcS (W := A.toLeveledPartitionPartyModel) s S)) ≤ 2 * f S q := by
  obtain ⟨d, hd, b⟩ : ∃ d : ι → ℕ, StrictMono d ∧ ∀ a, d a < card ι :=
    ⟨fun a => (monoEquivOfFin ι rfl).symm a, fun a b l => (monoEquivOfFin ι rfl).symm.strictMono l, fun a => Fin.is_lt _⟩
  obtain ⟨k, hk, k2⟩ : ∃ k : ℕ, card ι < 2 ^ k ∧ k ≤ 2 * Real.log (card ι) + 1 := ⟨_, Nat.lt_pow_succ_log_self one_lt_two _, by
    have := Real.log_le_log (by positivity) (show (2 : ℝ) ^ Nat.log 2 (card ι) ≤ card ι by exact_mod_cast Nat.pow_log_le_self 2 card_ne_zero)
    rw [Real.log_pow] at this
    push_cast; nlinarith [Real.log_two_gt_d9, (Nat.log 2 (card ι)).cast_nonneg (α := ℝ)]⟩
  refine ⟨fun S q => tc q (fun i a => d a / 2 ^ i % 2 = 0) k S, fun _ _ => cutTorsion_nonneg_and_sum_le_height _ _ _ _, fun S w => ?_⟩
  have e : grS (W := A.toLeveledPartitionPartyModel) d 1 S = cuts (fun i a => d a / 2 ^ i % 2 = 0) k S := by
    refine eq_of_le_of_val_le (iSup_le fun a => (A.act.one _ _).le.trans fun y hy => ?_) ((length_cuts _).trans (length_gradedSubobject fun _ _ _ => rfl).symm).le
    obtain ⟨x, hx, l, e⟩ := mem_gradedPiece.1 hy
    have z : ∀ a, d a / 2 ^ k = 0 := fun a => Nat.div_eq_of_lt ((b a).trans hk)
    refine Set.mem_of_eq_of_mem (funext fun p => ?_) (le_cuts d (d a) _ S x hx l fun p k => (k ((z _).trans (z _).symm)).elim)
    rw [e, pv]; congr
  have t := fun s => height_cutTorsion_bound T HL (Q := euc ι) euclideanForm_posDef (E := fun i a => d a / 2 ^ i % 2 = 0) (fun _ => euclideanForm_coordProj_le _) s k S w
  have w' := cuts_word (E := fun i a => d a / 2 ^ i % 2 = 0) k w
  have p := (HL.plain _ w).2
  have p' := (HL.plain _ w').1
  have n := dg.nonpos _ w'
  have C0 := zero_le_one.trans HL.one_le
  have m : C * mu (card ι) + k * (2 * (C * mu (2 * card ι))) ≤ 75 * C * (H * card ι) := by
    have u : mu (card ι) ≤ card ι * (2 + Real.log (card ι)) := mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg _)
    have v := Real.log_natCast_nonneg (card ι)
    calc _ ≤ C * (card ι * (2 + Real.log (card ι))) + (2 * Real.log (card ι) + 1) * (2 * (C * (4 * (card ι * (2 + Real.log (card ι)))))) := by
          gcongr
          exacts [mul_nonneg zero_le_two (mul_nonneg C0 (mu_nonneg _)), (mu_two_mul _).trans (by linarith)]
      _ = C * card ι * (16 * Real.log (card ι) ^ 2 + 41 * Real.log (card ι) + 18) := by ring
      _ ≤ C * card ι * (75 * H) := by gcongr; nlinarith [sq_nonneg (Real.log (card ι) - 1)]
      _ = _ := by ring
  have wp : ∀ s, A.Word (pcS (W := A.toLeveledPartitionPartyModel) s S) := fun s => Word.map _ (Word.inf w (Word.comap _ (Word.bot _)))
  refine ⟨?_, fun s => by linarith [t s], fun q => ?_⟩
  · have := t ∅
    rw [Finset.sum_neg_distrib, ← T.deg_dsum _ wp, directSum_pieces_eq_graded hd, e]
    rw [Finset.sum_empty] at this
    linarith
  · have := word_interval_at_prime dg q d k S w (dyadicInterval_of_lt_pow fun a => (b a).trans hk)
    rw [← e, ← directSum_pieces_eq_graded hd S, Arith.red_tensorDirectSum, ← directSum_pieces_eq_graded hd] at this
    refine le_of_eq_of_le (congrArg _ (eq_of_le_of_val_le ((graded_directSum_le (fun _ _ _ => rfl) _).trans_eq ?_) (length_gradedSubobject fun _ _ _ => rfl).ge).symm) this
    exact congrArg _ (funext fun _ => (A.res q).act.one _ _)

end Kt
end JetModuleSystems.U
