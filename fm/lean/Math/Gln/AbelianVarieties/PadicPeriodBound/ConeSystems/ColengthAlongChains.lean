import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ReductionOfGrading
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLaws
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.HeightImagePreimage
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowHeightMembers

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
open Classical PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
theorem latticeDist_eq_inv_card_mul {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {b : Base}
    (L : StableSubobjectLattices W rp b) {ι j} (x y : L.T ι j) : d1 x y = (card (ι.ι j × (rp j).B) : ℝ)⁻¹ * d1 (L.e x) (L.e y) := by
  rw [d1, L.val_e, L.val_e, L.e_sup, L.e_inf, ← mul_sub]; rfl
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} (W : BoundedHeightWordSystem dg b F) {ι : ExponentialSizeIndexSets b}
theorem st {j} (x : W.L.T ι j) : Stable (W.L.e x) := stable_iff_for_grading.1 (W.L.lattice_member_stable x)
theorem inv_card_mul_length_reductionAtPrime {j} {v : Plc (F.L j)} (D : ResidueQuotientAtPlace v) (x : W.L.T ι j) :
    (card (ι.ι j × D.rp.B) : ℝ)⁻¹ * lg (reductionAtPrime D (W.L.e x)) = val x := by
  have f : (0 : ℝ) < card D.rp.B := Nat.cast_pos.2 card_pos
  have g : (0 : ℝ) < card (B (F.L j)) := Nat.cast_pos.2 card_pos
  have n : (0 : ℝ) < card (ι.ι j) := Nat.cast_pos.2 card_pos
  have k : ∀ y : W.L.T ι j, A.Word (W.L.e y) → lg (reductionAtPrime D (W.L.e y)) = card (ι.ι j) * card D.rp.B * val y := fun y w => by
    rw [eq_div_of_mul_eq g.ne' (length_reductionAtPrime_mul_card D dg (st W y) w), W.L.val_e, card_prod, Nat.cast_mul]
    field_simp
  rw [card_prod, Nat.cast_mul, inv_mul_eq_iff_eq_mul₀ (mul_pos n f).ne']
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨y, w, d⟩ := (W.dense ι j).ge (Set.mem_univ x) (ε / (card (ι.ι j) * (card (B (F.L j)) + card D.rp.B))) (by positivity)
  have a : |lg (reductionAtPrime D (W.L.e x)) - lg (reductionAtPrime D (W.L.e y))| ≤ d1 (W.L.e x) (W.L.e y) :=
    (abs_val_sub_le (reductionAtPrime D _) (reductionAtPrime D _)).trans ((d1_map _ _ _).trans (d1_map_le (f := A.red v.p (ι := ι.ι j × B (F.L j)))
      (A.red _).monotone (A.reduction_length _) _ _))
  have c := latticeDist_eq_inv_card_mul W.L x y
  rw [card_prod, Nat.cast_mul, eq_inv_mul_iff_mul_eq₀ (mul_pos n g).ne'] at c
  have e := mul_le_mul_of_nonneg_left (abs_val_sub_le x y) (mul_pos n f).le
  rw [← abs_of_pos (mul_pos n f), ← abs_mul, abs_of_pos (mul_pos n f), mul_sub, abs_le] at e
  rw [lt_div_iff₀ (by positivity)] at d
  rw [k y w, ← c, abs_le] at a
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [a.1, a.2, e.1, e.2]
variable (D : ∀ j (v : Plc (F.L j)), ResidueQuotientAtPlace v)
abbrev WindowLattices (A : Arith) (b : Base) (v : Win F) := StableSubobjectLattices (fun j => A.res (v j).p) (fun j => (D j (v j)).rp) b
theorem exists_map_reductionAtPrime {v : Win F} (Z : WindowLattices D A b v) (ι j) : ∃ r : LengthPreservingMonotoneMap (W.L.T ι j) (Z.T ι j), ∀ x, Z.e (r.f x) = reductionAtPrime (D j (v j)) (W.L.e x) := by
  choose f hf using fun x : W.L.T ι j => Z.lift (S := reductionAtPrime (D j (v j)) (W.L.e x)) ((integrallyStable_reduction _ (st W x)).stable_of_stable_under_integers _)
  have hv : ∀ x, val (f x) = val x := fun x => by rw [Z.val_e, hf]; exact inv_card_mul_length_reductionAtPrime W _ x
  exact ⟨⟨⟨f, fun x y l => Z.le_of (by rw [hf, hf]; exact reductionAtPrime_mono _ (OrderHomClass.mono W.L.e l))⟩, hv, RkLat.eq_top_of_val (by
    change val ⊤ ≤ val (f ⊤)
    rw [hv, Z.val_e, W.L.val_e, TopHomClass.map_top, TopHomClass.map_top, length_top_eq, length_top_eq, (A.res _).mass, A.mass, mul_one, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero), inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)])⟩, hf⟩
theorem most_of {H : ℕ → ℝ} (f : ∀ j, Plc (F.L j) → ℝ) (f0 : ∀ j v, 0 ≤ f j v) (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ),
    ∀ Q : Finset (Plc (F.L j)), ∑ v ∈ Q, Real.log v.p.1 * f j v ≤ C * (H j * card (ι.ι j × B (F.L j)))) :
    ∀ᶠ v in Most b F H, Tendsto (fun j => (card (ι.ι j × (D j (v j)).rp.B) : ℝ)⁻¹ * f j (v j)) b.U (𝓝 0) :=
  Filter.CountableGenerateSets.basic ⟨fun j v => (card (ι.ι j × (D j v).rp.B) : ℝ)⁻¹ * f j v,
    ⟨fun j v => mul_nonneg (by positivity) (f0 j v), C, h.mono fun j h Q => by
      simp only [← mul_assoc, wt_eq]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)]
      exact (h Q).trans_eq (by ring)⟩, rfl⟩
theorem reductionColength_nonneg {L ι : Type} [Field L] [NumberField L] [Fintype ι] {v : Plc L} (D : ResidueQuotientAtPlace v) (S S' : A.M.Sub (ι × B L)) : 0 ≤ csS D S S' :=
  sub_nonneg.2 (subobject_length_mono (sup_le (reductionAtPrime_mono D le_sup_left) (reductionAtPrime_mono D le_sup_right)))
variable {W} {H : ℕ → ℝ} (hH : Bud b H)
include hH
theorem low' {C j} {x : W.L.T ι j} (h : x ∈ (W.g H ι).Low C j) : A.Word (W.L.e x) ∧
    HeightForForm dg (W.L.e x) (EmbeddingNormSqForm (F.L j) (ι.ι j)) ≤ C * (H j * card (ι.ι j × B (F.L j))) := by
  have := (W.low _ _ _ _ _).1 h
  rwa [max_eq_left (hH j)] at this
theorem chain_colength_small_at_most_primes (z : ∀ j, ℕ → A.M.Sub Unit) (n : ℕ → ℕ) (s : ∀ j i, z j i ∈ A.steps) (hn : ∀ j, n j * b.H₀ j ≤ 2 * H j)
    (c : ∀ j, ℕ → W.L.T ι j) (e : ∀ j i, c j i = (W.L.dsV ι j).f fun _ => z j i) (hc : ∀ j, PeriodBoundGradedLattices.Chn (c j) (n j)) {x y : ∀ j, W.L.T ι j} {C₁ C₂}
    (hx : ∀ᶠ j in (b.U : Filter ℕ), x j ∈ (W.g H ι).Low C₁ j) (hy : ∀ᶠ j in (b.U : Filter ℕ), y j ∈ (W.g H ι).Low C₂ j) :
    ∀ᶠ v in Most b F H, ∀ (Z : WindowLattices D A b v) (r : ∀ j, LengthPreservingMonotoneMap (W.L.T ι j) (Z.T ι j)), (∀ j x, Z.e ((r j).f x) = reductionAtPrime (D j (v j)) (W.L.e x)) →
      Tendsto (fun j => PeriodBoundGradedLattices.jt (fun i => (r j).f (c j i)) (n j) ((r j).f (x j)) ((r j).f (y j)) - PeriodBoundGradedLattices.jt (c j) (n j) (x j) (y j)) b.U (𝓝 0) := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨a, ha⟩ := GB.exists_eventually_size_bound W.small ι
  let δ := fun j v (p q : W.L.T ι j) => csS (D j v) (W.L.e p) (W.L.e q)
  refine (most_of D (ι := ι) (fun j v => ∑ i ∈ Finset.range (n j), (δ j v (x j ⊓ c j i) (c j (i + 1)) + δ j v (y j ⊓ c j i) (c j (i + 1)) +
    δ j v (x j ⊓ c j i ⊔ c j (i + 1)) (y j ⊓ c j i ⊔ c j (i + 1)))) (fun j v => Finset.sum_nonneg fun _ _ =>
      add_nonneg (add_nonneg (reductionColength_nonneg _ _ _) (reductionColength_nonneg _ _ _)) (reductionColength_nonneg _ _ _)) (C₁ + C₂ + 16 * (1 + 40 * (C * a))) ?_).mono fun v t Z r hr => ?_
  · filter_upwards [ha, hx, hy] with j u hx hy Q
    have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
    have o := b.ge j
    have a0 : 0 ≤ C * a := mul_nonneg C0 (nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le o))
    have N0 : (0 : ℝ) ≤ card (ι.ι j × B (F.L j)) := Nat.cast_nonneg _
    have p0 := mul_nonneg (zero_le_one.trans o) N0
    have p1 := mul_nonneg a0 p0
    have t := height_telescope_chain (hc j) (w := fun p => A.Word (W.L.e p)) (fun p q k k' => by
        rw [W.L.e_sup, W.L.e_inf]; exact ⟨Arith.word_sup k k', Arith.word_inf k k'⟩) (fun p => HeightForForm dg (W.L.e p) (EmbeddingNormSqForm (F.L j) (ι.ι j)))
      (fun p q => ∑ v ∈ Q, Real.log v.p.1 * δ j v p q) (m := (1 + 40 * (C * a)) * (b.H₀ j * card (ι.ι j × B (F.L j))))
      (fun p q k k' => by
        rw [W.L.e_sup, W.L.e_inf]
        exact (sum_cs dg Ta Hl (D j) Q (st W p) k (st W q) k').trans (add_le_add le_rfl (by linarith [mul_le_mul_of_nonneg_left u.mu_le C0])))
      (fun p k => le_trans (by linarith) (u.lower C0 (Fl _) _ k))
      (fun i => by
        rw [e, W.L.lattice_directSum_eq]
        exact (GK.height_restriction_le Ta Hl (Fl _) u fun _ => s j i).imp_right fun k => k.trans (by linarith))
      (low' hH hx).1 (low' hH hy).1
    simp only [Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib] at t ⊢
    have q : (7 * n j + 2) * b.H₀ j ≤ 16 * H j := by nlinarith [hn j, hH j]
    have q' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q N0) (show 0 ≤ 1 + 40 * (C * a) by positivity)
    linarith [(low' hH hx).2, (low' hH hy).2]
  · refine squeeze_zero_norm (fun j => (abs_joinSum_sub_le (r j) (hc j) _ _).trans_eq ?_) (by simpa only [mul_zero] using t.const_mul 2)
    have k : ∀ p q, cs (r j) p q = (card (ι.ι j × (D j (v j)).rp.B) : ℝ)⁻¹ * δ j (v j) p q := fun p q => by
      rw [cs, Z.val_e, Z.val_e, Z.e_sup, hr, hr, hr, W.L.e_sup, ← mul_sub]; rfl
    simp only [cj, k, ← mul_add, ← Finset.mul_sum]
theorem most_gr (hC : CutGoal) {d} {ρ : RenamingFamily ι} (f : Fib d ρ) {x : ∀ j, W.L.T ι j} {C₁} (hx : ∀ᶠ j in (b.U : Filter ℕ), x j ∈ (W.g H ι).Low C₁ j) :
    ∀ᶠ v in Most b F H, ∀ (Z : WindowLattices D A b v) (r : ∀ j, LengthPreservingMonotoneMap (W.L.T ι j) (Z.T ι j)), (∀ j x, Z.e ((r j).f x) = reductionAtPrime (D j (v j)) (W.L.e x)) →
      Tendsto (fun j => d1 ((Z.grV ι j (d j) (ρ j)).f ((r j).f (x j))) ((r j).f ((W.L.grV ι j (d j) (ρ j)).f (x j)))) b.U (𝓝 0) := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, ha⟩ := GB.exists_eventually_size_bound W.small ι
  choose d' lt o e using fun j => @hC A _ _ (d j)
  refine (most_of D (ι := ι) (fun j v => dc (D j v) (d' j) (Nat.log 2 (card (ι.ι j)) + 1) (W.L.e (x j))) (fun j v => levelDefect_nonneg _ _ _ _)
    (C₁ + C * (2 * c) + (8 * c + 6) * (C * (64 * c))) ?_).mono fun v t Z r hr => ?_
  · filter_upwards [ha, hx] with j u hx Q
    obtain ⟨w, l⟩ := low' hH hx
    have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
    refine (sum_colength_defect_le dg (d' j) (D j) Q _ _ (st W _) w).trans ?_
    have t := height_cutTorsion_bound Ta Hl (Q := EmbeddingNormSqForm (F.L j) (ι.ι j)) (chartLaws_holds.pos _) (E := ev (d' j) _) numberFieldForm_coordProj_le (Q.image (·.p)) (Nat.log 2 (card (ι.ι j)) + 1) _ w
    have m := marg u (hH j) C0 (Nat.le_mul_of_pos_left _ four_pos)
    have lo := u.lower C0 (Fl _) _ (cuts_word (E := ev (d' j) _) (Nat.log 2 (card (ι.ι j)) + 1) w)
    have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le u.one)
    have hh : C * (2 * c * (b.H₀ j * card (ι.ι j × B (F.L j)))) ≤ C * (2 * c * (H j * card (ι.ι j × B (F.L j)))) := by
      gcongr; nlinarith [b.ge j, hH j]
    have p := mul_nonneg C0 (mu_nonneg (2 * card (ι.ι j × B (F.L j))))
    have p' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (card (ι.ι j)) + 1)) p
    linarith
  · refine squeeze_zero' (.of_forall fun _ => d1_nonneg _ _) (hx.mono fun j hx => ?_) (by simpa only [mul_zero] using t.const_mul 2)
    have q : (Z.grV ι j (d j) (ρ j)).f ((r j).f ((W.L.grV ι j (d j) 1).f (x j))) = (r j).f ((W.L.grV ι j (d j) (ρ j)).f (x j)) :=
      eq_of_le_of_val_le (Z.le_of (by
        rw [Z.e_gr _ _ _ (f j), hr, hr, W.L.e_gr _ _ _ (f j), W.L.e_gr _ _ _ fun _ _ _ => rfl]
        exact graded_class_eq _ _)) (by simp only [LengthPreservingMonotoneMap.hv, le_refl])
    have k := grading_reduction_of_stable_of_word (D j (v j)) dg (d' j) (ρ := ρ j) (fun a a' h => f j a a' (le_antisymm ((o j _ _).1 h.le) ((o j _ _).1 h.ge))) _ _
      (st W _) (low' hH hx).1 (dyadicInterval_of_lt_pow fun a => (lt j a.1).trans (Nat.lt_pow_succ_log_self one_lt_two _))
    rw [← e j, grS_congr fun a a' => o j a.1 a'.1, grS_congr (d' := fun x : _ × _ => d' j x.1) fun a a' => o j a.1 a'.1] at k
    rw [← q, latticeDist_eq_inv_card_mul, Z.e_gr _ _ _ (f j), Z.e_gr _ _ _ (f j), hr, hr, W.L.e_gr _ _ _ fun _ _ _ => rfl, mul_left_comm]
    exact mul_le_mul_of_nonneg_left k (by positivity)

end Gw
end PeriodBoundConeSystems
