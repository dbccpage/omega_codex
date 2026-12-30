import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.RankOneIdempotent
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.UnitBallNorms
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.WordDecomposition
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceRotation
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.CyclicArcs
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.DigitVectorWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.SandwichUnit

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData TruncatedWittModel

private def digitWordLetter {K : Type} [Field K] (X : Src K) (d : ℕ → Fin 3 → ℕ) (h : ∀ x w, d x w < qq X)
    (x : ℕ) : SiV X :=
  fun w => ⟨d x w, h x w⟩

private theorem padicAlgCl_norm_sub_le_max₆ {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := IsUltrametricDist.norm_add_le_max a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at this

theorem targetSumsNearPowerBounded_holds : TargetSumsNearPowerBounded := by
  intro p _ K _ X hX om hA W0 Mv hW hAx hTr hTg ka m c0 hm hmk wep wj f1 f2 n₀ hkn hwep hwj
    hf1 hf2 hWep hF1 hBlk N i d ta c hN hpat
  obtain ⟨k, rfl⟩ : ∃ k, ka = k + 1 := ⟨ka - 1, by omega⟩
  have hAx' := hAx
  obtain ⟨hfr, hT, -, -, -, -⟩ := hAx'
  have : Module.Free (PowerQuotientRing W0 (p : W0) (k + 1)) (Mv.L (k + 1)) := (hfr (k + 1)).1
  have : Module.Finite (PowerQuotientRing W0 (p : W0) (k + 1)) (Mv.L (k + 1)) := (hfr (k + 1)).2.1
  dsimp only [DigitBackgroundSet.IsWordPattern] at hpat
  obtain ⟨hn0, ha0, ha1, ha2, hdq, hper, haval, -, hblkn, hpw, hpb, hbg, -, -, -, -, -, -, hd3,
    hd4, -⟩ := hpat
  set n := i.factorial with hndef
  have hn : 0 < n := Nat.factorial_pos i
  set blk := f1 ++ (List.finRange X.J).flatMap
    (fun j => (List.replicate N ((wj j).map (DigitBackgroundSet.prj j))).flatten) ++ f2 with hblk
  set L := wep.length with hL
  have hblk0 : 0 < blk.length := by
    have : 0 < f1.length := Nat.pos_of_ne_zero (fun h => hF1.1 (List.eq_nil_of_length_eq_zero h))
    rw [hblk]
    simp only [List.length_append]
    omega
  have hltp : ∀ x, digitWordLetter X d hdq (x % n) = digitWordLetter X d hdq x := by
    intro x; funext w; apply Fin.ext; simp only [digitWordLetter]; rw [hper]
  have hltn : ∀ x, digitWordLetter X d hdq (x + n) = digitWordLetter X d hdq x := by
    intro x; rw [← hltp (x + n), Nat.add_mod_right, hltp]
  have memarc : ∀ st len x, x < len → (st + x) % n ∈ DigitBackgroundSet.arc n st len :=
    fun st len x hx => Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, rfl⟩
  have hrng : 0 < L → ∀ j, blk.length ≤ (n - (X.la j n).val + n - ta % n) % n ∧
      (n - (X.la j n).val + n - ta % n) % n + L ≤ n := by
    intro hL0 j
    have hr : (n - (X.la j n).val + n - ta % n) % n < n := Nat.mod_lt _ hn
    constructor
    · by_contra h
      push Not at h
      have m1 := memarc (n - (X.la j n).val) L 0 hL0
      rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod ta (n - (X.la j n).val) n 0 hn] at m1
      have m2 := memarc ta blk.length ((n - (X.la j n).val + n - ta % n) % n + 0) (by omega)
      exact Finset.disjoint_left.1 (hd4 j) m1 m2
    · by_contra h
      push Not at h
      have m1 := memarc (n - (X.la j n).val) L (n - (n - (X.la j n).val + n - ta % n) % n)
        (by omega)
      rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod ta (n - (X.la j n).val) n _ hn,
        show (n - (X.la j n).val + n - ta % n) % n + (n - (n - (X.la j n).val + n - ta % n) % n)
          = n by omega, Nat.add_mod_right] at m1
      have m2 := memarc ta blk.length 0 hblk0
      rw [Nat.add_zero] at m2
      exact Finset.disjoint_left.1 (hd4 j) m1 m2
  have hdis : ∀ j j', j ≠ j' → ∀ y, (n - (X.la j n).val + n - ta % n) % n ≤ y →
      y < (n - (X.la j n).val + n - ta % n) % n + L →
      (n - (X.la j' n).val + n - ta % n) % n ≤ y →
      y < (n - (X.la j' n).val + n - ta % n) % n + L → False := by
    intro j j' hjj y h1 h2 h3 h4
    have m1 := memarc (n - (X.la j n).val) L (y - (n - (X.la j n).val + n - ta % n) % n)
      (by omega)
    rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod ta _ n _ hn, show (n - (X.la j n).val + n - ta % n) % n +
      (y - (n - (X.la j n).val + n - ta % n) % n) = y by omega] at m1
    have m2 := memarc (n - (X.la j' n).val) L (y - (n - (X.la j' n).val + n - ta % n) % n)
      (by omega)
    rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod ta _ n _ hn, show (n - (X.la j' n).val + n - ta % n) % n +
      (y - (n - (X.la j' n).val + n - ta % n) % n) = y by omega] at m2
    exact Finset.disjoint_left.1 (hd3 j j' hjj) m1 m2
  have hbgd : ∀ y, blk.length ≤ y → y < n →
      (∀ j, ¬ ((n - (X.la j n).val + n - ta % n) % n ≤ y ∧
        y < (n - (X.la j n).val + n - ta % n) % n + L)) →
      digitWordLetter X d hdq (ta + y) ∈ BackgroundLetterSet X := by
    intro y hb hy hnot
    have hin := hbg ((ta + y) % n) (Nat.mod_lt _ hn) (by
        intro j hm
        obtain ⟨x0, hx0, heq⟩ := Finset.mem_image.1 hm
        rw [Finset.mem_range] at hx0
        have hrn := (hrng (by omega) j).2
        have := CyclicArcPositions.eq_sub_mod_add_of_add_mod_eq ta y _ x0 n hn hy heq.symm (by omega)
        exact hnot j ⟨by omega, by omega⟩)
      (by
        intro hm
        obtain ⟨x1, hx1, heq⟩ := Finset.mem_image.1 hm
        rw [Finset.mem_range] at hx1
        have := CyclicArcPositions.eq_of_add_mod_eq_add_mod_of_lt ta x1 y n (by omega) hy heq
        omega)
    rw [hper] at hin
    exact hin.2

  have hsc : ∀ j, ∃ f' : List (SiV X), (∀ a ∈ f', a ∈ BackgroundLetterSet X) ∧ ∃ t : W0,
      ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
      ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) ((List.range L).map
        (fun x => digitWordLetter X d hdq (ta + ((n - (X.la j n).val + n - ta % n) % n + x)))) x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t : PowerQuotientRing W0 (p : W0) (k + 1)) •
          Mv.ModelWordOperator (k + 1) f' x := by
    intro j
    obtain ⟨f', hf'q, hTF', t', ht', htw'⟩ := hWep j
    have hrep' := WordFromDigits.rep_value_mkWord f' hf'q
    have hrs := WordFromDigits.repV_map_range_length
      (fun x => digitWordLetter X d hdq (ta + ((n - (X.la j n).val + n - ta % n) % n + x)))
      (wep.map (DigitBackgroundSet.prj j)) (by
        intro x hx
        have hx2 : x < wep.length := by simpa using hx
        funext w
        show d (ta + ((n - (X.la j n).val + n - ta % n) % n + x)) w = _
        rw [← hper, CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod ta _ n x hn, hpw j x hx2]
        simp [List.get_eq_getElem])
    rw [List.length_map] at hrs
    exact ⟨WordFromDigits.mkw f' hf'q, (hTF'.2 _ hrep').1, t', ht', htw' _ _ hrs hrep'⟩
  have hIF : ∀ j, ¬ ((n - (X.la j n).val + n - ta % n) % n < blk.length ∧
      blk.length < (n - (X.la j n).val + n - ta % n) % n + L) := by
    rintro j ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · omega
    · have := (hrng h0 j).1
      omega
  obtain ⟨x', hx'S, s, Js, -, hs, htx⟩ := WordDecomposition.dec Mv hT (k + 1)
    (fun y => digitWordLetter X d hdq (ta + y)) n blk.length L
    (fun j => (n - (X.la j n).val + n - ta % n) % n)
    (fun j => (List.range L).map
      (fun x => digitWordLetter X d hdq (ta + ((n - (X.la j n).val + n - ta % n) % n + x))))
    ‖(p : PadicAlgCl p) ^ c0‖ (norm_nonneg _) (fun j => rfl) hrng hdis hbgd hsc
    (n - blk.length) blk.length rfl le_rfl hblkn hIF
  have hrep1 := WordFromDigits.rep_value_mkWord f1 hf1
  have hf1S := (hF1.2 _ hrep1).1
  have hF1k := (hF1.2 _ hrep1).2
  have hwordNeNil := WordFromDigits.word_of_digit_vectors_ne_nil f1 hf1 hF1.1
  obtain ⟨lam, hlu, v, hv, φ, hφ, hFk, hlam⟩ :=
    LambdaUnit.lam_unit hW Mv hAx hTg k (WordFromDigits.mkw f1 hf1) hwordNeNil hf1S hF1k x' hx'S
  have hrepblk : HasTargetDigitLetters ((List.range blk.length).map (fun y => digitWordLetter X d hdq (ta + y))) blk := by
    apply WordFromDigits.repV_map_range_length
    intro y hy
    funext w
    show d (ta + y) w = _
    rw [← hper, hpb y hy]
  obtain ⟨t, ht, hbl⟩ := hBlk
  have hbl' := hbl N hN _ _ hrepblk hrep1
  have hsplit : (List.range n).map (fun y => digitWordLetter X d hdq (ta + y)) =
      (List.range blk.length).map (fun y => digitWordLetter X d hdq (ta + y)) ++
        (List.range (n - blk.length)).map (fun z => digitWordLetter X d hdq (ta + (blk.length + z))) := by
    have hr : List.range n = List.range blk.length ++
        (List.range (n - blk.length)).map (blk.length + ·) := by
      rw [← List.range_add]
      congr 1
      omega
    rw [hr, List.map_append, List.map_map]
    rfl
  have htr : ∀ m', 1 ≤ m' → LinearMap.trace _ _
      ((WordRotation.RestrictedWordOperator₂ Mv hT (k + 1) ((List.range n).map (digitWordLetter X d hdq))) ^ m') =
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) ((t * s * lam) ^ m') := by
    intro m' hm'
    rw [← WordRotation.rot Mv hT (k + 1) (digitWordLetter X d hdq) n hn hltn m' ta]
    rw [TracePowerCommute.trace_pow_of_rank_one _ (Ideal.Quotient.mk _ (t * s)) (φ ∘ₗ (Mv.L (k + 1)).subtype)
      ⟨Mv.ModelWordOperator (k + 1) x' v, TracePowerCommute.tw_L Mv hT _ x' v hv⟩ ?_ m' hm']
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [hlam, ← map_mul, ← map_pow]
    · intro y
      apply Subtype.ext
      rw [WordRotation.rw_apply, hsplit, TracePowerCommute.tw_append, Module.End.mul_apply, hbl' y y.2, map_smul,
        htx _ (TracePowerCommute.tw_L Mv hT _ _ y y.2), hFk y y.2, map_smul]
      simp [map_mul, mul_smul]
  set u0 := (List.range n).map (digitWordLetter X d hdq) with hu0
  have hlen : u0.length = n := by simp [hu0]
  have hget : ∀ (pos : ℕ) (h : pos < u0.length), u0[pos] = digitWordLetter X d hdq pos := by
    rw [hu0]
    intro pos h
    simp
  have hxv : xv X u0 = fun w => (DigitBackgroundSet.aOf X n d w).val := by
    funext w
    rw [haval w]
    unfold xv
    rw [Finset.sum_congr rfl (fun (pos : Fin u0.length) _ =>
        (show ((u0.get pos) w).val * qq X ^ (pos : ℕ) = (fun i => d i w * qq X ^ i) pos by
          rw [List.get_eq_getElem, hget]; rfl)),
      Fin.sum_univ_eq_sum_range (fun i => d i w * qq X ^ i) u0.length, hlen]
  have hpos : ∀ w, DigitBackgroundSet.aOf X n d w ≠ 0 → 0 < xv X u0 w := by
    intro w hw
    rw [hxv]
    exact Nat.pos_of_ne_zero (fun h => hw ((ZMod.val_eq_zero _).1 h))
  have hlam1 := PadicUnitBallNorm.unit_norm hW lam hlu
  have hs1 := PadicUnitBallNorm.w0_le hW s
  have hρ : ‖(p : PadicAlgCl p) ^ c0‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) PadicUnitBallNorm.norm_prime_padicAlgCl_lt_one₅.le
  have hsJ : ‖(p : PadicAlgCl p) ^ c0‖ ^ X.J ≤ ‖(s : PadicAlgCl p)‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) hρ
      ((Finset.card_le_univ Js).trans (by simp))).trans hs
  have hμ : ‖(t : PadicAlgCl p) * s * lam‖ = ‖(p : PadicAlgCl p) ^ m‖ * ‖(s : PadicAlgCl p)‖ := by
    rw [norm_mul, norm_mul, hlam1, ht, mul_one]
  have hlow : ‖(p : PadicAlgCl p) ^ (m + X.J * c0)‖ ≤ ‖(t : PadicAlgCl p) * s * lam‖ := by
    rw [hμ, pow_add, norm_mul, mul_comm X.J c0, pow_mul, norm_pow ((p : PadicAlgCl p) ^ c0)]
    exact mul_le_mul_of_nonneg_left hsJ (norm_nonneg _)
  refine ⟨(t : PadicAlgCl p) * s * lam, hlow, ?_, ?_, ?_⟩
  · rw [hμ]
    exact mul_le_of_le_one_right (norm_nonneg _) hs1
  · exact lt_of_lt_of_le (PadicUnitBallNorm.norm_base_pow_lt_norm_prime_pow hX n (m + X.J * c0) (by omega)) hlow
  · intro m' hm' _
    obtain ⟨tt, htt, hnt⟩ := hTr (k + 1) u0 (by rw [hlen]; omega) (hpos 1 ha1) (hpos 2 ha2) m' hm'
      (TracePowerCommute.tw_pow_L Mv hT (k + 1) u0 m')
    rw [TracePowerCommute.restrict_pow _ _ (TracePowerCommute.tw_L Mv hT (k + 1) u0)] at htt
    change LinearMap.trace _ _ ((WordRotation.RestrictedWordOperator₂ Mv hT (k + 1) u0) ^ m') = _ at htt
    rw [htr m' hm'] at htt
    have hn1 := PadicUnitBallNorm.mk_norm hW _ _ _ htt
    push_cast at hn1
    rw [hlen, hxv] at hnt
    calc _ = ‖((tt : PadicAlgCl p) - ((t : PadicAlgCl p) * s * lam) ^ m') -
          ((tt : PadicAlgCl p) + sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) m'
            (fz X.k X.c fun w => (DigitBackgroundSet.aOf X n d w).val))‖ := by congr 1; ring
      _ ≤ max ‖(tt : PadicAlgCl p) - ((t : PadicAlgCl p) * s * lam) ^ m'‖
          ‖(tt : PadicAlgCl p) + sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) m'
            (fz X.k X.c fun w => (DigitBackgroundSet.aOf X n d w).val)‖ := padicAlgCl_norm_sub_le_max₆ _ _
      _ ≤ _ := max_le (by rw [norm_sub_rev]; exact hn1) hnt

end WordOperatorStatements
end G
end PadicSections
