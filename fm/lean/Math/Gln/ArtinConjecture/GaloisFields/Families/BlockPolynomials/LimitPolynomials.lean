import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Coefficients
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Diamond
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} [CanP]

theorem norm_one_of {p : ℕ} [Fact p.Prime] {a : Ql p} {lo : Prop} [Decidable lo] (h : ‖a - (if lo then 1 else -1)‖ < 1) :
    ‖a‖ = 1 := by
  have h1 : ‖(if lo then (1 : Ql p) else -1)‖ = 1 := by split_ifs <;> simp
  rw [← sub_add_cancel a (if lo then (1 : Ql p) else -1), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h.ne),
    h1, max_eq_right h.le]

def blk (D : Datum B) (pl : Bool) : Finset (Fin D.N) :=
  if pl then Finset.univ.filter fun j => j.val < B.b + 1 else Finset.univ.filter fun j => B.b + 1 ≤ j.val
def sgn {R : Type} [CommRing R] (pl : Bool) : R := if pl then 1 else -1

theorem blockPolynomial_eq_prod {R : Type} [CommRing R] (pl : Bool) (a : Fin D.N → R) : PP B.b pl a = ∏ j ∈ blk D pl, (1 - C (a j) * X) := by
  cases pl <;> simp [PP, blk]

theorem card_blk (pl : Bool) : (blk D pl).card = top B.b pl := by
  cases pl
  · simpa [blk, top] using card_hi (D := D)
  · simpa [blk, top] using card_lo (D := D)

theorem sgn_eq {R : Type} [CommRing R] (pl : Bool) {j : Fin D.N} (hj : j ∈ blk D pl) :
    (if j.val < B.b + 1 then (1 : R) else -1) = sgn pl := by
  cases pl
  · simp [blk] at hj
    simp [sgn]; omega
  · simp [blk] at hj
    simp [sgn]; omega

theorem near_prod {p : ℕ} [Fact p.Prime] {ι : Type} (a : ι → Ql p) (e : Ql p) (he : ‖e‖ = 1) :
    ∀ s : Finset ι, (∀ k ∈ s, ‖a k - e‖ < 1) → ∀ j, ‖((1 - C e * X) ^ s.card).coeff j‖ ≤ 1 ∧
      ‖(∏ k ∈ s, (1 - C (a k) * X)).coeff j - ((1 - C e * X) ^ s.card).coeff j‖ < 1 := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ j
    simp [coeff_one]
    split_ifs <;> simp
  | insert k s hk ih =>
    intro hs j
    have hi := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have ha := hs k (Finset.mem_insert_self k s)
    have han : ‖a k‖ ≤ 1 := by
      rw [← sub_add_cancel (a k) e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.le he.le)
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, pow_succ', sub_mul, sub_mul, one_mul, one_mul]
    rcases j with _ | j
    · simpa [mul_assoc] using hi 0
    · simp only [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
      constructor
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans' (le_of_eq (congrArg _ (sub_eq_add_neg _ _))) |>.trans ?_
        rw [norm_neg, norm_mul, he, one_mul]
        exact max_le (hi (j + 1)).1 (hi j).1
      · set P := ∏ x ∈ s, (1 - C (a x) * X)
        set Q := (1 - C e * X) ^ s.card
        have e1 : P.coeff (j + 1) - a k * P.coeff j - (Q.coeff (j + 1) - e * Q.coeff j) =
            (P.coeff (j + 1) - Q.coeff (j + 1)) + (-(a k * (P.coeff j - Q.coeff j)) + -((a k - e) * Q.coeff j)) := by ring
        rw [e1]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hi (j + 1)).2 ?_)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_neg, norm_mul]
        · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) han) (hi j).2
        · exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hi j).1) ha

variable {c : Coef B} {H : Type} {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0)

structure Std : Prop where
  llc : LocalCorrespondence.LLC
  strongMultiplicityOneInput : StrongMultiplicityOneHypothesis
  loc : IsLocalRing 𝓕.TT
  dense : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0
  sm : ∀ χ x a, 𝓕.Cl χ x → ‖x a‖ ≤ 1 ∧ (𝓕.IsInMaximalIdeal a ↔ ‖x a‖ < 1)

variable {𝓕}

theorem Std.point (hs : Std 𝓕) : ∃ χ x Fs, 𝓕.Appr χ x Fs := by
  haveI := hs.loc
  obtain ⟨χ, x, Fs, h, -⟩ := hs.dense 1 one_ne_zero
  exact ⟨χ, x, Fs, h⟩

def Seq (ar : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
    (Φ : ∀ n, (LocalCorrespondence.lf (w n)).W) (U : ∀ n, Fin D.N → WD (LocalCorrespondence.lf (w n)) 1) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, IsPi ar i n (w n) (Φ n) ∧ Blocks r (Φ n) (Fs n) (U n)

theorem Std.seq (hs : Std 𝓕) {χ x Fs} (hx : 𝓕.Appr χ x Fs) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {i : Fin D.r} {w : ℕ → RamanujanSelberg.Pl D.K} (hw : OvR D i w) (Φ : ∀ n, (LocalCorrespondence.lf (w n)).W)
    (hΦ : ∀ᶠ n in NatHyperfilter₂, IsPi ar i n (w n) (Φ n)) : ∃ U, Seq ar r i w Fs Φ U := by
  have : ∀ n, ∃ U : Fin D.N → WD (LocalCorrespondence.lf (w n)) 1, At χ (Fs n) i n (w n) → IsPi ar i n (w n) (Φ n) → Blocks r (Φ n) (Fs n) U :=
    fun n => by
      by_cases h : At χ (Fs n) i n (w n) ∧ IsPi ar i n (w n) (Φ n)
      · obtain ⟨U, hU⟩ := blocks_ex hs.llc hs.strongMultiplicityOneInput hL h.1 (Φ n) h.2.1
        exact ⟨U, fun _ _ => hU⟩
      · exact ⟨fun _ => ⟨1, 0, by simp, IsNilpotent.zero, by simp, fun w => by simp⟩, fun a b => absurd ⟨a, b⟩ h⟩
  choose U hU using this
  refine ⟨U, ?_⟩
  filter_upwards [hΦ, at_ev 𝓕 hx hw] with n h1 h2
  exact ⟨h1, hU n h2 h1⟩

theorem Std.eventually_norm_alph_eq_one (hs : Std 𝓕) {χ x Fs} (hx : 𝓕.Appr χ x Fs) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {i : Fin D.r} {w : ℕ → RamanujanSelberg.Pl D.K} (hw : OvR D i w) {Φ U} (hU : Seq ar r i w Fs Φ U) :
    ∀ᶠ n in NatHyperfilter₂, ∀ j, ‖blockRoot i n (w n) (Φ n) (U n) j‖ = 1 := by
  filter_upwards [hU, at_ev 𝓕 hx hw] with n h1 h2 j
  exact norm_one_of (norm_blockRoot_sub_sign_lt_one hs.llc hs.strongMultiplicityOneInput hL h2 h1.1.1 h1.2 j)

def IsCoef (𝓕 : FamilyThroughAnchor C.loci φ0) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (pl : Bool) (j : ℕ) (g : 𝓕.TT) : Prop :=
  ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ Φ U, Seq ar r i w Fs Φ U →
    Tendsto (fun n => (PP B.b pl (blockRoot i n (w n) (Φ n) (U n))).coeff j) NatHyperfilter₂ (𝓝 (x g))

theorem Std.top_norm (hs : Std 𝓕) {i : Fin D.r} {w : ℕ → RamanujanSelberg.Pl D.K} (hw : OvR D i w) {pl : Bool} {g : 𝓕.TT}
    (hg : IsCoef 𝓕 i w pl (top B.b pl) g) :
    IsUnit g ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → ‖x g‖ = 1 := by
  obtain ⟨ar, ε, r, hL⟩ := hs.llc.2.2.1
  have hpi : ∀ n, ∃ Φ : (LocalCorrespondence.lf (w n)).W, PlaceLiesAbove (w n) (D.q i n) → IsPi ar i n (w n) Φ := fun n => by
    by_cases h : PlaceLiesAbove (w n) (D.q i n)
    · obtain ⟨Φ, hΦ⟩ := pi_ex hs.llc hL.1 h
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose Φ hΦ using hpi
  have key : ∀ χ x Fs, 𝓕.Appr χ x Fs → ‖x g‖ = 1 := fun χ x Fs hx => by
    obtain ⟨U, hU⟩ := hs.seq hx hL hw Φ (hw.mono hΦ)
    refine tendsto_nhds_unique ((hg χ x Fs hx ar ε r hL Φ U hU).norm) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs.eventually_norm_alph_eq_one hx hL hw hU] with n hn
    rw [blockPolynomial_eq_prod, ← card_blk (D := D) pl, prod_top, norm_prod]
    exact (Finset.prod_eq_one fun j _ => by rw [norm_neg, hn]).symm
  obtain ⟨χ, x, Fs, hx⟩ := hs.point
  exact ⟨by_contra fun h => ((hs.sm χ x g hx.1).2.1 h).ne (key χ x Fs hx), key⟩

theorem Std.coefs (hs : Std 𝓕) (hA : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) (h1 : ScalarOperatorValueTheorem) (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) :
    ∃ g : Bool → ℕ → 𝓕.TT, (∀ pl j, IsCoef 𝓕 i w pl j (g pl j)) ∧ (∀ pl j, top B.b pl < j → g pl j = 0) ∧
      ∀ pl, IsUnit (g pl (top B.b pl)) := by
  obtain ⟨h, hh⟩ := vals 𝓕 hs.llc hs.strongMultiplicityOneInput hA h0 h1 h9 hm i w hw
  let gt : ℕ → 𝓕.TT := fun j => if j ≤ B.b + 1 then (-1) ^ j * h true j else 0
  let gf : ℕ → 𝓕.TT := fun j => if j ≤ B.b then (-1) ^ j * h false j * Ring.inverse (h true (B.b + 1)) else 0
  have hi : ∀ pl j, top B.b pl < j → ∀ a : Fin D.N → Ql B.p, (PP B.b pl a).coeff j = 0 := fun pl j hj a => by
    rw [blockPolynomial_eq_prod]; exact coeff_hi a _ j (by rwa [card_blk])
  have h_t : ∀ j, IsCoef 𝓕 i w true j (gt j) := fun j χ x Fs hx ar ε r hL Φ U hU => by
    by_cases hj : j ≤ B.b + 1
    · simp only [gt, if_pos hj, map_mul, map_pow, map_neg, map_one]
      refine Tendsto.congr (fun n => ?_) ((tendsto_blockNormalizingCoeff i w hw true j).mul (hh true j hj χ x Fs hx ar ε r hL Φ U hU))
      simp only [zv, if_true]
      rw [mul_div_cancel₀ _ (blockNormalizingCoeff_ne_zero _ _ _)]
    · simp only [gt, if_neg hj, map_zero]
      exact tendsto_const_nhds.congr fun n => (hi true j (by simp [top]; omega) _).symm
  obtain ⟨hu, hn⟩ := hs.top_norm hw (h_t (top B.b true))
  have hu' : IsUnit (h true (B.b + 1)) := by
    simp only [top, gt, if_true, le_refl] at hu
    exact isUnit_of_mul_isUnit_right hu
  have h_f : ∀ j, IsCoef 𝓕 i w false j (gf j) := fun j χ x Fs hx ar ε r hL Φ U hU => by
    by_cases hj : j ≤ B.b
    · have ht0 : x (h true (B.b + 1)) ≠ 0 := (hu'.map x).ne_zero
      have hinv : x (Ring.inverse (h true (B.b + 1))) = (x (h true (B.b + 1)))⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Ring.inverse_mul_cancel _ hu', map_one]
      simp only [gf, if_pos hj, map_mul, map_pow, map_neg, map_one, hinv]
      have t1 := hh false j (by simpa [top] using hj) χ x Fs hx ar ε r hL Φ U hU
      have t2 := hh true (B.b + 1) (by simp [top]) χ x Fs hx ar ε r hL Φ U hU
      refine Tendsto.congr' ?_ (((tendsto_blockNormalizingCoeff i w hw false j).mul t1).mul (t2.inv₀ ht0))
      filter_upwards [t2.eventually_ne ht0] with n hn
      simp only [zv, if_true] at hn ⊢
      simp only [Bool.false_eq_true, if_false]
      rw [← mul_assoc, mul_div_cancel₀ _ (blockNormalizingCoeff_ne_zero _ _ _), mul_assoc, mul_inv_cancel₀ hn, mul_one]
    · simp only [gf, if_neg hj, map_zero]
      exact tendsto_const_nhds.congr fun n => (hi false j (by simp [top]; omega) _).symm
  refine ⟨fun pl => if pl then gt else gf, fun pl j => ?_, fun pl j hj => ?_, fun pl => ?_⟩
  · cases pl
    · exact h_f j
    · exact h_t j
  · cases pl <;> simp [top] at hj <;> simp [gt, gf] <;> intro h <;> omega
  · cases pl
    · exact (hs.top_norm hw (h_f (top B.b false))).1
    · exact hu

end ArtinGaloisProofs.F8_blocks
