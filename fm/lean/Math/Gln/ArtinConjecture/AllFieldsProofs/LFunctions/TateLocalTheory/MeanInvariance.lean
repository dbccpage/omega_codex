import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.SchwartzFunctions
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.SchwartzMean
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.MeanNormalisation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
open ArtinAllFieldsProofs.Z (mean nrm)
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}


def idx (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (n : ℤ) : ℂ := ((B w n).relIndex (B w 0) : ℂ)

theorem idx_ne (n : ℤ) : idx w n ≠ 0 := by
  rw [idx, B_zero]
  exact Nat.cast_ne_zero.2 (ArtinAllFieldsLemmas.SchwartzMeanExistence.index_ne_zero (isOpen_B n))

theorem mean_sum {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) {n : ℤ} (n0 : 0 ≤ n) (hn : Inv n h) :
    idx w n * mean w h = ∑ᶠ q : (w.adicCompletion K) ⧸ B w n, h q.out := by
  rw [idx, B_zero]
  refine ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headMeanExists_holds K w h hs.isSchwartz_of_isSchwartzWithLevels (B w n) (isOpen_B n) ?_ hn
  rw [← B_zero]; exact B_mono n0

theorem finite_sum {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) {n : ℤ} (hn : Inv n h) : {q : (w.adicCompletion K) ⧸ B w n | h q.out ≠ 0}.Finite :=
  ArtinAllFieldsLemmas.SchwartzMeanExistence.finite_support hs.isSchwartz_of_isSchwartzWithLevels (isOpen_B n) hn

theorem level {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) : ∃ n : ℤ, 0 ≤ n ∧ Inv n h := by
  obtain ⟨⟨n, hn⟩, -⟩ := hs
  exact ⟨max n 0, le_max_right _ _, hn.mono (le_max_left _ _)⟩

theorem mean_add {f g : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (hg : IsSchwartzWithLevels g) : mean w (f + g) = mean w f + mean w g := by
  obtain ⟨n, n0, hn⟩ := level hf
  obtain ⟨m, -, hm⟩ := level hg
  have a := hn.mono (le_max_left n m)
  have b := hm.mono (le_max_right n m)
  have c : Inv (max n m) (f + g) := fun x y hy => by simp [a x y hy, b x y hy]
  have l : (0 : ℤ) ≤ max n m := n0.trans (le_max_left _ _)
  refine mul_left_cancel₀ (idx_ne (w := w) (max n m)) ?_
  rw [mul_add, mean_sum (hf.add hg) l c, mean_sum hf l a, mean_sum hg l b]
  exact finsum_add_distrib (finite_sum hf a) (finite_sum hg b)

theorem mean_smul {f : (w.adicCompletion K) → ℂ} (a : ℂ) (hf : IsSchwartzWithLevels f) : mean w (a • f) = a * mean w f := by
  obtain ⟨n, n0, hn⟩ := level hf
  have c : Inv n (a • f) := fun x y hy => by simp [hn x y hy]
  refine mul_left_cancel₀ (idx_ne (w := w) n) ?_
  rw [mul_left_comm, mean_sum (hf.smul a) n0 c, mean_sum hf n0 hn, mul_finsum]
  rfl

theorem IsSchwartzWithLevels.comp_add {f : (w.adicCompletion K) → ℂ} (a : (w.adicCompletion K)) (hf : IsSchwartzWithLevels f) : IsSchwartzWithLevels (fun x => f (x + a)) := by
  obtain ⟨⟨n, hn⟩, L, hL⟩ := hf
  obtain ⟨M, hM⟩ := exists_mem_B a
  refine ⟨⟨n, fun x y hy => by simpa [add_right_comm] using hn (x + a) y hy⟩, min L M, fun x hx => ?_⟩
  simpa using sub_mem (B_mono (min_le_left L M) (hL _ hx)) (B_mono (min_le_right L M) hM)

theorem mean_shift {f : (w.adicCompletion K) → ℂ} (a : (w.adicCompletion K)) (hf : IsSchwartzWithLevels f) : mean w (fun x => f (x + a)) = mean w f := by
  obtain ⟨n, n0, hn⟩ := level hf
  have c : Inv n (fun x => f (x + a)) := fun x y hy => by simpa [add_right_comm] using hn (x + a) y hy
  refine mul_left_cancel₀ (idx_ne (w := w) n) ?_
  rw [mean_sum (hf.comp_add a) n0 c, mean_sum hf n0 hn,
    ← finsum_comp_equiv (Equiv.addRight (a : (w.adicCompletion K) ⧸ B w n)) (f := fun q => f q.out)]
  refine finsum_congr fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp only [Equiv.coe_addRight, ← QuotientAddGroup.mk_add]
  rw [ArtinAllFieldsLemmas.SchwartzMeanExistence.out_eq hn]
  exact ArtinAllFieldsLemmas.SchwartzMeanExistence.out_eq (h := fun x => f (x + a)) c g

theorem IsSchwartzWithLevels.zero : IsSchwartzWithLevels (0 : (w.adicCompletion K) → ℂ) := ⟨⟨0, fun _ _ _ => rfl⟩, 0, fun _ hx => absurd rfl hx⟩

theorem mean_zero : mean w (0 : (w.adicCompletion K) → ℂ) = 0 := by simpa using mean_smul (w := w) 0 IsSchwartzWithLevels.zero

theorem decompose {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) {n : ℤ} (hn : Inv n h) :
    h = ∑ q ∈ (finite_sum hs hn).toFinset, h q.out • e w q.out n := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (x : (w.adicCompletion K) ⧸ B w n)]
  · have : x - (x : (w.adicCompletion K) ⧸ B w n).out ∈ B w n := by
      rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
    simp [e, this, ArtinAllFieldsLemmas.SchwartzMeanExistence.out_eq hn]
  · intro q _ hq
    have : x - q.out ∉ B w n := fun hm => hq (by
      rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq'] at hm
      exact hm.symm)
    simp [e, this]
  · intro hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hq
    simp [hq]

theorem induct {P : ((w.adicCompletion K) → ℂ) → Prop} {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) {n : ℤ} (hn : Inv n h) (z : P 0)
    (add : ∀ f g, P f → P g → P (f + g)) (step : ∀ a, h a ≠ 0 → P (h a • e w a n)) : P h := by
  rw [decompose hs hn]
  exact Finset.sum_induction _ P add z fun q hq => step q.out ((finite_sum hs hn).mem_toFinset.1 hq)

theorem mean_e_shift (a : (w.adicCompletion K)) (n : ℤ) : mean w (e w a n) = mean w (e w 0 n) := by
  rw [← mean_shift a (sc_e a n)]
  congr 1; funext x; simp [e]

theorem functional_eq (I : ((w.adicCompletion K) → ℂ) → ℂ) (hadd : ∀ f g, IsSchwartzWithLevels f → IsSchwartzWithLevels g → I (f + g) = I f + I g)
    (hsmul : ∀ (a : ℂ) f, IsSchwartzWithLevels f → I (a • f) = a * I f) (htr : ∀ a n, I (e w a n) = I (e w 0 n))
    {h : (w.adicCompletion K) → ℂ} (hs : IsSchwartzWithLevels h) : I h = I (e w 0 0) * mean w h := by
  have key : ∀ (f : (w.adicCompletion K) → ℂ) (n : ℤ), IsSchwartzWithLevels f → Inv n f → I f * mean w (e w 0 n) = I (e w 0 n) * mean w f := by
    intro f n hf hn
    refine (induct (P := fun g => IsSchwartzWithLevels g ∧ I g * mean w (e w 0 n) = I (e w 0 n) * mean w g) hf hn ⟨IsSchwartzWithLevels.zero, ?_⟩ ?_ ?_).2
    · have := hsmul 0 0 IsSchwartzWithLevels.zero
      simp only [zero_smul, zero_mul] at this
      simp [this, mean_zero]
    · rintro a b ⟨sa, ea⟩ ⟨sb, eb⟩
      exact ⟨sa.add sb, by rw [hadd a b sa sb, mean_add sa sb, add_mul, mul_add, ea, eb]⟩
    · intro a _
      refine ⟨(sc_e a n).smul _, ?_⟩
      rw [hsmul _ _ (sc_e a n), mean_smul _ (sc_e a n), htr, mean_e_shift a n]; ring
  have one : mean w (e w 0 0) = 1 := by
    rw [← ArtinAllFieldsProofs.Z.X.headMeanCheck_holds K w]
    congr 1; funext x
    simp [e, Set.indicator_apply, B_zero]
  obtain ⟨n, n0, hn⟩ := level hs
  have h1 := key _ n (sc_e 0 0) ((inv_e 0 0).mono n0)
  have h2 := key h n hs hn
  have h3 : mean w (e w 0 n) ≠ 0 := fun z => by
    have hsum := mean_sum (sc_e (w := w) 0 n) n0 (inv_e 0 n)
    rw [z, mul_zero, finsum_eq_single _ (0 : (w.adicCompletion K) ⧸ B w n)] at hsum
    · have h0 := ArtinAllFieldsLemmas.SchwartzMeanExistence.out_eq (inv_e (w := w) 0 n) 0
      rw [QuotientAddGroup.mk_zero] at h0
      rw [h0] at hsum
      simp [e] at hsum
    · intro q hq
      refine if_neg fun hm => hq ?_
      rw [sub_zero, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq'] at hm
      exact hm
  rw [one, mul_one] at h1
  refine mul_right_cancel₀ h3 ?_
  rw [h2, ← h1]; ring

def vol (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (n : ℤ) : ℂ := mean w (e w 0 n)

theorem vol_zero : vol w 0 = 1 := by
  rw [vol, ← ArtinAllFieldsProofs.Z.X.headMeanCheck_holds K w]
  congr 1; funext x
  simp [e, Set.indicator_apply, B_zero]

theorem IsSchwartzWithLevels.comp_mul {f : (w.adicCompletion K) → ℂ} {a : (w.adicCompletion K)} (ha : a ≠ 0) (hf : IsSchwartzWithLevels f) : IsSchwartzWithLevels (fun x => f (a * x)) := by
  obtain ⟨⟨n, hn⟩, L, hL⟩ := hf
  obtain ⟨v, hv⟩ := exists_v ha
  exact ⟨⟨n - v, fun x y hy => by simp only [mul_add]; exact hn _ _ ((mem_B_iff_mul hv).2 hy)⟩,
    L - v, fun x hx => (mem_B_iff_mul hv).1 (hL _ hx)⟩

theorem e_mul {a : (w.adicCompletion K)} {v : ℤ} (hv : Valued.v a = exp (-v)) (b : (w.adicCompletion K)) (n : ℤ) :
    (fun x => e w b n (a * x)) = e w (a⁻¹ * b) (n - v) := by
  have ha : a ≠ 0 := fun h => exp_ne_zero ((hv.symm.trans (by rw [h, map_zero])) : exp (-v) = 0)
  funext x
  simp only [e]
  rw [← mem_B_iff_mul hv, mul_sub, mul_inv_cancel_left₀ ha]

theorem mean_mul {f : (w.adicCompletion K) → ℂ} {a : (w.adicCompletion K)} {v : ℤ} (hv : Valued.v a = exp (-v)) (hf : IsSchwartzWithLevels f) :
    mean w (fun x => f (a * x)) = vol w (-v) * mean w f := by
  have ha : a ≠ 0 := fun h => exp_ne_zero ((hv.symm.trans (by rw [h, map_zero])) : exp (-v) = 0)
  have := functional_eq (w := w) (fun g => mean w fun x => g (a * x))
    (fun g k hg hk => mean_add (hg.comp_mul ha) (hk.comp_mul ha))
    (fun c g hg => mean_smul c (hg.comp_mul ha))
    (fun b n => by simp only [e_mul hv]; rw [mean_e_shift, mean_e_shift (a⁻¹ * 0)]) hf
  simp only [e_mul hv, mul_zero, zero_sub] at this
  exact this

theorem vol_sub (n m : ℤ) : vol w (n - m) = vol w (-m) * vol w n := by
  have h := mean_mul (valued_uniformiser_zpow (w := w) m) (sc_e 0 n)
  rw [e_mul (valued_uniformiser_zpow m), mul_zero] at h
  exact h

theorem vol_one_mul : (nrm K w : ℂ) * vol w 1 = 1 := by
  have h := mean_sum (sc_e (w := w) 0 1) zero_le_one (inv_e 0 1)
  rw [finsum_eq_single (fun q : (w.adicCompletion K) ⧸ B w 1 => e w 0 1 q.out) 0 fun q hq => if_neg fun hm => hq (by
    rw [sub_zero, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq'] at hm
    exact hm)] at h
  have h0 := ArtinAllFieldsLemmas.SchwartzMeanExistence.out_eq (inv_e (w := w) 0 1) 0
  rw [QuotientAddGroup.mk_zero] at h0
  rw [h0] at h
  have hi : (B w 1).relIndex (B w 0) = nrm K w := by
    let g : 𝓞 K →+ B w 0 := AddMonoidHom.codRestrict ((algebraMap K (w.adicCompletion K)).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom)
      (B w 0) fun b => mem_B.2 (by rw [neg_zero, exp_zero]; exact (ArtinSoluble.Z.K.Ad.v_alg _).trans_le (w.valuation_le_one b))
    let φ : 𝓞 K →+ B w 0 ⧸ (B w 1).addSubgroupOf (B w 0) := (QuotientAddGroup.mk' _).comp g
    have hsurj : Function.Surjective φ := fun q => by
      obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      let π := (w.valuation_exists_uniformizer K).choose
      have hπ : w.valuation K π = exp (-1 : ℤ) := (w.valuation_exists_uniformizer K).choose_spec
      have π0 : π ≠ 0 := fun h => exp_ne_zero ((hπ.symm.trans (by rw [h, map_zero])) : exp (-1 : ℤ) = 0)
      have hz' : Valued.v z ≤ 1 := by simpa using mem_B.1 hz
      have lt1 : exp (-1 : ℤ) ≤ (1 : WithZero (Multiplicative ℤ)) := by rw [← exp_zero, exp_le_exp]; norm_num
      obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx_loc z π0
      rw [hπ] at ha
      obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer (x := a)
        (by simpa only [sub_sub_cancel, ArtinSoluble.Z.K.Ad.v_alg] using Valuation.map_sub_le Valued.v hz' (ha.trans lt1))
        (.mk0 (exp (-1 : ℤ)) exp_ne_zero)
      refine ⟨b, QuotientAddGroup.eq_iff_sub_mem.2 (mem_B.2 ?_)⟩
      change Valued.v (algebraMap K (w.adicCompletion K) (b : K) - z) ≤ _
      rw [show algebraMap K (w.adicCompletion K) (b : K) - z = algebraMap K (w.adicCompletion K) ((b : K) - a) - (z - algebraMap K (w.adicCompletion K) a) by rw [map_sub]; ring]
      exact Valuation.map_sub_le _ ((ArtinSoluble.Z.K.Ad.v_alg _).trans_le hb.le) ha
    have hker : φ.ker = w.asIdeal.toAddSubgroup := by
      ext b
      refine (QuotientAddGroup.eq_zero_iff _).trans ?_
      change algebraMap K (w.adicCompletion K) (b : K) ∈ B w 1 ↔ b ∈ w.asIdeal
      rw [mem_B, ArtinSoluble.Z.K.Ad.v_alg, w.valuation_of_algebraMap]
      simpa using w.intValuation_le_pow_iff_mem b 1
    rw [nrm, Ideal.absNorm_apply, Submodule.cardQuot_apply, AddSubgroup.relIndex, AddSubgroup.index,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv]
    exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv
  rw [idx, hi] at h
  simpa [e, vol] using h

theorem vol_eq (n : ℤ) : vol w n = (nrm K w : ℂ) ^ (-n) := by
  have q0 : (nrm K w : ℂ) ≠ 0 := left_ne_zero_of_mul (vol_one_mul (w := w) ▸ one_ne_zero)
  have h1 : vol w 1 = (nrm K w : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right vol_one_mul
  induction n using Int.induction_on with
  | zero => simp [vol_zero]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = 1 - (-(k : ℤ)) by ring, vol_sub, neg_neg, ih, h1,
      show -(1 - -(k : ℤ)) = -(k : ℤ) + (-1) by ring, zpow_add₀ q0, zpow_neg_one]
  | pred k ih =>
    have h2 : vol w (-1) = (nrm K w : ℂ) := by
      have := vol_sub (w := w) 1 1
      rw [sub_self, vol_zero, h1] at this
      field_simp at this
      exact this.symm
    rw [vol_sub, h2, ih, show -(-(k : ℤ) - 1) = 1 + -(-(k : ℤ)) by ring, zpow_add₀ q0, zpow_one]

theorem nrm_one_lt : 1 < nrm K w := by
  have h0 : nrm K w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : nrm K w ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem q_ne : (nrm K w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans nrm_one_lt).ne'

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation
