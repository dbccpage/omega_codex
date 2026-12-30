import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (W : ValuationSubring T.KK) (s y : T.KK) (I : Subgroup Y.Q) (R : Subring T.KK)
structure c3S : Prop where
  vi : ∀ d a, v (T.af d a) = v a
  hI : ∀ {d}, d ∈ I ↔ d ∈ AuxiliaryGroupSubset T v
  sep : ∀ d, (∀ O : OpenSubgroup Y.Q, I ≤ O → d ∈ O) → d ∈ I
  co : O.DiscAuxiliaryCondition T v x W s
  ds : v (D s) = 1
  hR : ∀ {a}, a ∈ R ↔ a ∈ DiscRegularFunctions₂ T x W
  x0 : x ≠ 0
  xL : x ∈ fx (Qb p) T.af ⊤
  ey : y = x ∨ y = x⁻¹
  lv : ∀ O : OpenSubgroup Y.Q, I ≤ O → dsW v D (fx _ T.af O) y W ∧ ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ v a
  derivationQuotientMem : ∀ a ∈ R, D a / D s ∈ R
  ex : ∀ S, O.DiscAuxiliaryCondition T v x W S → ∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsDiscPoint₂ T x W z ∧ z S = c
  le : ∀ z, IsDiscPoint₂ T x W z → ∀ a ∈ R, ‖z a‖ ≤ v a
  fr : ∀ (O : OpenSubgroup Y.Q) z, IsDiscPoint₂ T x W z → ∀ d, (∀ a ∈ R, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O
def c3U (S : T.KK) : Prop := S ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W ∧ W.valuation S < 1 ∧ W.valuation (D S / D s) = 1
variable {T v D x W s y I R} {a S : T.KK} {z z' : T.KK → ℂ_[p]} {O : OpenSubgroup Y.Q}
theorem c3_st (h : ∀ d ∈ I, T.af d a = a) : ∃ O : OpenSubgroup Y.Q, I ≤ O ∧ a ∈ fx (Qb p) T.af O :=
  ⟨⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩, h, (tower_mem_fixedField_iff T _ _).2 fun _ o => o⟩
namespace c3S
variable (H : c3S T v D x W s y I R)
include H
theorem H0 : dsW v D (fx (Qb p) T.af ⊤) y W := (H.lv ⊤ le_top).1
theorem lr : a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W ↔ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W := Set.ext_iff.1 (chartLocalRing_eq_Lr H.x0 H.xL H.H0.hy H.ey) a
theorem iR (h : IsIntegral (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) a) : a ∈ R := H.hR.2 ⟨1, one_ne_zero, by rwa [one_smul]⟩
theorem pR {n : ℕ} (n0 : 0 < n) (h : a ^ n ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W) : a ∈ R := H.iR (.of_pow n0 (isIntegral_algebraMap (A := T.KK) (x := (⟨_, Subring.subset_closure (H.lr.1 h)⟩ : Subring.closure _))))
theorem LR (h : a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W) : a ∈ R := H.pR one_pos (by rwa [pow_one])
theorem cR (c : Qb p) : algebraMap _ _ c ∈ R := by
  obtain rfl | o := eq_or_ne c 0
  · simp
  exact H.hR.2 ⟨c⁻¹, inv_ne_zero o, by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ o, map_one]; exact isIntegral_one⟩
theorem st (d : Y.Q) (h : a ∈ R) : T.af d a ∈ R := by
  obtain ⟨c, c0, i⟩ := H.hR.1 h
  refine H.hR.2 ⟨c, c0, fieldAction_smul T d c a ▸ i.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun r => ((tower_mem_fixedField_top_iff T _).1 ?_ d).symm)⟩
  exact (Subring.closure_le (t := (fx (Qb p) T.af ⊤).toSubring)).2 (fun _ m => mem_field_of_mem_chartLocalRing (H.lr.2 m)) r.2
theorem mem_fractions_of_mem_chartLocalRing (h : a ∈ chartLocalRing (fx (Qb p) T.af O) y W) : a ∈ fractionsUnitDenominatorAt W R :=
  have k : ∀ b ∈ dsB (fx (Qb p) T.af O) y, b ∈ R := fun _ m => H.iR (isIntegral_of_subring_le (fun _ o => Subring.subset_closure (H.lr.1 (H.H0.mem_chartLocalRing_of_mem_polynomialRing o))) m.2)
  let ⟨b, h1, h2, h3⟩ := h; ⟨b, k b h1, h2, k _ h3⟩
theorem up (h : a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W) : a ∈ chartLocalRing (fx (Qb p) T.af O) y W := a4_lr (tower_fixedField_top_le T _) H.xL H.H0.hy H.ey (H.lr.1 h)
theorem exists_smul_mem_chartLocalRing (h : a ∈ R) (m : a ∈ fx (Qb p) T.af O) : ∃ e : Qb p, e ≠ 0 ∧ e • a ∈ chartLocalRing (fx (Qb p) T.af O) y W := by
  obtain ⟨c, c0, i⟩ := H.hR.1 h
  exact ⟨c, c0, a4_int (IntermediateField.smul_mem _ m) (isIntegral_of_subring_le (Subring.closure_le.2 fun _ o => H.up (H.lr.2 o)) i)⟩
theorem RA' (o : I ≤ O) (h : a ∈ R) (m : a ∈ fx (Qb p) T.af O) (a1 : v a ≤ 1) : a ∈ chartLocalRing (fx (Qb p) T.af O) y W := by
  obtain ⟨e, e0, k⟩ := H.exists_smul_mem_chartLocalRing h m
  have := (H.lv O o).1.sa k e⁻¹
  rw [inv_smul_smul₀ e0] at this
  exact this a1
theorem nrm (h : a ∈ R) : ∃ n ≠ 0, ∃ N ∈ R, (∀ d ∈ I, T.af d N = N) ∧ v N = v a ^ n ∧ (v a ≤ 1 → v (N - a ^ n) < 1) := by
  classical
  have f : ((T.af · a) '' I).Finite := (isLocallyConstant_orbit_map₂ T.lin.2 a).range_finite.subset (Set.image_subset_range _ _)
  have mf : ∀ b, b ∈ f.toFinset ↔ ∃ d ∈ I, T.af d a = b := fun b => f.mem_toFinset
  have mv : ∀ d ∈ I, ∀ b ∈ f.toFinset, T.af d b ∈ f.toFinset := fun d o b m => by
    obtain ⟨e, q, rfl⟩ := (mf b).1 m
    exact (mf _).2 ⟨_, mul_mem o q, by rw [map_mul]; rfl⟩
  refine ⟨f.toFinset.card, Finset.card_ne_zero.2 ⟨_, (mf _).2 ⟨1, one_mem _, rfl⟩⟩, ∏ b ∈ f.toFinset, b, prod_mem fun b m => ?_, fun d o => ?_, ?_, fun a1 => ?_⟩
  · obtain ⟨e, -, rfl⟩ := (mf b).1 m
    exact H.st e h
  · rw [map_prod]
    exact Finset.prod_nbij' (T.af d) (T.af d⁻¹) (mv d o) (mv _ (inv_mem o)) (fun b _ => by rw [map_inv]; exact (T.af d).symm_apply_apply b) (fun b _ => by rw [map_inv]; exact (T.af d).apply_symm_apply b) fun _ _ => rfl
  · rw [map_prod]
    refine Finset.prod_eq_pow_card fun b m => ?_
    obtain ⟨e, -, rfl⟩ := (mf b).1 m
    exact H.vi e a
  have k : ∀ b ∈ f.toFinset, v (b - a) < 1 ∧ v b ≤ 1 := fun b m => by
    obtain ⟨e, q, rfl⟩ := (mf b).1 m
    exact ⟨H.hI.1 q a a1, H.vi e a ▸ a1⟩
  generalize f.toFinset = E at k
  induction E using Finset.induction_on with
  | empty => simp
  | insert b E o ih =>
    rw [Finset.prod_insert o, Finset.card_insert_of_notMem o, show ∀ P, b * P - a ^ (E.card + 1) = (P - a ^ E.card) * b + (b - a) * a ^ E.card from fun _ => by ring]
    refine abv_add_lt_of_lt_of_lt H.H0.hv ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (ih fun c m => k c (Finset.mem_insert_of_mem m)) (k b (Finset.mem_insert_self _ _)).2
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (k b (Finset.mem_insert_self _ _)).1 ((integralElementsSubring₂ H.H0.hv).pow_mem a1 _)
theorem nrm' (h : a ∈ R) (a1 : v a ≤ 1) : ∃ n ≠ 0, ∃ N ∈ R, ∃ O : OpenSubgroup Y.Q, I ≤ O ∧ N ∈ chartLocalRing (fx (Qb p) T.af O) y W ∧ v (N - a ^ n) < 1 := by
  obtain ⟨n, n0, N, m, f, e, k⟩ := H.nrm h
  obtain ⟨O, o, q⟩ := c3_st f
  exact ⟨n, n0, N, m, O, o, H.RA' o m q (e ▸ pow_le_one₀ (v.nonneg _) a1), k a1⟩
theorem mem_valuationSubring_of_val_le_one (a) (h : a ∈ R) (a1 : v a ≤ 1) : a ∈ W := by
  obtain ⟨n, n0, N, -, O, o, m, k⟩ := H.nrm' h a1
  have := sub_mem ((H.lv O o).1.mem_valuationSubring_of_mem_localRing m) (H.co.1.2.1 _ k)
  rwa [sub_sub_cancel, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff n0, W.valuation_le_one_iff] at this
theorem hom (h : IsDiscPoint₂ T x W z) : c3H v R z := ⟨H.cR, h.1, fun m m' => (h.2.1 _ (H.hR.1 m) _ (H.hR.1 m')).1, fun m m' => (h.2.1 _ (H.hR.1 m) _ (H.hR.1 m')).2, H.le z h _⟩
theorem lt (h : IsPointOverUnramifiedPoint T v x W z) (m : a ∈ R) (o : W.valuation a < 1) : ‖z a‖ < 1 := by
  obtain ⟨n, n0, N, mN, f, -, k⟩ := H.nrm m
  replace k := k (H.co.1.1 _ ((W.valuation_le_one_iff _).1 o.le))
  have u := h.2 N (H.hR.1 mN) (fun d q => f d (H.hI.2 q)) (by simpa using W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one H.co.1 k) (y := a ^ n) (by rw [map_pow]; exact pow_lt_one₀ zero_le o n0))
  have := (padicComplex_norm_sub_le_max₄ _ _).trans_lt (max_lt u ((H.le z h.1 _ (sub_mem mN (pow_mem m n))).trans_lt k))
  rwa [(H.hom h.1).sub mN (pow_mem m n), sub_sub_cancel, (H.hom h.1).pow m, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) n0] at this
theorem ext (h : IsPointOverUnramifiedPoint T v x W z) : ∃ y, c3H v (fractionsUnitDenominatorAt W R) y ∧ ∀ a ∈ R, y a = z a := (H.hom h.1).ext H.co.1 fun b m o => by
  obtain ⟨n, n0, N, -, O, q, mN, k⟩ := H.nrm' m (abv_eq_one_of_valuation_eq_one H.co.1 o).le
  obtain ⟨c, e⟩ := (H.lv O q).1.val mN
  have u : W.valuation (b ^ n - algebraMap _ _ c.1) < 1 := (congrArg _ (sub_sub_sub_cancel_left _ _ _).symm).trans_lt (W.valuation.map_sub_lt e (valuation_lt_one_of_abv_lt_one H.co.1 k))
  have c1 : ‖c.1‖ = 1 := by
    rw [← H.H0.hc]
    refine abv_eq_one_of_valuation_eq_one H.co.1 ((W.valuation.map_eq_of_sub_lt (x := b ^ n) ?_).trans (by simp [o]))
    rwa [Valuation.map_sub_swap, map_pow, o, one_pow]
  have := H.lt h (sub_mem (pow_mem m n) (H.cR _)) u
  rw [(H.hom h.1).sub (pow_mem m n) (H.cR _), h.1.1, (H.hom h.1).pow m, ← c1, ← PadicComplex.norm_extends] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, norm_eq_of_norm_sub_lt_norm₂ this, PadicComplex.norm_extends, c1])
theorem pn (h : IsDiscPoint₂ T x W z) (d : Y.Q) : IsDiscPoint₂ T x W (z ∘ T.af d) := ⟨fun c => by rw [Function.comp, T.lin.1, h.1], fun a m b m' => by
  simpa only [Function.comp, map_add, map_mul] using h.2.1 _ (H.hR.1 (H.st d (H.hR.2 m))) _ (H.hR.1 (H.st d (H.hR.2 m'))), fun a m o => by
  rw [Function.comp, (tower_mem_fixedField_top_iff T _).1 (mem_field_of_mem_chartLocalRing (H.lr.2 m))]; exact h.2.2 a m o⟩
theorem pi (h : IsPointOverUnramifiedPoint T v x W z) {d : Y.Q} (o : d ∈ I) : IsPointOverUnramifiedPoint T v x W (z ∘ T.af d) := ⟨H.pn h.1 d, fun a m f l => by rw [Function.comp, f d (H.hI.1 o)]; exact h.2 a m f l⟩
theorem pc (h : IsDiscPoint₂ T x W z) : ∃ d, IsPointOverUnramifiedPoint T v x W (z ∘ T.af d) := by
  have Z := H.hom h
  let B := R ⊓ integralElementsSubring₂ H.H0.hv
  let f : B →+* W := B.subtype.codRestrict _ fun b => H.mem_valuationSubring_of_val_le_one _ b.2.1 b.2.2
  let V := abvValuationSubring (NormedField.toAbsoluteValue ℂ_[p]) (PadicComplex.isNonarchimedean p)
  let g : B →+* V := RingHom.codRestrict (R := B) ⟨⟨⟨fun b => z b, Z.one⟩, fun a b => Z.mu a.2.1 b.2.1⟩, by simpa using Z.nat 0, fun a b => Z.ad a.2.1 b.2.1⟩ V fun b => (Z.le b.2.1).trans b.2.2
  have mf : ∀ b, b ∈ (IsLocalRing.maximalIdeal W).comap f ↔ W.valuation b < 1 := fun b => W.valuation_lt_one_iff _
  have mg : ∀ b, b ∈ (IsLocalRing.maximalIdeal V).comap g ↔ ‖z b‖ < 1 := fun b => (V.valuation_lt_one_iff _).trans (abvValuationSubring_valuation_lt_one_iff (v := NormedField.toAbsoluteValue ℂ_[p]) _ (z b))
  obtain ⟨d, e⟩ := c3_tr T.af T.lin.2 B (fun d a m => ⟨H.st d m.1, (H.vi d a).trans_le m.2⟩) _ _ fun a o => by
    have m := H.RA' (O := ⊤) le_top a.2.1 ((tower_mem_fixedField_top_iff T _).2 o) a.2.2
    refine (mf a).trans (.trans ⟨h.2.2 a (H.lr.1 m), fun l => ((W.valuation_le_one_iff _).2 (H.H0.mem_valuationSubring_of_mem_localRing m)).lt_of_ne fun q => ?_⟩ (mg a).symm)
    have i := inv_mem_chartLocalRing m q
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l ((Z.le (H.LR i)).trans (H.H0.v1 i))
    simp [← norm_mul, ← Z.mu a.2.1 (H.LR i), ne_zero_of_valuation_eq_one₂ q, Z.one] at this
  exact ⟨d, H.pn h d, fun a m _ l => (mg _).1 (e ⟨a, H.hR.2 m, H.co.1.1 _ ((W.valuation_le_one_iff _).1 l.le)⟩ ((mf _).2 l))⟩
theorem s0 : D s ≠ 0 := fun o => by simpa [o] using H.ds
theorem us : c3U T D W s y s := ⟨H.lr.2 H.co.2.1, H.co.2.2.2.1, by rw [div_self H.s0, map_one]⟩
variable (U : c3U T D W s y S)
include U
theorem un (o : I ≤ O) : IsParameterAt (fx (Qb p) T.af O) W S := by
  obtain ⟨L, vd⟩ := H.lv O o
  obtain ⟨t, mt, ut⟩ := L.par
  obtain ⟨c, h, mh, e⟩ := L.star mt ut (H.up U.1)
  obtain ⟨t0, dv⟩ := L.dv mt ut
  have w : D t / D s ∈ W := mem_of_mem_fractionsUnitDenominatorAt_of_val_le_one H.co.1 H.mem_valuationSubring_of_val_le_one (deriv_div_mem_fractionsUnitDenominatorAt H.derivationQuotientMem (H.mem_fractions_of_mem_chartLocalRing mt)) (by rw [map_div₀, H.ds, div_one, ← L.un1 ut]; exact vd t ut.1)
  have h1 : W.valuation h = 1 := ((W.valuation_le_one_iff _).2 (L.mem_valuationSubring_of_mem_localRing mh)).eq_of_not_lt fun l => by
    refine (valuation_mul_lt_one_of_lt_one_of_mem (W.valuation.map_add_lt l (valuation_mul_lt_one_of_lt_one_of_mem ut.2.1 (L.mem_valuationSubring_of_mem_localRing (dv h mh)))) w).ne ((congrArg _ ?_).trans U.2.2)
    rw [e, map_add, D.leibniz, show D (algebraMap _ _ c) = 0 from D.map_algebraMap c.1, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have c1 : ‖-c.1‖ < 1 := by
    rw [norm_neg]
    refine norm_lt_one_of_valuation_algebraMap_lt_one H.co.1 (norm_coe_unitBall_le_one c) ?_
    have := W.valuation.map_sub_lt U.2.1 (valuation_mul_lt_one_of_lt_one_of_mem ut.2.1 (L.mem_valuationSubring_of_mem_localRing mh))
    rwa [sub_eq_iff_eq_add.2 e] at this
  have := L.cs c1 (t := t * h) (by rw [map_mul, L.un1 ut, abv_eq_one_of_valuation_eq_one H.co.1 h1, mul_one])
  rw [map_neg, sub_neg_eq_add, add_comm, map_mul, h1, mul_one] at this
  exact ⟨mem_field_of_mem_chartLocalRing (H.up U.1), U.2.1, fun a m l => (ut.2.2 a m l).trans_eq (this.symm.trans (congrArg _ e.symm))⟩
theorem pts {c : ℂ_[p]} (h : ‖c‖ < 1) : ∃ z, IsPointOverUnramifiedPoint T v x W z ∧ z S = c := by
  obtain ⟨z, h, e⟩ := H.ex S ⟨H.co.1, H.lr.1 U.1, H.un U (O := ⊤) le_top⟩ c h
  obtain ⟨d, k⟩ := H.pc h
  exact ⟨_, k, by rw [Function.comp, (tower_mem_fixedField_top_iff T _).1 (mem_field_of_mem_chartLocalRing U.1), e]⟩
theorem ser (h : a ∈ R) (f : ∀ d ∈ I, T.af d a = a) : ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set T.KK), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ G ⊆ fractionsUnitDenominatorAt W R ∧ isClosedUnderDivisionWithRemainder S (K : Set (Qb p)) G := by
  obtain ⟨O, o, m⟩ := c3_st f
  obtain ⟨e, e0, k⟩ := H.exists_smul_mem_chartLocalRing h m
  obtain ⟨K, G, h1, h2, h3, h4⟩ := expansion_coeff_mem_finite_extension (H.lv O o).1 (H.up U.1) (H.un U o) e0 k
  refine ⟨K, G, h1, h2, fun g q => ?_, h4⟩
  have := mul_mem (mem_fractionsUnitDenominatorAt_of_mem (W := W) (H.cR e⁻¹)) (H.mem_fractions_of_mem_chartLocalRing (h3 g q))
  rwa [← Algebra.smul_def, inv_smul_smul₀ e0] at this
theorem lip (h : a ∈ R) (f : ∀ d ∈ I, T.af d a = a) (k : IsPointOverUnramifiedPoint T v x W z) (k' : IsPointOverUnramifiedPoint T v x W z') : ‖z a - z' a‖ ≤ v a * ‖z S - z' S‖ := by
  obtain ⟨K, G, -, m, le, g⟩ := H.ser U h f
  obtain ⟨r, c, rfl, e⟩ := c3_seq g m
  obtain ⟨o, k0, e0⟩ := H.pts U (c := 0) (by simp)
  have mS := H.LR U.1
  obtain ⟨o, Z, q⟩ := H.ext k0
  have b := Z.remainder_and_coeff_le (mem_fractionsUnitDenominatorAt_of_mem mS) (fun n => le (e n).1) (fun n => (e n).2.2) H.H0.hv H.H0.hc (H.H0.un1 (H.un U (O := ⊤) le_top)) ((q S mS).trans e0)
  have hs : ∀ z, IsPointOverUnramifiedPoint T v x W z → HasSum (fun n => (c n : ℂ_[p]) * z S ^ n) (z (r 0)) := fun z k => by
    obtain ⟨o, Z, q⟩ := H.ext k
    have := Z.sum (mem_fractionsUnitDenominatorAt_of_mem mS) (fun n => le (e n).1) (fun n => (e n).2.2) (by rw [q S mS]; exact H.lt k mS U.2.1) b
    rwa [q S mS, q _ h] at this
  refine norm_le_of_hasSum_of_forall_le ((hs z k).sub (hs z' k')) fun n => ?_
  rw [← mul_sub, norm_mul, PadicComplex.norm_extends]
  refine mul_le_mul (b n).2 ?_ (norm_nonneg _) (v.nonneg _)
  cases n with
  | zero => simp
  | succ n => simpa using hz_pow (H.lt k mS U.2.1).le (H.lt k' mS U.2.1).le n
omit U
theorem ip (h : IsPointOverUnramifiedPoint T v x W z) {d : Y.Q} (k : IsPointOverUnramifiedPoint T v x W (z ∘ T.af d)) : d ∈ I := H.sep d fun O o => H.fr O z h.1 d fun a m f => by
  simpa [(tower_mem_fixedField_top_iff T _).1 (mem_field_of_mem_chartLocalRing H.us.1), sub_eq_zero] using H.lip H.us m (fun d q => (tower_mem_fixedField_iff T _ _).1 f d (o q)) k h
end c3S
end ProPGrothendieck.CurveTowers.C
