import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part54

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.C (isClosedUnderDivisionWithRemainder c3H c3_seq c3_cl c3_per)
open ProPGrothendieck.CurveTowers.O (padicComplex_norm_sub_le_max₄ norm_eq_of_norm_sub_lt_norm₂ norm_le_of_hasSum_of_forall_le hz_pow sh_bd)
open AbsoluteGrothendieck.L0 (Qb)
theorem c3D.nf {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s y : F} {φ : W.A →+* PowerSeries (Qb p)}
    (H : c3D v D L W s φ) (ur : ∀ V t, PlaceLiesInLocalDisc p W V → IsParameterAt L V t → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t) {k : ℕ} {β : Qb p} (β1 : ‖β‖ ≤ 1) (l : v p < ‖β‖ ^ p ^ k) (y0 : y ≠ 0) (m : y ^ p ^ k ∈ L)
    (y1 : v (y - 1) ≤ ‖β‖) : ∃ g ∈ L, (g * y) ^ p ^ k ∈ W.A ∧ W.W.valuation (β⁻¹ • (g * y - 1)) < 1 := by
  have q0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have β0 : β ≠ 0 := by rintro rfl; rw [norm_zero, zero_pow q0] at l; exact (v.nonneg _).not_gt l
  have na := H.na
  have pt := H.pt
  obtain ⟨g, mg, o, u1, u2⟩ : ∃ g ∈ L, (g * y) ^ p ^ k ∈ W.A ∧ W.W.valuation (g * y) = 1 ∧ v (g * y - 1) ≤ ‖β‖ := by
    obtain ⟨g, mg, o, w⟩ := H.root ur q0 y0 m
    have u1 : W.W.valuation (g * y) = 1 := (pow_eq_one_iff_left q0).1 (by rw [← map_pow]; exact (W.W.valuation.map_eq_of_sub_lt (by rwa [map_one])).trans (map_one _))
    obtain b | b := β1.eq_or_lt
    · exact ⟨g, mg, o, u1, b ▸ abv_sub_le_of_le_of_le na (abv_eq_one_of_valuation_eq_one pt u1).le v.map_one.le⟩
    have g1 : W.W.valuation g = 1 := by simpa [valuation_eq_one_of_abv_sub_one_lt_one pt (y1.trans_lt b)] using u1
    have g2 := abv_eq_one_of_valuation_eq_one pt g1
    obtain ⟨h, mh, ap⟩ := H.ap mg g2.le
    have gh : v (g - h) ≤ ‖β‖ := not_lt.1 fun n => by
      obtain ⟨e, e1⟩ := H.nrm (sub_mem mg (H.dk.mL mh)) (v.pos_iff.1 ((norm_nonneg _).trans_lt n))
      have e2 : ‖e‖ * ‖β‖ < 1 := by
        rw [← e1, abv_smul_eq_norm_mul H.vc]
        exact mul_lt_mul_of_pos_left n (norm_pos_iff.2 (by rintro rfl; simp at e1))
      have k1 := (absoluteValue_add_pow_sub_le_prime hp.out na (y1.trans β1) v.map_one.le k).trans l.le
      have k2 := (absoluteValue_add_pow_sub_le_prime hp.out na (abv_sub_le_of_le_of_le na g2.le (H.dk.le mh)) (H.dk.le mh) k).trans l.le
      have k3 : v (g ^ p ^ k * ((y - 1 + 1) ^ p ^ k - (y - 1) ^ p ^ k - 1 ^ p ^ k + (y - 1) ^ p ^ k)) ≤ ‖β‖ ^ p ^ k := by
        rw [map_mul, map_pow, g2, one_pow, one_mul]
        exact abv_add_le_of_le_of_le na k1 (by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) y1 _)
      have k4 : v (e ^ p ^ k • ((g * y) ^ p ^ k - h ^ p ^ k) - (e • (g - h)) ^ p ^ k) < 1 := by
        rw [smul_pow, ← smul_sub, abv_smul_eq_norm_mul H.vc, norm_pow]
        refine (mul_le_mul_of_nonneg_left ((congrArg v ?_).trans_le (abv_add_le_of_le_of_le na k3 k2)) (by positivity)).trans_lt (by rw [← mul_pow]; exact pow_lt_one₀ (by positivity) e2 q0)
        rw [sub_add_cancel y, sub_add_cancel g, mul_pow, one_pow]; ring
      have := sub_mem (H.mem_valuationSubring_of_mem_discRing (H.sa (sub_mem o (pow_mem mh _)) (by simpa only [sub_add_cancel] using abv_add_le_of_le_of_le na k4.le (b := (e • (g - h)) ^ p ^ k) (by rw [map_pow, e1, one_pow])))) (pt.2.1 _ k4)
      rw [sub_sub_cancel, ← W.W.valuation_le_one_iff, map_pow, pow_le_one_iff q0, W.W.valuation_le_one_iff] at this
      exact ap e e1 this
    have h1 : W.W.valuation h = 1 := (W.W.valuation.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, g1]; exact valuation_lt_one_of_abv_lt_one pt (gh.trans_lt b))).trans g1
    refine ⟨h⁻¹ * g, mul_mem (inv_mem (H.dk.mL mh)) mg, by rw [mul_assoc, mul_pow]; exact mul_mem (pow_mem (H.inv mh h1) _) o, by rw [mul_assoc, map_mul, u1, map_inv₀, h1]; simp, ?_⟩
    rw [show h⁻¹ * g * y - 1 = h⁻¹ * (g * (y - 1) + (g - h)) by have := ne_zero_of_valuation_eq_one₂ h1; field_simp; ring, map_mul, map_inv₀, abv_eq_one_of_valuation_eq_one pt h1, inv_one, one_mul]
    exact abv_add_le_of_le_of_le na (by rwa [map_mul, g2, one_mul]) gh
  obtain ⟨w, e⟩ : ∃ w, g * y = 1 + algebraMap _ F β * w := ⟨β⁻¹ • (g * y - 1), by rw [← Algebra.smul_def, smul_inv_smul₀ β0, add_sub_cancel]⟩
  have w1 : v w ≤ 1 := by rwa [e, add_sub_cancel_left, map_mul, H.vc, mul_le_iff_le_one_right (norm_pos_iff.2 β0)] at u2
  have f := c3_fs hp.out na w1 (H.vc β ▸ β1) (k := k) (by rwa [map_pow, H.vc])
  rw [← e, ← map_pow, ← map_inv₀, ← Algebra.smul_def] at f
  obtain ⟨c', -, c1, -, -, z, -⟩ := H.div0 ⟨_, H.sa (c := (β ^ p ^ k)⁻¹) (sub_mem o (one_mem _)) (by simpa only [sub_add_cancel] using abv_add_le_of_le_of_le na f.le ((integralElementsSubring₂ na).pow_mem w1 (p ^ k)))⟩
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c' (Nat.pos_of_ne_zero q0)
  rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) q0, ← H.vc] at c1
  have wc : W.W.valuation (w - algebraMap _ F c) < 1 := by
    rw [← pow_lt_one_iff q0, ← map_pow]
    refine (congrArg _ ?_).trans_lt (W.W.valuation.map_sub_lt (W.W.valuation.map_sub_lt z (valuation_lt_one_of_abv_lt_one pt f)) (valuation_lt_one_of_abv_lt_one pt ((absoluteValue_add_pow_sub_le_prime hp.out na (abv_sub_le_of_le_of_le na w1 c1) c1 k).trans_lt H.p1)))
    rw [sub_add_cancel w, map_pow]; ring
  have a1 : W.W.valuation (algebraMap _ F (1 + β * c)) = 1 := (W.W.valuation.map_eq_of_sub_lt (by
    rw [Valuation.map_sub_swap, u1]
    refine (congrArg _ ?_).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem wc (pt.2.2.1 β β1))
    rw [e, map_add, map_mul, map_one]; ring)).trans u1
  have a2 := H.inv (H.cA (H.vc _ ▸ (abv_eq_one_of_valuation_eq_one pt a1).le)) a1
  refine ⟨(algebraMap _ F (1 + β * c))⁻¹ * g, mul_mem (H.dk.mL a2) mg, by rw [mul_assoc, mul_pow]; exact mul_mem (pow_mem a2 _) o, (congrArg _ ?_).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem wc (H.mem_valuationSubring_of_mem_discRing a2))⟩
  have := ne_zero_of_valuation_eq_one₂ a1
  rw [inv_smul_eq_iff₀ β0, Algebra.smul_def, mul_assoc, e]
  field_simp
  rw [map_add, map_mul, map_one]; ring
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (W : ResidueDisc₂ T.KK) (s : T.KK) (φ : W.A →+* PowerSeries (Qb p)) (R : Subring T.KK)
structure c3S : Prop where
  H0 : c3D v D (fx (Qb p) T.af ⊤) W s φ
  vi : ∀ d a, v (T.af d a) = v a
  hI : ∀ d, d ∈ LocalGroupSubset T v
  ds : v (D s) = 1
  hR : ∀ {a}, a ∈ R ↔ a ∈ LocalDiscRegularFunctions T W
  hV : ∀ {a}, a ∈ R ↔ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V
  vd : ∀ a ∈ fx (Qb p) T.af ⊤, v (D a) ≤ v a
  dR : ∀ a ∈ R, D a / D s ∈ R
  ex : ∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsLocalDiscPoint T W z ∧ z s = c
  le : ∀ z, IsLocalDiscPoint T W z → ∀ a ∈ R, ‖z a‖ ≤ v a
def c3U (S : T.KK) : Prop := S ∈ W.A ∧ W.W.valuation S < 1 ∧ W.W.valuation (D S / D s) = 1
variable {T v D W s φ R} {a S : T.KK} {z z' : T.KK → ℂ_[p]}
namespace c3S
variable (H : c3S T v D W s φ R)
include H
theorem LR (h : a ∈ W.A) : a ∈ R := H.hV.2 fun _ => H.H0.AV h
theorem pR {n : ℕ} (n0 : n ≠ 0) (h : a ^ n ∈ R) : a ∈ R := H.hV.2 fun V o => by
  have := H.hV.1 h V o
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff n0, V.valuation_le_one_iff] at this
theorem cR (c : Qb p) : algebraMap _ _ c ∈ R := H.hV.2 fun _ o => algebraMap_mem_of_specialization o c
theorem sR (c : Qb p) (h : a ∈ R) : c • a ∈ R := by rw [Algebra.smul_def]; exact mul_mem (H.cR c) h
theorem st (d : Y.Q) (h : a ∈ R) : T.af d a ∈ R := by
  obtain ⟨c, c0, i⟩ := H.hR.1 h
  exact H.hR.2 ⟨c, c0, section12_lemma23 T d c a ▸ i.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun r => ((section12_lemma24 T _).1 (H.H0.dk.mL r.2) d).symm)⟩
theorem mem_discRing_of_fixed_of_le_one (h : a ∈ R) (m : ∀ d, T.af d a = a) (a1 : v a ≤ 1) : a ∈ W.A := H.H0.mA ((section12_lemma24 T _).2 m) a1 (H.hV.1 h)
theorem nrm (h : a ∈ R) : ∃ n ≠ 0, ∃ N ∈ R, (∀ d, T.af d N = N) ∧ v N = v a ^ n ∧ (∃ M ∈ R, N = a * M) ∧ (v a ≤ 1 → v (N - a ^ n) < 1) := by
  classical
  have f := (isLocallyConstant_orbit_map₂ T.lin.2 a).range_finite
  have mf : ∀ b, b ∈ f.toFinset ↔ ∃ d, T.af d a = b := fun b => f.mem_toFinset
  have mv : ∀ d, ∀ b ∈ f.toFinset, T.af d b ∈ f.toFinset := fun d b m => by
    obtain ⟨e, rfl⟩ := (mf b).1 m
    exact (mf _).2 ⟨_, section12_lemma20 T d e a⟩
  have mr : ∀ b ∈ f.toFinset, b ∈ R := fun b m => by
    obtain ⟨e, rfl⟩ := (mf b).1 m
    exact H.st e h
  have m1 := (mf a).2 ⟨1, by simp⟩
  refine ⟨f.toFinset.card, Finset.card_ne_zero.2 ⟨_, m1⟩, ∏ b ∈ f.toFinset, b, prod_mem mr, fun d => ?_, ?_,
    ⟨_, prod_mem fun b m => mr b (Finset.mem_of_mem_erase m), (Finset.mul_prod_erase _ (fun b => b) m1).symm⟩, fun a1 => ?_⟩
  · rw [map_prod]
    exact Finset.prod_nbij' (T.af d) (T.af d⁻¹) (mv d) (mv _) (fun b _ => by rw [map_inv]; exact (T.af d).symm_apply_apply b) (fun b _ => by rw [map_inv]; exact (T.af d).apply_symm_apply b) fun _ _ => rfl
  · rw [map_prod]
    refine Finset.prod_eq_pow_card fun b m => ?_
    obtain ⟨e, rfl⟩ := (mf b).1 m
    exact H.vi e a
  have k : ∀ b ∈ f.toFinset, v (b - a) < 1 ∧ v b ≤ 1 := fun b m => by
    obtain ⟨e, rfl⟩ := (mf b).1 m
    exact ⟨H.hI e a a1, H.vi e a ▸ a1⟩
  generalize f.toFinset = E at k
  induction E using Finset.induction_on with
  | empty => simp
  | insert b E o ih =>
    rw [Finset.prod_insert o, Finset.card_insert_of_notMem o, show ∀ P, b * P - a ^ (E.card + 1) = (P - a ^ E.card) * b + (b - a) * a ^ E.card from fun _ => by ring]
    refine abv_add_lt_of_lt_of_lt H.H0.na ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (ih fun c m => k c (Finset.mem_insert_of_mem m)) (k b (Finset.mem_insert_self _ _)).2
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (k b (Finset.mem_insert_self _ _)).1 ((integralElementsSubring₂ H.H0.na).pow_mem a1 _)
theorem nrm' (h : a ∈ R) (a1 : v a ≤ 1) : ∃ n ≠ 0, ∃ N ∈ W.A, (∃ M ∈ R, N = a * M) ∧ v (N - a ^ n) < 1 := by
  obtain ⟨n, n0, N, m, f, e, o, k⟩ := H.nrm h
  exact ⟨n, n0, N, H.mem_discRing_of_fixed_of_le_one m f (e ▸ pow_le_one₀ (v.nonneg _) a1), o, k a1⟩
theorem mem_valuationSubring_of_le_one (h : a ∈ R) (a1 : v a ≤ 1) : a ∈ W.W := by
  obtain ⟨n, n0, N, m, -, k⟩ := H.nrm' h a1
  have := sub_mem (H.H0.mem_valuationSubring_of_mem_discRing m) (H.H0.pt.2.1 _ k)
  rwa [sub_sub_cancel, ← W.W.valuation_le_one_iff, map_pow, pow_le_one_iff n0, W.W.valuation_le_one_iff] at this
theorem iR (h : a ∈ R) (o : W.W.valuation a = 1) : a⁻¹ ∈ R := by
  obtain ⟨n, -, N, m, ⟨M, mM, rfl⟩, k⟩ := H.nrm' h (abv_eq_one_of_valuation_eq_one H.H0.pt o).le
  have u : W.W.valuation (a * M) = 1 := (W.W.valuation.map_eq_of_sub_lt (x := a ^ n) (by simpa [o] using valuation_lt_one_of_abv_lt_one H.H0.pt k)).trans (by simp [o])
  have := mul_mem mM (H.LR (H.H0.inv m u))
  rwa [mul_inv_rev, mul_inv_cancel_left₀ (right_ne_zero_of_mul (ne_zero_of_valuation_eq_one₂ u))] at this
theorem hom (h : IsLocalDiscPoint T W z) : c3H v R z := ⟨H.cR, h.1, fun m m' => (h.2.1 _ (H.hR.1 m) _ (H.hR.1 m')).1, fun m m' => (h.2.1 _ (H.hR.1 m) _ (H.hR.1 m')).2, H.le z h _⟩
theorem lt (h : IsLocalDiscPoint T W z) (m : a ∈ R) (o : W.W.valuation a < 1) : ‖z a‖ < 1 := by
  obtain ⟨n, n0, N, mN, -, k⟩ := H.nrm' m (H.H0.pt.1 _ ((W.W.valuation_le_one_iff _).1 o.le))
  have u := h.2.2 N mN (by simpa using W.W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one H.H0.pt k) (y := a ^ n) (by rw [map_pow]; exact pow_lt_one₀ zero_le o n0))
  have := (padicComplex_norm_sub_le_max₄ _ _).trans_lt (max_lt u ((H.le z h _ (sub_mem (H.LR mN) (pow_mem m n))).trans_lt k))
  rwa [(H.hom h).sub (H.LR mN) (pow_mem m n), sub_sub_cancel, (H.hom h).pow m, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) n0] at this
theorem pc : IsPointOverUnramifiedTower T v W z ↔ IsLocalDiscPoint T W z := ⟨fun h => h.1, fun h => ⟨h, fun _ m _ o => H.lt h (H.hR.2 m) o⟩⟩
theorem pn (h : IsLocalDiscPoint T W z) (d : Y.Q) : IsLocalDiscPoint T W (z ∘ T.af d) := ⟨fun c => by rw [Function.comp, T.lin.1, h.1], fun a m b m' => by
  simpa only [Function.comp, map_add, map_mul] using h.2.1 _ (H.hR.1 (H.st d (H.hR.2 m))) _ (H.hR.1 (H.st d (H.hR.2 m'))), fun a m o => by
  rw [Function.comp, (section12_lemma24 T _).1 (H.H0.dk.mL m)]; exact h.2.2 a m o⟩
theorem s0 : D s ≠ 0 := fun o => by simpa [o] using H.ds
theorem us : c3U T D W s s := ⟨H.H0.dk.sA, H.H0.sl, by rw [div_self H.s0, map_one]⟩
theorem bd (O : OpenSubgroup Y.Q) : ∃ C, ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ C * v a := by
  have := galois_section12_lemma8 T
  have := (section12_lemma17 T O O.isOpen).1
  refine sh_bd (IntermediateField.extendScalars (section12_lemma16 T O)) H.H0.na (fun σ a => ?_) D fun t => H.vd t t.2
  obtain ⟨c, -, e⟩ := section12_lemma3 T ⊤ isOpen_univ σ.toRingEquiv fun z hz => σ.commutes ⟨z, hz⟩
  rw [← H.vi c a, ← e]; rfl
variable (U : c3U T D W s S)
include U
theorem ser (h : a ∈ R) (f : ∀ d, T.af d a = a) : ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set T.KK), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ G ⊆ R ∧ isClosedUnderDivisionWithRemainder S (K : Set (Qb p)) G := by
  obtain ⟨e, e0, k⟩ : ∃ e : Qb p, e ≠ 0 ∧ v (e • a) ≤ 1 := by
    obtain rfl | o := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, by simp⟩
    obtain ⟨e, k⟩ := H.H0.nrm ((section12_lemma24 T _).2 f) o
    exact ⟨e, by rintro rfl; simp at k, k.le⟩
  obtain ⟨K, G, h1, h2, h3, h4⟩ := H.H0.lv U.1 U.2.1 U.2.2 e0 (H.mem_discRing_of_fixed_of_le_one (H.sR e h) (fun d => by rw [section12_lemma23, f]) k)
  exact ⟨K, G, h1, h2, fun g q => inv_smul_smul₀ e0 g ▸ H.sR e⁻¹ (H.LR (h3 g q)), h4⟩
theorem xp (h : a ∈ R) (f : ∀ d, T.af d a = a) : ∃ (r : ℕ → T.KK) (c : ℕ → Qb p), r 0 = a ∧ (∀ n, r n ∈ R ∧ r n = algebraMap _ _ (c n) + S * r (n + 1) ∧ v (r n) ≤ v a ∧ ‖c n‖ ≤ v a) ∧
    ∀ z, IsLocalDiscPoint T W z → HasSum (fun n => (c n : ℂ_[p]) * z S ^ n) (z a) := by
  obtain ⟨K, G, -, m, le, g⟩ := H.ser U h f
  obtain ⟨r, c, rfl, e⟩ := c3_seq g m
  obtain ⟨-, S1, -, V, b, t, mt, o, l, -, q⟩ := H.H0.par U.1 U.2.1 U.2.2
  obtain ⟨y, k0, e0⟩ := H.ex b (by rw [PadicComplex.norm_extends]; exact H.H0.c1 o l)
  have mS := H.LR U.1
  have Z := H.hom k0
  have ms := H.LR H.us.1
  have b := Z.remainder_and_coeff_le mS (fun n => le (e n).1) (fun n => (e n).2.2) H.H0.na H.H0.vc S1 (by rw [q, Z.mu (sub_mem ms (H.cR _)) (H.LR mt), Z.sub ms (H.cR _), Z.cs, e0, sub_self, zero_mul])
  exact ⟨r, c, rfl, fun n => ⟨le (e n).1, (e n).2.2, b n⟩, fun z k => (H.hom k).sum mS (fun n => le (e n).1) (fun n => (e n).2.2) (H.lt k mS U.2.1) b⟩
theorem lip (h : a ∈ R) (f : ∀ d, T.af d a = a) (k : IsLocalDiscPoint T W z) (k' : IsLocalDiscPoint T W z') : ‖z a - z' a‖ ≤ v a * ‖z S - z' S‖ := by
  obtain ⟨r, c, -, b, hs⟩ := H.xp U h f
  refine norm_le_of_hasSum_of_forall_le ((hs z k).sub (hs z' k')) fun n => ?_
  rw [← mul_sub, norm_mul, PadicComplex.norm_extends]
  refine mul_le_mul (b n).2.2.2 ?_ (norm_nonneg _) (v.nonneg _)
  cases n with
  | zero => simp
  | succ n => simpa using hz_pow (H.lt k (H.LR U.1) U.2.1).le (H.lt k' (H.LR U.1) U.2.1).le n
theorem pts {c : ℂ_[p]} (h : ‖c‖ < 1) : ∃ z, IsLocalDiscPoint T W z ∧ z S = c := by
  obtain ⟨r, e, r0, b, hs⟩ := H.xp U (H.LR H.us.1) ((section12_lemma24 T _).1 (H.H0.dk.mL H.us.1))
  obtain ⟨-, -, w, -⟩ := H.H0.par U.1 U.2.1 U.2.2
  rw [H.H0.s1] at b
  have pt := H.H0.pt
  have sm : ∀ n, W.W.valuation (r n - algebraMap _ _ (e n)) < 1 := fun n => by rw [sub_eq_iff_eq_add'.2 (b n).2.1]; exact valuation_mul_lt_one_of_lt_one_of_mem U.2.1 (H.mem_valuationSubring_of_le_one (b _).1 (b _).2.2.1)
  have e0 : ‖e 0‖ < 1 := norm_lt_one_of_valuation_algebraMap_lt_one pt (b 0).2.2.2 (by simpa [r0] using W.W.valuation.map_sub_lt H.H0.sl (sm 0))
  have r1 : W.W.valuation (r 1) = 1 := by
    have := (H.H0.cs e0 H.H0.s1).1
    rwa [sub_eq_iff_eq_add'.2 (r0.symm.trans (b 0).2.1), map_mul, w, mul_eq_left₀ H.H0.w0.ne'] at this
  have e1 : ‖e 1‖ = 1 := by rw [← H.H0.vc]; exact abv_eq_one_of_valuation_eq_one pt ((W.W.valuation.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, r1]; exact sm 1)).trans r1)
  have bn : ∀ n (t : ℂ_[p]), ‖(e n : ℂ_[p]) * t‖ ≤ ‖t‖ := fun n t => by
    rw [norm_mul, PadicComplex.norm_extends]; exact mul_le_of_le_one_left (norm_nonneg _) (b n).2.2.2
  have su : Summable fun n => (e n : ℂ_[p]) * c ^ n := .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg c) h) fun n => (bn n _).trans_eq (norm_pow _ _)
  obtain ⟨z, k, q⟩ := H.ex _ ((norm_le_of_hasSum_of_forall_le su.hasSum (ε := max ‖e 0‖ ‖c‖) fun n => by
    cases n with
    | zero => simp
    | succ n => exact le_max_of_le_right ((bn _ _).trans (by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) h.le n.succ_ne_zero))).trans_lt (max_lt e0 h))
  refine ⟨z, k, ?_⟩
  have η := max_lt (H.lt k (H.LR U.1) U.2.1) h
  have := norm_le_of_hasSum_of_forall_le ((hasSum_nat_add_iff' 2).2 ((hs z k).sub su.hasSum)) (ε := max ‖z S‖ ‖c‖ * ‖z S - c‖) fun n => by
    rw [← mul_sub]
    exact (bn _ _).trans ((hz_pow (le_max_left _ _) (le_max_right _ _) (n + 1)).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) η.le n.succ_ne_zero) (norm_nonneg _)))
  simp only [q, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, sub_self, zero_add, zero_sub, norm_neg, ← mul_sub, mul_zero, norm_mul, PadicComplex.norm_extends, e1] at this
  by_contra n
  exact (mul_lt_mul_of_pos_right η (norm_pos_iff.2 (sub_ne_zero.2 n))).not_ge this
end c3S
end ProPGrothendieck.CurveTowers.T.L
