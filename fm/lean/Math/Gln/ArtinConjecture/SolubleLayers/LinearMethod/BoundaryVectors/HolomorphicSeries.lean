import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingDefs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] {D : Disc p I X} {ρ ρ' : I → ℝ}
  {R R' : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedCommRing R'] [IsUltrametricDist R']
  [CompleteSpace R'] {f : X → ℂ_[p]}

namespace HolomorphicLaurentSeries
theorem rat_inj : Injective (rat (p := p) (I := I)) := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
theorem rat_add (a b : I → PInvertedNaturals p) : rat (a + b) = rat a + rat b := rfl

theorem radiusWeight_le_pow_deg (h : IsRad ρ) {r : ℝ} (r0 : 0 < r) (hr : ∀ i, ρ i ≤ r) (a : I → PInvertedNaturals p) : radiusWeight ρ (rat a) ≤ r ^ C.Rec.deg a := by
  rw [radiusWeight_eq_prod _ h.pos, C.Rec.deg, Real.rpow_sum_of_pos r0]
  exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (h.pos i).le _) fun i _ => Real.rpow_le_rpow (h.pos i).le (hr i) (Ser.exponent_nonneg₂ _)

theorem le_one (h : IsRad ρ) (a : I → PInvertedNaturals p) : radiusWeight ρ (rat a) ≤ 1 := by simpa using radiusWeight_le_pow_deg h one_pos (fun i => (h.lt i).le) a
theorem one_le (h : IsRad ρ) (a : I → PInvertedNaturals p) : 1 ≤ radiusWeight ρ (-rat a) := by rw [wgt_neg_eq_inv, one_le_inv₀ (radiusWeight_pos _ _)]; exact le_one h a

theorem mon_le (h : IsRad ρ) {x} (hx : x ∈ box D ρ) (a) : ‖D.mon a x‖ ≤ radiusWeight ρ (rat a) := by
  rw [radiusWeight_eq_prod _ h.pos, Disc.mon, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_addChar _ _).trans_le (Real.rpow_le_rpow (norm_nonneg _) (hx i) (Ser.exponent_nonneg₂ _))

theorem wgt_rpow_eq_rpow (h : ∀ i, 0 < ρ i) (s : ℝ) (a) : radiusWeight (fun i => ρ i ^ s) a = radiusWeight ρ a ^ s := by
  rw [radiusWeight, radiusWeight, ← Real.exp_mul, mul_comm, Finset.mul_sum]; simp only [Real.log_rpow (h _), mul_assoc]

variable (D ρ) in
structure Good (S : Subring ℂ_[p]) (J : ℂ_[p] → R) : Prop where
  closed : IsClosed (S : Set ℂ_[p])
  one : J 1 = 1
  add : ∀ a b : S, J (a + b) = J a + J b
  mul : ∀ a b : S, J (a * b) = J a * J b
  small : ∀ ε > 0, ∃ δ > 0, ∀ a : S, ‖a‖ < δ → ‖J a‖ < ε
  conv : ∀ f ∈ D.holIn S, Tendsto (fun a => ‖J (D.coeff f a)‖ * radiusWeight ρ (rat a)) cofinite (𝓝 0)

variable (D ρ) in
def ser (J : ℂ_[p] → R) (f : X → ℂ_[p]) : BanachLaurentSeries R ρ := ∑' a, BanachLaurentSeries.single ρ (rat a) (J (D.coeff f a))

namespace Good
variable {S : Subring ℂ_[p]} {J : ℂ_[p] → R} (G : Good D ρ S J)
include G

theorem zero : J 0 = 0 := by simpa using G.add 0 0

theorem hasSum (hf : f ∈ D.holIn S) : HasSum (fun a => BanachLaurentSeries.single ρ (rat a) (J (D.coeff f a))) (ser D ρ J f) :=
  (BanachLaurentSeries.summable_single (G.conv f hf)).hasSum

theorem coeff (hf : f ∈ D.holIn S) (b) : BanachLaurentSeries.coeff b (ser D ρ J f) = J (extend rat (D.coeff f) 0 b) := by
  rw [← ((G.hasSum hf).map _ (BanachLaurentSeries.continuous_coeff b)).tsum_eq]
  by_cases h : ∃ a : I → PInvertedNaturals p, rat a = b
  · obtain ⟨a, rfl⟩ := h; simp [rat_inj.eq_iff, rat_inj.extend_apply]
  · rw [extend_apply' _ _ _ h]; simp [not_exists.1 h, G.zero]

theorem term (c : ℂ_[p]) (a) : ser D ρ J (c • D.mon a) = BanachLaurentSeries.single ρ (rat a) (J c) := by
  rw [ser, Disc.coeff_smul _ (Disc.mon_mem a), tsum_eq_single a fun b h => by simp [Disc.coeff_mon, h, G.zero]]
  simp [Disc.coeff_mon]

theorem mon (a) : ser D ρ J (D.mon a) = BanachLaurentSeries.single ρ (rat a) 1 := by rw [← G.one, ← G.term, one_smul]

theorem const (c) : ser D ρ J (fun _ => c) = BanachLaurentSeries.const ρ (J c) :=
  (congrArg _ (by funext x; simp [Ser.mon_zero])).trans ((G.term c 0).trans (BanachLaurentSeries.const_eq _ _).symm)

theorem mem (hf : f ∈ D.holIn S) (i) : ser D ρ J f ∈ BanachLaurentSeries.reg R ρ i :=
  (BanachLaurentSeries.isClosed_reg i).mem_of_tendsto (G.hasSum hf) (.of_forall fun _ => sum_mem fun a _ =>
    BanachLaurentSeries.single_mem (a := rat a) (Rat.cast_nonneg.1 (Ser.exponent_nonneg₂ (a i))) _)

theorem norm_le (hf : f ∈ D.holIn S) {B : ℝ} : ‖ser D ρ J f‖ ≤ B ↔ ∀ a, ‖J (D.coeff f a)‖ * radiusWeight ρ (rat a) ≤ B :=
  ⟨fun h a => by simpa only [G.coeff hf, rat_inj.extend_apply] using BanachLaurentSeries.norm_le_iff.1 h (rat a),
    fun h => IsUltrametricDist.norm_tsum_le_of_forall_le fun a => (BanachLaurentSeries.norm_single _ _ _).trans_le (h a)⟩

theorem ser_mul {g} (hf : f ∈ D.holIn S) (hg : g ∈ D.holIn S) : ser D ρ J (f * g) = ser D ρ J f * ser D ρ J g := by
  have : NonarchimedeanRing (BanachLaurentSeries R ρ) := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  let φ : S →+ R := .mk' (J ·) G.add
  have c : Continuous φ := continuous_of_continuousAt_zero φ (by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds]; simp only [dist_zero_right]; exact G.small)
  let co {f} (hf : f ∈ D.holIn S) (a) : S := ⟨_, Disc.coeff_mem G.closed hf a⟩
  rw [← (((G.hasSum hf).mul_of_nonarchimedean (G.hasSum hg)).tsum_fiberwise fun b => b.1 + b.2).tsum_eq]
  refine tsum_congr fun a => ?_
  have : HasSum (fun b : _ × _ => if b.1 + b.2 = a then co hf b.1 * co hg b.2 else 0) (co (mul_mem hf hg) a) :=
    (IsInducing.hasSum_iff (g := S.subtype) .subtypeVal _ _).1 ((Disc.coeff_mul (Disc.mem_hol hf) (Disc.mem_hol hg) a).congr_fun fun b => by
      simp only [comp_apply]; split_ifs <;> rfl)
  refine ((this.map φ c).map _ (BanachLaurentSeries.continuous_single ρ (rat a))).tsum_eq.symm.trans ?_
  rw [tsum_subtype _ fun b : (I → PInvertedNaturals p) × (I → PInvertedNaturals p) => BanachLaurentSeries.single ρ (rat b.1) (J (D.coeff f b.1)) * BanachLaurentSeries.single ρ (rat b.2) (J (D.coeff g b.2))]
  refine tsum_congr fun b => ?_
  by_cases e : b.1 + b.2 = a
  · simp [e, BanachLaurentSeries.single_mul, ← rat_add]; exact congrArg _ (G.mul (co hf b.1) (co hg b.2))
  · simp [e]

theorem ser_add {g} (hf : f ∈ D.holIn S) (hg : g ∈ D.holIn S) : ser D ρ J (f + g) = ser D ρ J f + ser D ρ J g := by
  rw [← ((G.hasSum hf).add (G.hasSum hg)).tsum_eq, ser, Disc.coeff_add (Disc.mem_hol hf) (Disc.mem_hol hg)]
  exact tsum_congr fun a => (congrArg _ (G.add ⟨_, Disc.coeff_mem G.closed hf a⟩ ⟨_, Disc.coeff_mem G.closed hg a⟩)).trans (map_add _ _ _)

theorem hom : ∃ Φ : D.holIn S →+* BanachLaurentSeries R ρ, ∀ f, Φ f = ser D ρ J f :=
  ⟨.mk' ⟨⟨fun f => ser D ρ J f, (G.const 1).trans (by rw [G.one, map_one])⟩, fun f g => G.ser_mul f.2 g.2⟩
    fun f g => G.ser_add f.2 g.2, fun _ => rfl⟩
end Good

variable (D) in
theorem good_id (h : IsRad ρ) : Good D ρ ⊤ fun c => c := by
  refine ⟨isClosed_univ, rfl, fun _ _ => rfl, fun _ _ => rfl, fun ε e => ⟨ε, e, fun _ => id⟩, fun f hf => ?_⟩
  obtain ⟨r, r0, r1, hr⟩ := Ser.exists_rho ((pi_norm_lt_iff (x := ρ) one_pos).2 fun i => (Real.norm_of_nonneg (h.pos i).le).trans_lt (h.lt i))
  exact squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (radiusWeight_pos _ _).le) (fun a => mul_le_mul_of_nonneg_left
    (radiusWeight_le_pow_deg h r0 (fun i => (Real.le_norm_self _).trans ((norm_le_pi_norm ρ i).trans hr)) a) (norm_nonneg _)) ((Disc.isSeries_coeff hf).conv r r0 r1)

theorem norm_inc (z : Z2 p) : ‖inc z‖ = ‖z.1‖ := norm_algebraMap' ℂ_[p] z.1
theorem inv_inc (z : Z2 p) : invFun inc (inc z) = z :=
  leftInverse_invFun (f := inc) ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) z
theorem onto {c : ℂ_[p]} (h : c ∈ W2 p) : ∃ z, inc z = c := let ⟨z, a, b⟩ := h; ⟨⟨z, a⟩, b⟩

theorem small {j : Z2 p →+* R} (hj : ∀ z, ‖j z‖ ≤ 1) {n : ℕ} {z} (h : ‖inc z‖ ≤ (p : ℝ)⁻¹ ^ n) : ‖j z‖ ≤ ‖(p : R) ^ n‖ := by
  have np : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  obtain ⟨y, rfl⟩ : ∃ y : Z2 p, p ^ n * y = z := ⟨⟨z / p ^ n, div_mem z.2.1 (pow_mem (natCast_mem _ _) _), by
    rw [norm_div, norm_pow, np, ← norm_inc]; exact div_le_one_of_le₀ h (by positivity)⟩,
    Subtype.ext (by push_cast; exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))⟩
  rw [map_mul, map_pow, map_natCast]; exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hj _))

variable (D) in
theorem good_int (h : IsRad ρ) {j : Z2 p →+* R} (hj : ∀ z, ‖j z‖ ≤ 1) (hp : ‖(p : R)‖ < 1) : Good D ρ (W2 p) fun c => j (invFun inc c) := by
  choose z hz using fun a : W2 p => onto a.2
  have sm : ∀ ε > 0, ∃ δ > 0, ∀ a : W2 p, ‖a.1‖ < δ → ‖j (invFun inc a.1)‖ < ε := fun ε e => by
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp) ε e).exists
    refine ⟨(p : ℝ)⁻¹ ^ n, by have := (Fact.out : p.Prime).pos; positivity, fun a => ?_⟩
    rw [← hz, inv_inc]; exact fun l => (small hj l.le).trans_lt (by simpa using hn)
  refine ⟨IsRingOfIntegersOfClosed.closed, by rw [← map_one inc, inv_inc, map_one], fun a b => by rw [← hz, ← hz, ← map_add, inv_inc, inv_inc, inv_inc, map_add],
    fun a b => by rw [← hz, ← hz, ← map_mul, inv_inc, inv_inc, inv_inc, map_mul], sm, fun f hf => Metric.tendsto_nhds.2 fun ε e => ?_⟩
  obtain ⟨δ, d, H⟩ := sm ε e
  filter_upwards [((good_id D h).conv f (Disc.mem_hol hf)).eventually (gt_mem_nhds (mul_pos d e))] with a ha
  have w0 := radiusWeight_pos ρ (rat a)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  rcases lt_or_ge ‖D.coeff f a‖ δ with l | l
  · exact (mul_le_of_le_one_right (norm_nonneg _) (le_one h a)).trans_lt (H ⟨_, Disc.coeff_mem IsRingOfIntegersOfClosed.closed hf a⟩ l)
  · exact (mul_le_of_le_one_left w0.le (hj _)).trans_lt (lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right l w0.le).trans_lt ha) d.le)
end HolomorphicLaurentSeries

theorem IsRad.norm_principalPart_le (h : IsRad ρ) (a : Pole p I) (g : BanachLaurentSeries R ρ) : ‖BanachLaurentSeries.pp a g‖ ≤ ‖g‖ := (le_mul_of_one_le_right (norm_nonneg _) (HolomorphicLaurentSeries.one_le h _)).trans (BanachLaurentSeries.coeff_le g _)
theorem IsRad.null_principalPart (h : IsRad ρ) (g : BanachLaurentSeries R ρ) : Null fun a : Pole p I => BanachLaurentSeries.pp a g := by
  have := (BanachLaurentSeries.tendsto_coeff g).comp (Injective.tendsto_cofinite (f := fun a : Pole p I => -rat a.e)
    fun a b e => Pole.ext (HolomorphicLaurentSeries.rat_inj (neg_injective e)))
  exact squeeze_zero_norm (fun a => le_mul_of_one_le_right (norm_nonneg _) (HolomorphicLaurentSeries.one_le h a.e)) this
theorem pp_eq_zero_of_mem_triv {g : BanachLaurentSeries R ρ} (h : g ∈ Symbol.triv (BanachLaurentSeries.reg R ρ)) (a : Pole p I) : BanachLaurentSeries.pp a g = 0 :=
  (iSup_le fun i _ h => h _ (neg_neg_of_pos (a.pos i)) : Symbol.triv (BanachLaurentSeries.reg R ρ) ≤ (BanachLaurentSeries.pp a).ker) h

theorem BanachLaurentSeries.exists_inv {g : BanachLaurentSeries R ρ} (h : ‖1 - g‖ < 1) :
    ∃ k, k * g = 1 ∧ ‖1 - k‖ < 1 ∧ ∀ i, g ∈ reg R ρ i → k ∈ reg R ρ i := by
  have hs := (summable_geometric_of_norm_lt_one h).hasSum
  refine ⟨_, by simpa using geom_series_mul_neg _ h, ?_, fun i hi =>
    (isClosed_reg i).mem_of_tendsto hs (.of_forall fun _ => sum_mem fun _ _ => pow_mem (sub_mem (one_mem _) hi) _)⟩
  rw [hs.summable.tsum_eq_zero_add, pow_zero, sub_add_cancel_left, norm_neg]
  exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun n : ℕ =>
    (norm_pow_le' _ n.succ_pos).trans (pow_le_of_le_one (norm_nonneg _) h.le n.succ_ne_zero)).trans_lt h

theorem BanachLaurentSeries.exists_map (hρ : ∀ i, 0 < ρ i) (φ : R →+* R') {s : ℝ} (hs : 0 < s) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖ ^ s)
    (e : ∀ i, ρ' i = ρ i ^ s) :
    ∃ Φ : BanachLaurentSeries R ρ →+* BanachLaurentSeries R' ρ', (∀ g, ‖Φ g‖ ≤ ‖g‖ ^ s) ∧ ∀ a g, coeff a (Φ g) = φ (coeff a g) := by
  obtain rfl := funext e
  have b (r a) : ‖φ r‖ * radiusWeight (fun i => ρ i ^ s) a ≤ (‖r‖ * radiusWeight ρ a) ^ s := by
    rw [Real.mul_rpow (norm_nonneg _) (radiusWeight_pos _ _).le, ← HolomorphicLaurentSeries.wgt_rpow_eq_rpow hρ]
    exact mul_le_mul_of_nonneg_right (hφ r) (radiusWeight_pos _ _).le
  have c : Continuous φ := continuous_of_continuousAt_zero φ (by
    rw [ContinuousAt, map_zero]; exact squeeze_zero_norm hφ (tendsto_norm_zero.rpow_const_nhds_zero hs))
  have (g : BanachLaurentSeries R ρ) : ∃ k : BanachLaurentSeries R' fun i => ρ i ^ s, ∀ a, coeff a k = φ (coeff a g) := by
    obtain ⟨k, hk⟩ := summable_single (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (radiusWeight_pos _ _).le) (fun a => b (coeff a g) a)
      ((tendsto_coeff g).rpow_const_nhds_zero hs))
    exact ⟨k, fun a => by simpa using (hk.map (coeff a) (continuous_coeff a)).tsum_eq.symm⟩
  choose Φ h using this
  refine ⟨.mk' ⟨⟨Φ, ext fun a => ?_⟩, fun f g => ext fun a => ?_⟩ fun f g => ext fun a => by simp [h], fun g => norm_le_iff.2 fun a => ?_, fun a g => h g a⟩
  · rw [h, ← single_one, ← single_one, coeff_single, coeff_single]; simp
  · exact (h _ _).trans (((hasSum_coeff_mul f g a).map φ c).unique (by simpa [h, comp_def] using hasSum_coeff_mul (Φ f) (Φ g) a))
  · change ‖coeff a (Φ g)‖ * _ ≤ _
    rw [h]; exact (b _ _).trans (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (radiusWeight_pos _ _).le) (coeff_le g a) hs.le)

namespace IsRad
variable (h : IsRad ρ)
include h

variable (D) in
theorem exists_ofFun : ∃ Φ : D.hol →+* BanachLaurentSeries ℂ_[p] ρ, ∀ f, Φ f = ofFun D ρ f := (HolomorphicLaurentSeries.good_id D h).hom
theorem coeff_ofFun (hf : f ∈ D.hol) (b) : BanachLaurentSeries.coeff b (ofFun D ρ f) = extend rat (D.coeff f) 0 b := (HolomorphicLaurentSeries.good_id D h).coeff hf b
theorem ofFun_const (c : ℂ_[p]) : ofFun D ρ (fun _ => c) = BanachLaurentSeries.const ρ c := (HolomorphicLaurentSeries.good_id D h).const c
theorem ofFun_mon (a : I → PInvertedNaturals p) : ofFun D ρ (D.mon a) = BanachLaurentSeries.single ρ (rat a) 1 := (HolomorphicLaurentSeries.good_id D h).mon a
theorem ofFun_mem (hf : f ∈ D.hol) (i : I) : ofFun D ρ f ∈ BanachLaurentSeries.reg ℂ_[p] ρ i := (HolomorphicLaurentSeries.good_id D h).mem hf i
theorem norm_ofFun_le_iff (hf : f ∈ D.hol) {B : ℝ} : ‖ofFun D ρ f‖ ≤ B ↔ ∀ x ∈ box D ρ, ‖f x‖ ≤ B := by
  have S := Disc.isSeries_coeff hf
  refine ((HolomorphicLaurentSeries.good_id D h).norm_le hf).trans ⟨fun H x hx => ?_, fun H a => ?_⟩
  · refine Ser.hasSum_norm_le (S.sum x) ((mul_nonneg (norm_nonneg _) (radiusWeight_pos _ _).le).trans (H 0)) fun a => le_trans ?_ (H a)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (HolomorphicLaurentSeries.mon_le h hx a) (norm_nonneg _)
  have cauchy {x} (hx : x ∈ box D ρ) : ‖D.coeff f a * D.mon a x‖ ≤ B := by
    obtain ⟨g, hg⟩ := D.exists_isSeries (c := fun a => D.coeff f a * D.mon a x) fun r r0 r1 =>
      squeeze_zero (fun _ => by positivity) (fun a => by
        rw [norm_mul]; gcongr; exact mul_le_of_le_one_right (norm_nonneg _) ((HolomorphicLaurentSeries.mon_le h hx a).trans (HolomorphicLaurentSeries.le_one h a))) (S.conv r r0 r1)
    have := (Disc.norm_le_iff (ε := B) (hg.mem fun _ => trivial)).1 fun y => by
      have b (i) : ‖(D.T x i * D.T y i) 1‖ ≤ ρ i := by
        rw [AddChar.mul_apply, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (D.lt y i).le).trans (hx i)
      obtain ⟨z, hz⟩ := D.surj _ fun i => (b i).trans_lt (h.lt i)
      rw [(hg.sum y).unique (by simpa [Disc.mon, hz, Finset.prod_mul_distrib, mul_assoc] using S.sum z : HasSum _ (f z))]
      exact H z fun i => by rw [hz]; exact b i
    rw [hg.coeff_eq] at this; exact this a
  suffices ‖D.coeff f a‖ * radiusWeight ρ (rat a) * 1 ^ C.Rec.deg a ≤ B by simpa using this
  refine Ser.le_of_lt_rho one_pos fun r r0 r1 => ?_
  choose z z0 z1 using fun i => Ser.exists_norm_btwn p (mul_pos (h.pos i) r0) (mul_lt_of_lt_one_right (h.pos i) r1)
  choose t ht using fun i => Ser.exists_addChar one_ne_zero (z i)
  obtain rfl := funext ht
  obtain ⟨x, rfl⟩ := D.surj t fun i => (z1 i).trans (h.lt i)
  refine le_trans ?_ (cauchy (x := x) fun i => (z1 i).le)
  rw [norm_mul, mul_assoc, radiusWeight_eq_prod _ h.pos, C.Rec.deg, Real.rpow_sum_of_pos r0, ← Finset.prod_mul_distrib, Disc.mon, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by have := h.pos i; positivity) fun i _ => ?_) (norm_nonneg _)
  rw [norm_addChar, rat, ← Real.mul_rpow (h.pos i).le r0.le]
  exact Real.rpow_le_rpow (mul_pos (h.pos i) r0).le (z0 i).le (Ser.exponent_nonneg₂ _)

variable {j : Z2 p →+* R} (hj : ∀ z, ‖j z‖ ≤ 1) (hp : ‖(p : R)‖ < 1)
include hj hp

variable (D) in
theorem exists_ofInt : ∃ Φ : D.holIn (W2 p) →+* BanachLaurentSeries R ρ, ∀ f, Φ f = ofInt D ρ j f := (HolomorphicLaurentSeries.good_int D h hj hp).hom
theorem coeff_ofInt (hf : f ∈ D.holIn (W2 p)) (b) :
    BanachLaurentSeries.coeff b (ofInt D ρ j f) = j (invFun inc (extend rat (D.coeff f) 0 b)) := (HolomorphicLaurentSeries.good_int D h hj hp).coeff hf b
theorem ofInt_const (c : Z2 p) : ofInt D ρ j (fun _ => inc c) = BanachLaurentSeries.const ρ (j c) :=
  ((HolomorphicLaurentSeries.good_int D h hj hp).const _).trans (by rw [HolomorphicLaurentSeries.inv_inc])
theorem ofInt_mon (a : I → PInvertedNaturals p) : ofInt D ρ j (D.mon a) = BanachLaurentSeries.single ρ (rat a) 1 := (HolomorphicLaurentSeries.good_int D h hj hp).mon a
theorem ofInt_mem (hf : f ∈ D.holIn (W2 p)) (i : I) : ofInt D ρ j f ∈ BanachLaurentSeries.reg R ρ i := (HolomorphicLaurentSeries.good_int D h hj hp).mem hf i
theorem norm_ofInt_le_one (hf : f ∈ D.holIn (W2 p)) : ‖ofInt D ρ j f‖ ≤ 1 :=
  ((HolomorphicLaurentSeries.good_int D h hj hp).norm_le hf).2 fun a => mul_le_one₀ (hj _) (radiusWeight_pos _ _).le (HolomorphicLaurentSeries.le_one h a)
theorem norm_ofInt_le (hf : f ∈ D.holIn (W2 p)) {B : ℝ} (hB : 0 < B)
    (e : ∀ s : ℝ, 0 < s → ∀ x ∈ box D fun i => ρ i ^ s, ‖f x‖ ≤ max (p : ℝ)⁻¹ (B ^ s)) :
    ‖ofInt D ρ j f‖ ≤ max ‖(p : R)‖ B := by
  have G := HolomorphicLaurentSeries.good_int D h hj hp
  refine (G.norm_le hf).2 fun a => ?_
  obtain ⟨z, hz⟩ := HolomorphicLaurentSeries.onto (Disc.coeff_mem G.closed hf a)
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← hz, HolomorphicLaurentSeries.inv_inc]
  by_cases l : ‖inc z‖ ≤ (p : ℝ)⁻¹
  · exact le_max_of_le_left ((mul_le_of_le_one_right (norm_nonneg _) (HolomorphicLaurentSeries.le_one h a)).trans (by simpa using HolomorphicLaurentSeries.small hj (n := 1) (by simpa using l)))
  have z1 : 1 ≤ ‖inc z‖ := by
    rw [HolomorphicLaurentSeries.norm_inc] at l ⊢
    obtain ⟨n, hn : ‖z.1‖ = _⟩ := Q2.exists_norm (k := ⟨z.1, z.2.1⟩) fun e => l (by rw [show z.1 = 0 from congrArg Subtype.val e]; simp)
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ p1] at l
    exact hn ▸ one_le_zpow₀ p1.le (by omega)
  have w0 := radiusWeight_pos ρ (rat a)
  obtain ⟨s, s0, hs⟩ := ((Real.continuousAt_const_rpow (b := 0) w0.ne').eventually (lt_mem_nhds (a := (p : ℝ)⁻¹)
    (by simpa using inv_lt_one_of_one_lt₀ p1))).exists_gt
  have h' : IsRad fun i => ρ i ^ s := ⟨fun i => Real.rpow_pos_of_pos (h.pos i) _, fun i => Real.rpow_lt_one (h.pos i).le (h.lt i) s0⟩
  have := ((HolomorphicLaurentSeries.good_id D h').norm_le (Disc.mem_hol hf)).1 ((h'.norm_ofFun_le_iff (Disc.mem_hol hf)).2 (e s s0)) a
  rw [← hz, HolomorphicLaurentSeries.wgt_rpow_eq_rpow h.pos] at this
  exact le_max_of_le_right ((mul_le_of_le_one_left w0.le (hj _)).trans ((Real.rpow_le_rpow_iff w0.le hB.le s0).1
    ((le_max_iff.1 ((le_mul_of_one_le_left (by positivity) z1).trans this)).resolve_left hs.not_ge)))

end IsRad

end ArtinSoluble.L.Vec
