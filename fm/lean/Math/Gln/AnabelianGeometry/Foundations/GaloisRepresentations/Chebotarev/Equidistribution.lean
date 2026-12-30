import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.ClassSumScalar
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.ChebotarevDensity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter ChebotarevClassSumScalar
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
def fr (n : ℕ) (z : A →ₐ[ka] kb) : FractionFieldGaloisGroup A := if h : ∃ g, Frb z n g then h.choose else 1
variable (ka kb) in
def pq (a : A) (n : ℕ) : Finset (A →ₐ[ka] kb) := if h : (RationalPointsOfBasicOpen ka kb a n).Finite then h.toFinset else ∅
variable (N : Subgroup (FractionFieldGaloisGroup A)) [N.Normal] [Fintype (FractionFieldGaloisGroup A ⧸ N)] (a : A) (c d : ℕ)
variable (ka kb) in
def IsFrobeniusEquidistributed (φ : FractionFieldGaloisGroup A → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g, Deg ka g n →
  ‖∑ z ∈ pq ka kb a n, φ (fr n z)⁻¹ - c * ((Nat.card ka : ℂ) ^ n) ^ d * ((Fintype.card (GeometricImageInQuotient N) : ℂ)⁻¹ * ∑ s : GeometricImageInQuotient N, φ (s.1.out * g⁻¹))‖ ≤ ε * ((Nat.card ka : ℝ) ^ n) ^ d
variable {N a c d}
theorem IsFrobeniusEquidistributed.comb {φ ψ : FractionFieldGaloisGroup A → ℂ} (h : IsFrobeniusEquidistributed ka kb N a c d φ) (h' : IsFrobeniusEquidistributed ka kb N a c d ψ) (t : ℂ) : IsFrobeniusEquidistributed ka kb N a c d fun x => φ x + t * ψ x := fun ε e => by
  filter_upwards [h (ε / (1 + ‖t‖)) (by positivity), h' (ε / (1 + ‖t‖)) (by positivity)] with n a b g hg
  have := (norm_add_le _ _).trans (add_le_add (a g hg) ((norm_mul_le t _).trans (mul_le_mul_of_nonneg_left (b g hg) (norm_nonneg t))))
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; ring
  · field_simp
variable (hb : Base ka kb l) (hN : Nice ka A a) (hd : Algebra.trdeg ka A = d)
include hb hN
theorem frobenius_choice_spec {n z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : Frb z n (fr n z) := by
  rw [fr, dif_pos (exists_frb_of_mem_PQ pts_holds hb hN hz)]; exact (exists_frb_of_mem_PQ pts_holds hb hN hz).choose_spec
include hd
theorem pq_eq_PQ_of_one_le {n} (hn : 1 ≤ n) : pq ka kb a n = RationalPointsOfBasicOpen ka kb a n := by
  have := hN.2.1
  rw [pq, dif_pos ((exists_ncard_rational_points_le pts_holds hb hd).choose_spec n hn _ fun z hz => hz.2).1]; simp
variable (hM : Mean) (hr : ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z 0 g → g ∈ N) (c1 : 1 ≤ c) (hc : ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) (io : PadicAlgCl l →+* ℂ)
include hM hr c1 hc
theorem tr {X : LadicGaloisSystem l A} (h : IsTrivialOnNormalSubgroup N X) : IsFrobeniusEquidistributed ka kb N a c d fun x => io (M X x).trace := fun ε e => by
  have hu : X.Unr kb ka a := fun z hz g hg => M_one.2 (h g (hr z hz g hg))
  obtain ⟨c', r, U, C, de, a1, a2, a3, a4, a5, a6⟩ := hM ka kb l A a d X io hb hN hd hu (h.pu a io)
  obtain rfl : c = c' := Nat.dvd_antisymm ((hc _ a1).2 ((a2 _ a1).1 dvd_rfl)) ((a2 _ c1).2 ((hc _ c1).1 dvd_rfl))
  have bs := rowBasis_iff_linearIndependent_and_span_eq.2 ⟨a4, a5⟩
  obtain ⟨U', hU⟩ := bs.1
  have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast q2 hb
  have t := ((tendsto_rpow_neg_atTop a3).comp (tendsto_pow_atTop_atTop_of_one_lt hq)).const_mul C
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const e, eventually_ge_atTop 1] with n h1 hn g hg
  have e1 : U * M X g⁻¹ * U' * U = U * M X g⁻¹ := matrix_ext_vecMul fun v => by
    obtain ⟨y, hy⟩ := (bs.2 _).1 (st_cofix_of_nl nl_ge g⁻¹ trivial _ ((bs.2 _).2 ⟨v, rfl⟩))
    rw [← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, ← hy, vecMul_vecMul y, hU, vecMul_one]
  have := (a6 n g _ hn hg e1).2
  rw [← bs.tr e1, show trC _ _ = _ from h.ct g⁻¹, ← pq_eq_PQ_of_one_le hb hN hd hn, finsum_mem_coe_finset, Finset.sum_congr rfl fun z hz => by
    have hz := (pq_eq_PQ_of_one_le hb hN hd hn).le hz
    exact congrArg io (tr_eq pts_holds hb hN hu hz.1 (frobenius_choice_spec hb hN hz)), sub_eq_neg_add (d : ℝ), Real.rpow_add (by positivity), Real.rpow_natCast, ← mul_assoc C] at this
  refine le_trans (by simpa using this) (mul_le_mul_of_nonneg_right h1 (by positivity))
theorem cl (g) (X : LadicGaloisSystem l A) : IsTrivialOnNormalSubgroup N X → IsFrobeniusEquidistributed ka kb N a c d fun x => io (∑ γ : FractionFieldGaloisGroup A ⧸ N, (M X (x * (γ.out * g * γ.out⁻¹))).trace) := by
  refine ind (H := ∅) (fun X => IsTrivialOnNormalSubgroup N X → IsFrobeniusEquidistributed ka kb N a c d fun x => io (∑ γ : FractionFieldGaloisGroup A ⧸ N, (M X (x * (γ.out * g * γ.out⁻¹))).trace)) (fun Z h _ ε e => ?_) (fun Z S Q x hQ ih h => ?_) X (ss0 X)
  · have : IsEmpty (Fin Z.d) := h ▸ inferInstance
    exact .of_forall fun n g _ => by simp; positivity
  · have hq : IsTrivialOnNormalSubgroup N Q := fun g hg => x.kq g (h g hg)
    obtain ⟨t, ht⟩ := hq.sc hQ g
    simpa only [x.tr, Finset.sum_add_distrib, ht, map_add, map_mul io] using (ih fun g hg => x.ks g (h g hg)).comb (tr hb hN hd hM hr c1 hc io hq) (io t)
omit hb hN hd hr c1 hc
theorem _root_.PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.chebotarev_equidistribution : ChebotarevPositiveProportion := by
  intro ka kb _ _ _ l _ A _ _ _ a d U hb hN hd hU
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  have hO := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
  have hle := U.normalCore_le
  have := U.normalCore_normal
  generalize U.normalCore = N at *
  have := N.quotient_finite_of_isOpen hO
  have := Fintype.ofFinite (FractionFieldGaloisGroup A ⧸ N)
  obtain ⟨b, b0, hr⟩ := ram (ka := ka) (kb := kb) N hO
  have hN' := nice_dvd hN (dvd_mul_right a b) (mul_ne_zero hN.1 b0)
  obtain ⟨c, -, -, -, -, c1, hc, -⟩ := hM ka kb l A a d _ io hb hN hd (unr_one a) (IsTrivialOnNormalSubgroup.pu (N := N) (fun _ _ => rfl) a io)
  obtain ⟨X, x1, x2⟩ := reg l N hO
  obtain ⟨n₀, H⟩ := eventually_atTop.1 ((eventually_all.2 fun s : FractionFieldGaloisGroup A ⧸ N => cl hb hN' hd hM (fun z hz => hr z fun e => hz (by simp [e])) c1 hc io s.out X x1 (1 / 2) one_half_pos).and (eventually_ge_atTop 1))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Fintype.card (FractionFieldGaloisGroup A ⧸ N) := ⟨_, rfl⟩
  have K0 : 0 < K := hK ▸ Nat.cast_pos.2 Fintype.card_pos
  refine ⟨n₀, 1 / 2 / (K * K), by positivity, fun n g hn hg => ?_⟩
  replace H := H n hn
  obtain ⟨H, hn⟩ := H
  replace H := H g g hg
  let φ : FractionFieldGaloisGroup A → ℝ := fun x => ∑ γ : FractionFieldGaloisGroup A ⧸ N, if x * (γ.out * (g : FractionFieldGaloisGroup A ⧸ N).out * γ.out⁻¹) ∈ N then K else 0
  have e : ∀ x, io (∑ γ : FractionFieldGaloisGroup A ⧸ N, (M X (x * (γ.out * (g : FractionFieldGaloisGroup A ⧸ N).out * γ.out⁻¹))).trace) = φ x := fun x => by
    simp only [x2, φ, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [hK]
  simp only [e] at H
  replace H : |∑ z ∈ pq ka kb (a * b) n, φ (fr n z)⁻¹ - c * ((Nat.card ka : ℝ) ^ n) ^ d * ((Fintype.card (GeometricImageInQuotient N) : ℝ)⁻¹ * ∑ s : GeometricImageInQuotient N, φ (s.1.out * g⁻¹))| ≤ 1 / 2 * ((Nat.card ka : ℝ) ^ n) ^ d := by
    refine le_trans (le_of_eq ?_) H; rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have p0 : ∀ P : Prop, 0 ≤ if P then K else 0 := fun P => by split_ifs <;> positivity
  have h1 : 1 ≤ (Fintype.card (GeometricImageInQuotient N) : ℝ)⁻¹ * ∑ s : GeometricImageInQuotient N, φ (s.1.out * g⁻¹) := by
    rw [one_le_inv_mul₀ (Nat.cast_pos.2 Fintype.card_pos)]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => p0 _) (Finset.mem_univ 1))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => p0 _) (Finset.mem_univ 1))
    rw [if_pos ((QuotientGroup.eq_one_iff _).1 (by simp)), hK]
    exact_mod_cast Fintype.card_subtype_le _
  have := hN.2.1
  have hf := ((exists_ncard_rational_points_le pts_holds hb hd).choose_spec n hn {z ∈ RationalPointsOfBasicOpen ka kb a n | ∃ g', Frb z n g' ∧ g⁻¹ * g' ∈ U} fun z hz => hz.1.2).1
  have h2 : ∑ z ∈ pq ka kb (a * b) n, φ (fr n z)⁻¹ ≤ hf.toFinset.card * (K * K) := by
    rw [← nsmul_eq_mul]
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => Finset.sum_nonneg fun _ _ => p0 _).trans (Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_)
    · obtain ⟨hz, h⟩ := Finset.mem_filter.1 hz
      have hz := (pq_eq_PQ_of_one_le hb hN' hd hn).le hz
      obtain ⟨γ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h := QuotientGroup.eq.2 (ite_ne_right_iff.1 h).1
      exact hf.mem_toFinset.2 ⟨⟨fun e => hz.1 (by simp [e]), hz.2⟩, _, frb_conj₂ (frobenius_choice_spec hb hN' hz) γ.out, hle (QuotientGroup.eq.1 (by simp [h, mul_assoc]))⟩
    · refine (Finset.sum_le_card_nsmul _ _ K fun _ _ => by split_ifs <;> simp [K0.le]).trans (by simp [hK])
  rw [Set.ncard_eq_toFinset_card _ hf, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : (1 : ℝ) ≤ c := by exact_mod_cast c1
  have h4 := mul_le_mul (le_mul_of_one_le_left (b := ((Nat.card ka : ℝ) ^ n) ^ d) (by positivity) h3) h1 zero_le_one (by positivity)
  linarith [(abs_le.1 H).1]
end PadicSections.G.FunctionFieldLanglands.GenericPurity.ChebotarevDensity
