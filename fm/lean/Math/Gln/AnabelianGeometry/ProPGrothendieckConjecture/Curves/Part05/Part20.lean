import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial Filter
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x y : F} {W V : ValuationSubring F}

theorem exists_inv_pow_mul_mem_dsB_inv (y0 : y ≠ 0) (hy : y ∈ L) {b : F} (hb : b ∈ dsB L y) : ∃ m : ℕ, y⁻¹ ^ m * b ∈ dsB L y⁻¹ := by
  let R : Subring F :=
    { carrier := {r | ∃ m : ℕ, y⁻¹ ^ m * r ∈ integralPolynomialRing p y⁻¹}
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hm hn⟩
      one_mem' := ⟨0, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨m, hm⟩ => ⟨m, by rw [mul_neg]; exact neg_mem hm⟩
      add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by
        convert add_mem (mul_mem (pow_mem self_mem_integralPolynomialRing n) hm) (mul_mem (pow_mem self_mem_integralPolynomialRing m) hn) using 1; ring⟩ }
  obtain ⟨f, hf, e⟩ := hb.2
  have r1 : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ R := fun c hc => ⟨0, by rw [pow_zero, one_mul]; exact algebraMap_mem_integralPolynomialRing ⟨c, hc⟩⟩
  have r2 : y ∈ R := ⟨1, by simp [y0]⟩
  choose m hm using fun i => mem_of_mem_integralPolynomialRing R r1 r2 (f.coeff i).2
  let n := f.support.sup m
  obtain ⟨g, hg⟩ := (mem_lifts (f := algebraMap (integralPolynomialRing p y⁻¹) F) _).1 ((lifts_iff_coeff_lifts (C (y⁻¹ ^ n) * f.map (algebraMap (integralPolynomialRing p y) F))).2 fun i => ⟨⟨(C (y⁻¹ ^ n) * f.map (algebraMap (integralPolynomialRing p y) F)).coeff i, by
    rw [coeff_C_mul, coeff_map]
    by_cases hi : i ∈ f.support
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := m) hi : m i ≤ n)
      rw [show n = _ from hk, pow_add, mul_assoc]
      exact mul_mem (pow_mem self_mem_integralPolynomialRing k) (hm i)
    · simp [notMem_support_iff.1 hi]⟩, rfl⟩)
  have := isIntegral_leadingCoeff_smul g b (by rw [← eval_map_algebraMap, hg, eval_mul, eval_map, e, mul_zero])
  rw [Algebra.smul_def, ← leadingCoeff_map_of_injective Subtype.val_injective, hg, leadingCoeff_mul, leadingCoeff_C, (hf.map _).leadingCoeff, mul_one] at this
  exact ⟨n, mul_mem (pow_mem (inv_mem hy) n) hb.1, this⟩

theorem mem_chartLocalRing_inv (y0 : y ≠ 0) (hy : y ∈ L) (h : y ∈ W) (h' : y⁻¹ ∈ W) {a : F} (ha : a ∈ chartLocalRing L y W) : a ∈ chartLocalRing L y⁻¹ W := by
  obtain ⟨b, h1, h2, h3⟩ := ha
  obtain ⟨m, hm⟩ := exists_inv_pow_mul_mem_dsB_inv y0 hy h1
  obtain ⟨n, hn⟩ := exists_inv_pow_mul_mem_dsB_inv y0 hy h3
  have t := mem_dsB_of_mem_integralPolynomialRing (inv_mem hy) (self_mem_integralPolynomialRing (p := p))
  refine ⟨_, mul_mem (pow_mem t n) hm, by simp [h2, valuation_eq_one_of_inv_mem₅ h h' y0], ?_⟩
  convert mul_mem (pow_mem t m) hn using 1; ring

theorem chartLocalRing_eq_Lr (x0 : x ≠ 0) (hx : x ∈ L) (h : y ∈ W) (e : y = x ∨ y = x⁻¹) : (chartLocalRing L y W : Set F) = ModelLocalRing L x W := by
  refine Set.ext fun a => ⟨fun o => ⟨y, h, e, o⟩, ?_⟩
  rintro ⟨z, hz, rfl | rfl, o⟩ <;> rcases e with rfl | rfl
  exacts [o, mem_chartLocalRing_inv x0 hx hz h o, by simpa using mem_chartLocalRing_inv (inv_ne_zero x0) (inv_mem hx) hz (by simpa using h) o, o]

theorem dsC.pnt (H : dsC v D L y) (pl : IsPlaceTrivialOnConstants (Qb p) V) (γ : unitBallValuationSubring₂ p) (hγ : V.valuation (y - algebraMap _ F γ) < 1) : ∃ W, IsSpecialFibrePoint₂ p v W ∧ y ∈ W ∧ ∀ a ∈ chartLocalRing L y W, a ∈ V := by
  have vl := fun b (hb : b ∈ dsB L y) => exists_valuation_sub_lt_one_of_isIntegral V (fun c _ => algebraMap_mem_of_Pl pl c) γ hγ hb.2
  have ml : ∀ z w a b, a ∈ dsB L y → b ∈ dsB L y → v (z - a) < 1 → v (w - b) < 1 → v (z * w - a * b) < 1 := fun z w a b ha hb h1 h2 => by
    rw [show z * w - a * b = (z - a) * (w - b) + (z - a) * b + (w - b) * a by ring, ← abvValuationSubring_valuation_lt_one_iff H.hv]
    rw [← abvValuationSubring_valuation_lt_one_iff H.hv] at h1
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (valuation_mul_lt_one_of_lt_one_of_mem h1 h2.le) (valuation_mul_lt_one_of_lt_one_of_mem h1 (H.abs_le_one_of_isIntegral_polynomialRing hb.2))) (valuation_mul_lt_one_of_lt_one_of_mem ((abvValuationSubring_valuation_lt_one_iff H.hv _).2 h2) (H.abs_le_one_of_isIntegral_polynomialRing ha.2))
  have ad : ∀ z w a b, v (z - a) < 1 → v (w - b) < 1 → v (z + w - (a + b)) < 1 := fun z w a b h1 h2 => by
    rw [add_sub_add_comm]; exact (H.hv _ _).trans_lt (max_lt h1 h2)
  let A : Subring F :=
    { carrier := {z | ∃ b ∈ dsB L y, v (z - b) < 1}
      mul_mem' := fun ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => ⟨a * b, mul_mem ha hb, ml _ _ _ _ ha hb h1 h2⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨a, ha, h1⟩ => ⟨-a, neg_mem ha, by rwa [neg_sub_neg, v.map_sub]⟩
      add_mem' := fun ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => ⟨a + b, add_mem ha hb, ad _ _ _ _ h1 h2⟩ }
  let I : Ideal A :=
    { carrier := {z | ∃ b ∈ dsB L y, v (z - b) < 1 ∧ ∃ c : Qb p, ‖c‖ < 1 ∧ V.valuation (b - algebraMap _ F c) < 1}
      zero_mem' := ⟨0, zero_mem _, by simp, 0, by simp⟩
      add_mem' := fun ⟨a, ha, h1, c, c1, c2⟩ ⟨b, hb, h2, d, d1, d2⟩ => ⟨a + b, add_mem ha hb, ad _ _ _ _ h1 h2, c + d, (IsUltrametricDist.norm_add_le_max c d).trans_lt (max_lt c1 d1), by
        rw [map_add, add_sub_add_comm]; exact V.valuation.map_add_lt c2 d2⟩
      smul_mem' := fun ⟨z, a, ha, h1⟩ w ⟨b, hb, h2, d, d1, d2⟩ => by
        obtain ⟨c, hc⟩ := vl a ha
        refine ⟨a * b, mul_mem ha hb, ml _ _ _ _ ha hb h1 h2, c * d, by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) d1, ?_⟩
        rw [map_mul, show a * b - algebraMap _ F c.1 * algebraMap _ F d = (b - algebraMap _ F d) * a + (a - algebraMap _ F c.1) * algebraMap _ F d by ring]
        exact V.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem d2 (mem_of_valuation_sub_algebraMap_lt_one pl hc)) (valuation_mul_lt_one_of_lt_one_of_mem hc (algebraMap_mem_of_Pl pl d)) }
  obtain ⟨W, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring I ((Ideal.ne_top_iff_one I).2 fun ⟨b, hb, e, c, c1, c2⟩ => by
    change v (1 - b) < 1 at e
    have m := sub_mem (one_mem _) hb
    by_cases o : 1 - b = 0
    · rw [value_unique_of_Pl pl c2 (d := 1) (by simp [← sub_eq_zero.1 o])] at c1
      simp at c1
    obtain ⟨d, d0, d1, d2⟩ := H.nrm' m.1 o
    obtain ⟨r, hr⟩ := vl _ (H.sat _ m _ d2.le)
    have : c = 1 - r * d := value_unique_of_Pl pl c2 (by
      convert valuation_mul_lt_one_of_lt_one_of_mem hr (neg_mem (algebraMap_mem_of_Pl pl d)) using 2
      have : algebraMap _ F d ≠ 0 := by simpa using d0
      show _ = (_ - algebraMap _ F r.1) * _
      rw [Algebra.smul_def, map_sub, map_mul, map_one, map_inv₀]; field_simp; ring)
    have := ForallProSigmaSurfaceQuotients.l1_sub c1 (y := -(r.1 * d)) (by rw [norm_neg, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right r.2 (norm_nonneg _) (d1 ▸ e))
    simp_all)
  have k : ∀ z b, b ∈ dsB L y → v (z - b) < 1 → ∀ c : Qb p, ‖c‖ < 1 → V.valuation (b - algebraMap _ F c) < 1 → W.valuation z < 1 := fun z b hb e c c1 c2 =>
    W.mem_nonunits_iff.1 (h2 ⟨⟨z, b, hb, e⟩, ⟨b, hb, e, c, c1, c2⟩, rfl⟩)
  have le : ∀ b ∈ dsB L y, b ∈ W := fun b hb => h1 ⟨b, hb, by simp⟩
  have yB := mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (self_mem_integralPolynomialRing (p := p))
  have t1 : v (y - algebraMap _ F γ) = 1 := abv_sub_algebraMap_eq_one H.hv H.hc H.sm.1 γ.1 γ.2
  refine ⟨W, ⟨fun a ha => not_lt.1 fun o => ?_, fun a ha => h1 ⟨0, zero_mem _, by simpa using ha⟩, fun c hc => le _ ((dsB L y).algebraMap_mem ⟨c, hc⟩), (y - algebraMap _ F γ)⁻¹, by simp [t1], ?_⟩,
    le y yB, ?_⟩
  · have := (valuation_lt_one_iff_eq_zero_or_inv_notMem W _).1 (k a⁻¹ 0 (zero_mem _) (by rw [sub_zero, map_inv₀]; exact inv_lt_one_of_one_lt₀ o) 0 (by simp) (by simp))
    rw [inv_inv, inv_eq_zero] at this
    exact this.elim (fun e => by rw [e, map_zero] at o; linarith) (· ha)
  · exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem W _).1 (k _ _ (sub_mem yB (Subalgebra.algebraMap_mem _ γ)) (by simp) 0 (by simp) (by simpa using hγ))).resolve_left fun e => by simp [e] at t1
  · rintro a ⟨b, b1, b2, b3⟩
    obtain ⟨c, hc⟩ := vl _ b3
    obtain ⟨β, hβ⟩ := vl _ b1
    exact mem_of_valuation_sub_algebraMap_lt_one pl (valuation_sub_algebraMap_div_lt_one (fun c _ => algebraMap_mem_of_Pl pl c) hc hβ c.2 ((norm_coe_unitBall_le_one β).eq_of_not_lt fun o => (k b b b1 (by simp) β o hβ).ne b2))

namespace dsW
open PowerSeries
variable (H : dsW v D L y W) (s : chartLocalRing L y W) (hu : IsParameterAt L W s.1) (φ : chartLocalRing L y W →+* PowerSeries (Qb p)) (r : ∀ (c : unitBallValuationSubring₂ p) b, φ (algebraMap _ _ c + s * b) = PowerSeries.C c.1 + PowerSeries.X * φ b)
include H hu
theorem ex (a : chartLocalRing L y W) : ∃ (c : unitBallValuationSubring₂ p) (b : chartLocalRing L y W), a = algebraMap _ _ c + s * b :=
  let ⟨c, b, hb, e⟩ := H.star s.2 hu a.2; ⟨c, ⟨b, hb⟩, Subtype.ext e⟩

theorem ser : ∃ φ : chartLocalRing L y W →+* PowerSeries (Qb p), ∀ (c : unitBallValuationSubring₂ p) b, φ (algebraMap _ _ c + s * b) = PowerSeries.C c.1 + PowerSeries.X * φ b := by
  obtain ⟨V, pl, hV, h⟩ := H.exists_place_containing_chartLocalRing s.2 (H.un1 hu) hu.2.1
  refine exists_ringHom_powerSeries_expansion _ (unitBallValuationSubring₂ p).subtype s (H.ex s hu) fun c b e => ?_
  have e' : algebraMap _ F c.1 + s * b = 0 := congrArg Subtype.val e
  have : c = 0 := Subtype.ext (value_unique_of_Pl pl (a := 0) (by rw [← e', add_sub_cancel_left]; exact valuation_mul_lt_one_of_lt_one_of_mem h (hV _ b.2)) (by simp))
  rw [this, map_zero, zero_add, mul_eq_zero] at e
  exact ⟨this, e.resolve_left fun o => by simpa [o] using H.un1 hu⟩

include r
theorem co1 (n : ℕ) (a : chartLocalRing L y W) : ‖coeff n (φ a)‖ ≤ 1 := by
  induction n generalizing a with
  | zero => obtain ⟨c, b, rfl⟩ := H.ex s hu a; simpa [r] using norm_coe_unitBall_le_one c
  | succ n ih => obtain ⟨c, b, rfl⟩ := H.ex s hu a; rw [r]; simpa [coeff_succ_X_mul, PowerSeries.coeff_C] using ih b

theorem isGreatest_norm_coeff_chartLocalRing (a : chartLocalRing L y W) : IsGreatest (Set.range fun n => ‖coeff n (φ a)‖) (v a) := by
  have k : ∀ (n : ℕ) (a : chartLocalRing L y W), v a = 1 → W.valuation s ^ n ≤ W.valuation a → ∃ m, ‖coeff m (φ a)‖ = 1 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a a1 hn
      obtain ⟨c, b, e⟩ := H.ex s hu a
      rcases (norm_coe_unitBall_le_one c).eq_or_lt with o | o
      · exact ⟨0, by rw [e, r]; simpa using o⟩
      have e' : a.1 - algebraMap _ F c.1 = s * b := sub_eq_iff_eq_add'.2 (congrArg Subtype.val e)
      rw [← H.cs o a1, e'] at hn
      rcases n with _ | n
      · exact absurd (valuation_mul_lt_one_of_lt_one_of_mem hu.2.1 (H.mem_valuationSubring_of_mem_localRing b.2)) (not_lt.2 (by rwa [pow_zero] at hn))
      rw [map_mul, pow_succ', mul_le_mul_iff_right₀ (H.w0 hu)] at hn
      obtain ⟨m, hm⟩ := ih n n.lt_succ_self b ((H.v1 b.2).eq_of_not_lt fun l => (valuation_lt_valuation_of_abv_lt_one H.pt l (t := s ^ n) (by rw [map_pow, H.un1 hu, one_pow])).not_ge (by rwa [map_pow])) hn
      exact ⟨m + 1, by rw [e, r]; simpa [coeff_succ_X_mul, PowerSeries.coeff_C] using hm⟩
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨d, d0, d1, d2⟩ := H.nrm' (mem_field_of_mem_chartLocalRing a.2) (by simpa using a0)
  let b : chartLocalRing L y W := ⟨_, H.sa a.2 _ d2.le⟩
  have e : φ a = PowerSeries.C d * φ b := by
    have := r ⟨d, mem_unitBallValuationSubring_iff.2 (d1 ▸ H.v1 a.2)⟩ 0
    rw [mul_zero, add_zero, map_zero, mul_zero, add_zero] at this
    rw [← this, ← map_mul]
    exact congrArg φ (Subtype.ext ((smul_inv_smul₀ d0 a.1).symm.trans (Algebra.smul_def _ _)))
  obtain ⟨n, hn⟩ := H.ord s.2 hu b.2 d2
  obtain ⟨m, hm⟩ := k n b d2 hn
  simp only [e, PowerSeries.coeff_C_mul, norm_mul, d1]
  exact ⟨⟨m, by simp only [hm, mul_one]⟩, by rintro _ ⟨n, rfl⟩; exact mul_le_of_le_one_right (norm_nonneg _) (H.co1 s hu φ r n b)⟩

theorem der (n : ℕ) (a : chartLocalRing L y W) : coeff n (φ ⟨_, (H.dv s.2 hu).2 a a.2⟩) = coeff (n + 1) (φ a) * (n + 1) := by
  have k : ∀ (c : unitBallValuationSubring₂ p) (b : chartLocalRing L y W), φ ⟨_, (H.dv s.2 hu).2 _ (algebraMap _ _ c + s * b).2⟩ = φ b + PowerSeries.X * φ ⟨_, (H.dv s.2 hu).2 b b.2⟩ := fun c b => by
    have := r 0 1
    rw [map_zero, zero_add, mul_one, map_one, mul_one, ZeroMemClass.coe_zero, map_zero, zero_add] at this
    rw [← this, ← map_mul, ← map_add]
    refine congrArg φ (Subtype.ext ?_)
    show _ * D (algebraMap _ F c.1 + s * b) = b + s * (_ * _)
    have := (H.dv s.2 hu).1
    rw [map_add, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_eq_mul]; field_simp; ring
  induction n generalizing a with
  | zero => obtain ⟨c, b, rfl⟩ := H.ex s hu a; rw [k, r, map_add, map_add, coeff_succ_X_mul]; simp
  | succ n ih => obtain ⟨c, b, rfl⟩ := H.ex s hu a; rw [k, r, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]; simp; ring

theorem finiteDimensional_adjoin_coeff (a : chartLocalRing L y W) : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a))) := by
  obtain ⟨G, g1, g2, g3⟩ := H.gen
  have g4 : ∀ z : chartLocalRing L y W, ∃ T ⊆ Set.range (algebraMap (unitBallValuationSubring₂ p) F), T.Finite ∧ ∃ w ∈ Subring.closure (T ∪ G), W.valuation w = 1 ∧ z * w ∈ Subring.closure (T ∪ G) := fun z => by
    obtain ⟨w, w1, w2, w3⟩ := g3 z z.2
    obtain ⟨T, t1, t2, t3⟩ := exists_finite_subset_mem_subring_closure_union _ _ (Algebra.mem_adjoin_iff.1 w1)
    obtain ⟨U, u1, u2, u3⟩ := exists_finite_subset_mem_subring_closure_union _ _ (Algebra.mem_adjoin_iff.1 w3)
    exact ⟨T ∪ U, Set.union_subset t1 u1, t2.union u2, w, Subring.closure_mono (Set.union_subset_union_left _ Set.subset_union_left) t3, w2,
      Subring.closure_mono (Set.union_subset_union_left _ Set.subset_union_right) u3⟩
  choose T t1 t2 t3 using g4
  have := g1.to_subtype
  let U := T a ∪ ⋃ g : G, T ⟨_, (H.dv s.2 hu).2 g (g2 g.2)⟩
  have u1 : U ⊆ Set.range (algebraMap (unitBallValuationSubring₂ p) F) := Set.union_subset (t1 _) (Set.iUnion_subset fun _ => t1 _)
  have u2 : (U ∪ G).Finite := ((t2 _).union (Set.finite_iUnion fun _ => t2 _)).union g1
  let S := Subring.closure (U ∪ G)
  let E : Subring F :=
    { carrier := {a | ∃ b ∈ S, W.valuation b = 1 ∧ a * b ∈ S}
      mul_mem' := fun ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], mul_mul_mul_comm _ b _ c ▸ mul_mem h3 k3⟩
      add_mem' := fun {s t} ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], by
        convert add_mem (mul_mem h3 k1) (mul_mem k3 h1) using 1; ring⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      zero_mem' := ⟨1, one_mem _, by simp⟩
      neg_mem' := fun ⟨b, h1, h2, h3⟩ => ⟨b, h1, h2, by rw [neg_mul]; exact neg_mem h3⟩ }
  have tE : ∀ z, T z ⊆ U → z.1 ∈ E := fun z h =>
    let ⟨w, w1, w2, w3⟩ := t3 z; have m := Subring.closure_mono (Set.union_subset_union_left G h); ⟨w, m w1, w2, m w3⟩
  let Z := (fun z : chartLocalRing L y W => constantCoeff (φ z)) '' (Subtype.val ⁻¹' (U ∪ G))
  have : Finite Z := ((u2.preimage Subtype.val_injective.injOn).image _).to_subtype
  have := finiteDimensional_adjoin (K := ℚ_[p]) (S := Z) fun z _ => Algebra.IsIntegral.isIntegral z
  have le : S ≤ ((adjoin ℚ_[p] Z).toSubring.comap (constantCoeff.comp φ)).map (chartLocalRing L y W).val.toRingHom := Subring.closure_le.2 fun g hg =>
    ⟨⟨g, hg.elim (fun o => let ⟨c, e⟩ := u1 o; e ▸ Subalgebra.algebraMap_mem _ c) (g2 ·)⟩, subset_adjoin _ _ ⟨_, hg, rfl⟩, rfl⟩
  have k : ∀ n (z : chartLocalRing L y W), z.1 ∈ E → coeff n (φ z) ∈ adjoin ℚ_[p] Z := fun n => by
    induction n with
    | zero =>
      rintro z ⟨_, w1, w2, w3⟩
      obtain ⟨w, q1, rfl⟩ := le w1
      obtain ⟨u, q2, e⟩ := le w3
      obtain rfl : u = z * w := Subtype.ext e
      have w0 : (constantCoeff.comp φ) w ≠ 0 := ((IsUnit.of_mul_eq_one (a := w) ⟨_, inv_mem_chartLocalRing w.2 w2⟩ (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_valuation_eq_one₂ w2)))).map _).ne_zero
      have : (constantCoeff.comp φ) (z * w) / (constantCoeff.comp φ) w ∈ adjoin ℚ_[p] Z := div_mem q2 q1
      rw [map_mul, mul_div_cancel_right₀ _ w0] at this
      simpa using this
    | succ n ih =>
      intro z hz
      obtain ⟨w, w1, w2, w3⟩ := id hz
      have := ih ⟨_, (H.dv s.2 hu).2 z z.2⟩ (mul_derivation_mem_of_mul_mem_closure E (U ∪ G) _ (fun g hg => ⟨1, one_mem _, map_one _, by rw [mul_one]; exact Subring.subset_closure hg⟩) (by
        rintro g (o | o)
        · obtain ⟨c, rfl⟩ := u1 o
          exact (congrArg _ (D.map_algebraMap c.1)).trans (mul_zero _) ▸ zero_mem _
        · exact tE ⟨_, (H.dv s.2 hu).2 g (g2 o)⟩ (fun t ht => .inr (Set.mem_iUnion.2 ⟨⟨g, o⟩, ht⟩))) hz w1 (ne_zero_of_valuation_eq_one₂ w2)
        ⟨w, w1, w2, by rw [inv_mul_cancel₀ (ne_zero_of_valuation_eq_one₂ w2)]; exact one_mem _⟩ w3)
      rw [H.der s hu φ r] at this
      have := div_mem this (_root_.natCast_mem _ (n + 1))
      rwa [Nat.cast_succ, mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero n)] at this
  exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (by rintro _ ⟨n, rfl⟩; exact k n a (tE a Set.subset_union_left)) : _ ≤ adjoin ℚ_[p] Z)).toLinearMap (RingHom.injective _)

theorem hsum (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) {c : Qb p} (hc : V.valuation (s - algebraMap _ F c) < 1) (a : chartLocalRing L y W) {b : Qb p} (hb : V.valuation (a - algebraMap _ F b) < 1) :
    HasSum (fun n => coeff n (φ a) * c ^ n) b := by
  have c1 := (H.loc pl hV s.2 hc).2 hu.2.1
  have k : ∀ n (a : chartLocalRing L y W) (b : Qb p), V.valuation (a - algebraMap _ F b) < 1 → ‖∑ j ∈ Finset.range n, coeff j (φ a) * c ^ j - b‖ ≤ ‖c‖ ^ n := fun n => by
    induction n with
    | zero => intro a b h; simpa using (H.loc pl hV a.2 h).1
    | succ n ih =>
      intro a b h
      obtain ⟨d, z, rfl⟩ := H.ex s hu a
      obtain ⟨e, he⟩ := H.sz pl hV z.2
      obtain rfl : b = d + c * e := value_unique_of_Pl pl h (by
        convert V.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem hc (hV _ z.2)) (valuation_mul_lt_one_of_lt_one_of_mem he (algebraMap_mem_of_Pl pl c)) using 2
        show algebraMap _ F d.1 + s * z - _ = _
        rw [map_add, map_mul]; ring)
      refine le_of_eq_of_le (congrArg norm (?_ : _ = (∑ j ∈ Finset.range n, coeff j (φ z) * c ^ j - e) * c)) (by
        rw [norm_mul, pow_succ]; exact mul_le_mul_of_nonneg_right (ih z e he) (norm_nonneg _))
      rw [r, Finset.sum_range_succ', sub_mul, Finset.sum_mul]
      simp [coeff_succ_X_mul, pow_succ, mul_assoc, mul_comm e]
      ring
  refine (hasSum_iff_tendsto_nat_of_summable_norm ((summable_geometric_of_lt_one (norm_nonneg c) c1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)).2
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => k n a b hb) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) c1)))
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (H.co1 s hu φ r n a)
end dsW
end

theorem both_charts_of_good_reduction (s0 : S0) : ForAllTowerLayers fun p _ _ _ v D x _ L => x ≠ 0 ∧ ∀ y, y = x ∨ y = x⁻¹ → dsC v D L y ∧ ∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → dsW v D L y W := by
  intro p _ Y T v D x hT hv hc hx _ O gd
  have rd := gd.1.1
  have x1 : v x = 1 := by simpa using abv_sub_algebraMap_eq_one hv hc rd 0 (by simp)
  have x0 : x ≠ 0 := fun o => by simp [o] at x1
  refine ⟨x0, fun y hy => ?_⟩
  have sm : IsSmoothWithCoordinate v D (fx _ T.af O) y ∧ y ∈ fx (Qb p) T.af ⊤ := by
    rcases hy with rfl | rfl
    · exact ⟨gd.1, hx⟩
    refine ⟨((s0 p _ v D _ Y.odd hv hc x gd.1).2 _ (inv_mem rd.1)).2.2 ⟨inv_mem rd.1, by simp [x1], fun b hb => not_lt.1 fun o => ?_⟩, inv_mem hx⟩
    have e : v (x * b ^ p - 1) < 1 := by rwa [← mul_inv_cancel₀ x0, ← mul_sub, map_mul, x1, one_mul, v.map_sub]
    have e1 := abv_eq_one_of_abv_sub_one_lt_one hv e
    rw [map_mul, x1, one_mul] at e1
    have b0 : b ^ p ≠ 0 := fun o => by simp [o] at e1
    refine (rd.2.2 _ (inv_mem hb)).not_gt ?_
    rwa [inv_pow, ← one_div, sub_div' b0, map_div₀, e1, div_one]
  have tr := transcendental_chart_coordinate hv hc sm.1.1
  have C : dsC v D (fx _ T.af O) y := ⟨hv, hc, sm.1, gd.2.1 y hy, fun h => by
    obtain ⟨h1, z, hz, h2⟩ := MarkedExtensions₂.M.isAlgebraic_and_exists_primitive_element_fixed_field T hT sm.2 tr O
    have := adjoin.finiteDimensional (h1 z hz).isIntegral
    rw [← adjoin_simple_adjoin_simple] at h2
    have h3 : extendScalars h ≤ (Qb p)⟮y⟯⟮z⟯ := h2
    exact FiniteDimensional.of_injective (inclusion h3).toLinearMap (inclusion_injective h3), by
    have le := adjoin_simple_le_iff.2 sm.2
    have : Algebra.IsAlgebraic (extendScalars le) T.KK := (tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic
    have : Algebra.IsAlgebraic _ (extendScalars le) := ⟨fun u => isAlgebraic_iff.2 ((MarkedExtensions₂.M.isAlgebraic_and_exists_primitive_element_fixed_field T hT sm.2 tr ⊤).1 u u.2)⟩
    exact Algebra.IsAlgebraic.trans _ (extendScalars le) _⟩
  exact ⟨C, fun W pt h => ⟨C, pt, h, fun a ha hw => (gd.2.2 W pt a ha hw).imp fun b o => ⟨(chartLocalRing_eq_Lr x0 rd.1 h hy).ge o.1, o.2⟩⟩⟩

theorem residueDiscLemma_of : S0 → ResidueDiscLemma := by
  intro s0 p _ Y T v D x hT hv hc hx dx O gd
  obtain ⟨x0, ch⟩ := both_charts_of_good_reduction s0 p Y T v D x hT hv hc hx dx O gd
  have xL := gd.1.1.1
  generalize fx (Qb p) T.af O = L at *
  have sz : ∀ y W V, y = x ∨ y = x⁻¹ → dsW v D L y W → IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → PlaceLiesInResidueDisc L x W V := fun y W V e H pl hV => ⟨pl, fun a ha => by
    rw [← chartLocalRing_eq_Lr x0 xL H.hy e] at ha
    exact (H.sz pl hV ha).imp fun c o => ⟨o, (H.loc pl hV ha o).2⟩⟩
  refine ⟨fun V pl => ?_, fun W pt => ?_⟩
  · obtain ⟨y, e, γ, hγ⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ ∃ γ : unitBallValuationSubring₂ p, V.valuation (y - algebraMap _ _ γ) < 1 := by
      by_cases h : x ∈ V
      · obtain ⟨γ, hγ⟩ := exists_value_of_Pl_of_isAlgebraic (ch x (.inl rfl)).1.alg pl h
        by_cases o : γ ∈ unitBallValuationSubring₂ p
        · exact ⟨x, .inl rfl, ⟨γ, o⟩, hγ⟩
        have g1 := valuation_algebraMap_eq_one_of_Pl pl (c := γ) fun e => o (e ▸ zero_mem _)
        refine ⟨_, .inr rfl, ⟨_, ((unitBallValuationSubring₂ p).mem_or_inv_mem γ).resolve_left o⟩, ?_⟩
        show V.valuation (_ - algebraMap _ _ γ⁻¹) < 1
        rwa [map_inv₀, inv_sub_inv x0 (ne_zero_of_valuation_eq_one₂ g1), map_div₀, map_mul, V.valuation.map_eq_of_sub_lt (hγ.trans_eq g1.symm), g1, mul_one, div_one, Valuation.map_sub_swap]
      · exact ⟨_, .inr rfl, 0, by rw [map_zero, sub_zero, valuation_lt_one_iff_eq_zero_or_inv_notMem, inv_inv]; exact .inr h⟩
    obtain ⟨W, pt, hy, hV⟩ := (ch y e).1.pnt pl γ hγ
    exact ⟨W, pt, sz y W V e ((ch y e).2 W pt hy) pl hV⟩
  obtain ⟨y, e, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H := (ch y e).2 W pt hy
  obtain ⟨s, hs, hu⟩ := H.par
  obtain ⟨φ, r⟩ := H.ser ⟨s, hs⟩ hu
  refine ⟨(chartLocalRing L y W).toSubring, ⟨s, hs⟩, φ, chartLocalRing_eq_Lr x0 xL hy e, hu, by simpa using r 0 1, fun a => ⟨fun c o => ?_, H.isGreatest_norm_coeff_chartLocalRing _ hu φ r a, H.finiteDimensional_adjoin_coeff _ hu φ r a, ⟨_, (H.dv hs hu).2 a a.2⟩, ?_, ?_⟩,
    fun c c1 => ?_, fun V c z hc => ?_⟩
  · have := r ⟨c, mem_unitBallValuationSubring_iff.2 (hc c ▸ o ▸ H.v1 a.2)⟩ 0
    rw [mul_zero, add_zero, map_zero, mul_zero, add_zero] at this
    exact (congrArg φ (Subtype.ext o)).trans this
  · exact (mul_comm _ _).trans (mul_inv_cancel_left₀ (H.dv hs hu).1 _)
  · ext n
    exact (H.der _ hu φ r n a).trans (PowerSeries.coeff_derivative _ _).symm
  · obtain ⟨V, pl, hV, h⟩ := H.exists_place_containing_chartLocalRing (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.un1 (H.unc hu c1)) (H.unc hu c1).2.1
    exact ⟨V, sz y W V e H pl hV, h⟩
  have hV : ∀ a ∈ chartLocalRing L y W, a ∈ V := fun a ha => let ⟨_, h, _⟩ := z.2 a ((chartLocalRing_eq_Lr x0 xL hy e).le ha); mem_of_valuation_sub_algebraMap_lt_one z.1 h
  have c1 := (H.loc z.1 hV hs hc).2 hu.2.1
  refine ⟨H.unV hs hu z.1 hV hc, fun a => ?_⟩
  obtain ⟨d, b, hb, o⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) a.2
  have o' : a.1 - algebraMap _ _ d.1 = (s - algebraMap _ _ c) * b := sub_eq_iff_eq_add'.2 o
  have h := valuation_mul_lt_one_of_lt_one_of_mem hc (hV b hb)
  refine ⟨d, H.hsum _ hu φ r z.1 hV hc a (o' ▸ h), o' ▸ h, ?_⟩
  rw [o', mul_div_cancel_left₀ _ fun o => by simpa [o] using H.un1 (H.unc hu c1)]
  exact hb
end ProPGrothendieck.CurveTowers.G
