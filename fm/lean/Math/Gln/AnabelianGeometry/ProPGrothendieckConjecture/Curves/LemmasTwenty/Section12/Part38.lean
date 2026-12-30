import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part51

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {x a : F} {W : ResidueDisc₂ F} {z z' : F → ℂ_[p]} (hA : IsDiscParameter₂ v D L W x ∧ ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include hA
theorem algebraMap_mem_discRing {c : Qb p} (l : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A := (hA.1.2.2.1 _).2 ⟨L.algebraMap_mem c, (hA.2 c).trans_le l, fun _ o => SurfaceActionLimitTower.A.place_algebraMap_mem o.1 c⟩
theorem smul_mem_discRing_of_abv_le_one (m : a ∈ W.A) (c : Qb p) (l : v (c • a) ≤ 1) : c • a ∈ W.A :=
  (hA.1.2.2.1 _).2 ⟨L.smul_mem (hA.1.mL m), l, fun V o => Algebra.smul_def c a ▸ mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem o.1 c) (((hA.1.2.2.1 _).1 m).2.2 V o)⟩
theorem abv_eq_one_and_transcendental : v x = 1 ∧ Transcendental (Qb p) x := by
  obtain ⟨m, φ, e, h, -⟩ := hA.1.2.2.2.2.2
  refine ⟨le_antisymm (hA.1.le m) ((h ⟨x, m⟩).2.1.2 ⟨1, by simp [e]⟩), fun o => ?_⟩
  obtain ⟨c, k⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
  simpa [e, PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) ((h ⟨x, m⟩).1 c k.symm)
theorem exists_eq_algebraMap_add_mul_of_mem (a) (m : a ∈ W.A) : ∃ b : Qb p, ∃ a' ∈ W.A, a = algebraMap _ _ b + x * a' := by
  have x0 : x ≠ 0 := v.ne_zero_iff.1 ((abv_eq_one_and_transcendental hA).1 ▸ one_ne_zero)
  obtain ⟨_, φ, -, -, h2, h3⟩ := hA.1.2.2.2.2.2
  obtain ⟨V, v1, v2⟩ := h2 0 (by simp)
  obtain ⟨b, -, -, o⟩ := (h3 V 0 v1 v2).2 ⟨a, m⟩
  exact ⟨b, _, o, by simp [mul_div_cancel₀ _ x0]⟩
theorem valuation_mul_lt_one_of_mem₃ (m : a ∈ W.A) : W.W.valuation (x * a) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((W.W.valuation_le_one_iff _).2 (hA.1.2.2.2.1 _ m))).trans_lt hA.1.2.1.2.1
theorem inv_mem_discRing_of_valuation_eq_one (m : a ∈ W.A) (u : W.W.valuation a = 1) : a⁻¹ ∈ W.A := by
  refine (hA.1.2.2.1 _).2 ⟨inv_mem (hA.1.mL m), by rw [map_inv₀, a0_v1 hA.1.1 u, inv_one], fun V o => ?_⟩
  obtain ⟨b, a', m', rfl⟩ := exists_eq_algebraMap_add_mul_of_mem hA a m
  obtain ⟨c, c1, c2⟩ := o.2 _ (mul_mem hA.1.sA m')
  have k : b + c ≠ 0 := fun k => (W.W.valuation.map_add_lt (a0_lt hA.1.1 (by rw [hA.2, eq_neg_of_add_eq_zero_left k, norm_neg]; exact c2 (valuation_mul_lt_one_of_mem₃ hA m'))) (valuation_mul_lt_one_of_mem₃ hA m')).ne u
  have j : V.valuation (algebraMap _ F (b + c)) = 1 := ((V.valuation_le_one_iff _).2 (SurfaceActionLimitTower.A.place_algebraMap_mem o.1 _)).eq_of_not_lt fun l =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim ((map_ne_zero _).2 k) (· (map_inv₀ (algebraMap _ F) (b + c) ▸ SurfaceActionLimitTower.A.place_algebraMap_mem o.1 _))
  rw [← V.valuation_le_one_iff, map_inv₀, show algebraMap _ F b + x * a' = algebraMap _ F (b + c) + (x * a' - algebraMap _ F c) by rw [map_add]; ring, V.valuation.map_add_eq_of_lt_left (j ▸ c1), j, inv_one]
theorem algebraMap_inv_mem_of_one_le_norm {c : Qb p} (l : 1 ≤ ‖c‖) : algebraMap _ F c⁻¹ ∈ W.A := (algebraMap_mem_discRing hA ((norm_inv c).trans_le (inv_le_one_of_one_le₀ l)))
theorem discPoint_cM (c : Qb p) : algebraMap _ F c ∈ ptM p W.A := (le_total ‖c‖ 1).elim (fun l => pt_AM ((algebraMap_mem_discRing hA l))) fun l =>
  have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
  ⟨c⁻¹, inv_ne_zero c0, algebraMap_inv_mem_of_one_le_norm hA l, by simp [c0]⟩
theorem exists_isIntegral_smul_iff_mem : (∃ c : Qb p, c ≠ 0 ∧ IsIntegral W.A (c • a)) ↔ a ∈ ptR p W.A := by
  refine ⟨fun ⟨c, c0, i⟩ => ?_, fun h => (pt_sc h).imp fun _ h => ⟨h.1, h.2.2⟩⟩
  simpa [Algebra.smul_def, c0] using mul_mem (discSubring_le_discRing (discPoint_cM hA c⁻¹)) (show c • a ∈ ptR p W.A from i.map_of_comp_eq (Subring.inclusion pt_AM) (RingHom.id F) rfl)
theorem mem_valuationSubring_of_sz_of_mem_ptR {V : ValuationSubring F} (h : PlaceLiesInLocalDisc p W V) (m : a ∈ ptR p W.A) : a ∈ V :=
  mem_valuationSubring_of_isIntegral₆ m V fun r => pt_MU (U := V.toSubring) (fun b o => let ⟨_, e, _⟩ := h.2 b o; SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ h.1 e) (SurfaceActionLimitTower.A.place_algebraMap_mem h.1) r.2
theorem discPoint_LM (m : a ∈ L) (h : a ∈ ptR p W.A) : a ∈ ptM p W.A := by
  have a0 := v.nonneg a
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) (show 0 < (1 + v a)⁻¹ by positivity)
  rw [← one_div, lt_div_iff₀ (by positivity)] at c1
  exact ⟨c, norm_pos_iff.1 c0, algebraMap_mem_discRing hA (by nlinarith), (hA.1.2.2.1 _).2 ⟨mul_mem (L.algebraMap_mem c) m, by rw [map_mul, hA.2]; nlinarith, fun V o => mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem o.1 c) (mem_valuationSubring_of_sz_of_mem_ptR hA o h)⟩⟩
theorem ptN_vl_of_sz [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] {V : ValuationSubring F} (h : PlaceLiesInLocalDisc p W V) : pointCondition p W.W W.A fun a => SurfaceActionLimitTower.A.vl (algebraMap (Qb p) ℂ_[p]) a V :=
  ⟨SurfaceActionLimitTower.A.placeValue_algebraMap₄ _ h.1, fun _ m _ o => ⟨SurfaceActionLimitTower.A.placeValue_add₃ _ x h.1 (mem_valuationSubring_of_sz_of_mem_ptR hA h m) (mem_valuationSubring_of_sz_of_mem_ptR hA h o), SurfaceActionLimitTower.A.placeValue_mul₅ _ x h.1 (mem_valuationSubring_of_sz_of_mem_ptR hA h m) (mem_valuationSubring_of_sz_of_mem_ptR hA h o)⟩, fun a m l => by
    obtain ⟨c, e, o⟩ := h.2 a m
    exact ((congrArg norm (SurfaceActionLimitTower.A.placeValue_eq_of_valuation_sub_lt_one₃ _ h.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (o l)⟩
theorem norm_point_le_abv (n : pointCondition p W.W W.A z) (m : a ∈ ptR p W.A) (h : ∀ c : Qb p, v (algebraMap _ F c * a) < 1 → ‖z (algebraMap _ F c * a)‖ < 1) : ‖z a‖ ≤ v a := by
  by_contra! l
  have l0 := (v.nonneg a).trans_lt l
  obtain ⟨c, e⟩ := pt_nrm (norm_pos_iff.1 l0)
  have := h c⁻¹ (by rwa [map_mul, hA.2, norm_inv, e, inv_mul_lt_one₀ l0])
  rw [(n.2.1 _ (discSubring_le_discRing (discPoint_cM hA _)) _ m).2, n.1, norm_mul, PadicComplex.norm_extends, norm_inv, e, inv_mul_cancel₀ l0.ne'] at this
  exact this.false
theorem discPoint_sz [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) (v1 : W.A ≤ V.toSubring) : PlaceLiesInLocalDisc p W V := by
  refine ⟨pl, fun b m => ?_⟩
  obtain ⟨c, e⟩ := SurfaceActionLimitTower.A.place_exists_residue x pl (v1 m)
  refine ⟨c, e, fun u => not_le.1 fun l => ?_⟩
  have c0 : algebraMap _ F c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le l))
  have w : W.W.valuation (1 - algebraMap _ F c⁻¹ * b) = 1 := W.W.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((W.W.valuation_le_one_iff _).2 (hA.1.2.2.2.1 _ (algebraMap_inv_mem_of_one_le_norm hA l)))).trans_lt u)
  have := mul_mem (inv_mem_discRing_of_valuation_eq_one hA (sub_mem (one_mem W.A) (mul_mem (algebraMap_inv_mem_of_one_le_norm hA l) m)) w) (algebraMap_inv_mem_of_one_le_norm hA l)
  rw [map_inv₀, ← mul_inv, sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at this
  rw [V.valuation.map_sub_swap] at e
  refine ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim (fun k => ?_) (· (v1 this))
  simp [← sub_eq_zero.1 k, c0] at w
theorem mem_ptR_of_forall_sz_mem [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] (h : ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) : a ∈ ptR p W.A := isIntegral_of_forall_valuationSubring_mem fun V o => (em (V = ⊤)).elim (fun e => e ▸ ValuationSubring.mem_top a) fun e =>
  h V (discPoint_sz hA (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed e fun c => o ⟨_, discPoint_cM hA c⟩) fun b m => o ⟨b, pt_AM m⟩)
variable (n : pointCondition p W.W W.A z)
include n
theorem norm_point_lt_one_of_abv_lt_one (m : a ∈ ptM p W.A) (l : v a < 1) : ‖z a‖ < 1 := by
  obtain ⟨c, c0, -, o⟩ := m
  have := smul_mem_discRing_of_abv_le_one hA o c⁻¹
  rw [← Algebra.smul_def, inv_smul_smul₀ c0] at this
  exact n.2.2 a (this l.le) (a0_lt hA.1.1 l)
theorem norm_point_le_one_of_mem_discRing (m : a ∈ W.A) : ‖z a‖ ≤ 1 := (norm_point_le_abv hA n (le_discRing₂ m) fun c => norm_point_lt_one_of_abv_lt_one hA n (mul_mem (discPoint_cM hA c) (pt_AM m))).trans (hA.1.le m)
theorem lipschitz_norm_point_sub_le_norm_parameter_sub (n' : pointCondition p W.W W.A z') {s t u : F} {b : Qb p} (mt : t ∈ W.A) (lt : W.W.valuation t < 1) (dv : ∀ a ∈ W.A, ∃ b : Qb p, ∃ a' ∈ W.A, a = algebraMap _ _ b + t * a') (mu : u ∈ W.A) (u1 : W.W.valuation u = 1)
    (e : s = algebraMap _ _ b + t * u) (m : a ∈ W.A) : ‖z' a - z a‖ ≤ ‖z' s - z s‖ := by
  have f : ∀ (b : Qb p) {a}, a ∈ W.A → z' (algebraMap _ _ b + t * a) - z (algebraMap _ _ b + t * a) = z' t * (z' a - z a) + (z' t - z t) * z a := fun b a m => by
    have c := discSubring_le_discRing (discPoint_cM hA b)
    have d := le_discRing₂ (p := p) (mul_mem mt m)
    rw [(n.2.1 _ c _ d).1, (n'.2.1 _ c _ d).1, (n.2.1 _ (le_discRing₂ mt) _ (le_discRing₂ m)).2, (n'.2.1 _ (le_discRing₂ mt) _ (le_discRing₂ m)).2, n.1, n'.1]; ring
  have r := n'.2.2 t mt lt
  have g : ∀ k, ∀ a ∈ W.A, ‖z' a - z a‖ ≤ max ‖z' t - z t‖ (‖z' t‖ ^ k) := fun k => by
    induction k with
    | zero => exact fun a m => le_max_of_le_right (sub_eq_add_neg (z' a) _ ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_point_le_one_of_mem_discRing hA n' m) (norm_neg (z a) ▸ norm_point_le_one_of_mem_discRing hA n m)))
    | succ k i =>
      intro a o
      obtain ⟨b, a, m, rfl⟩ := dv a o
      rw [f b m]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (le_max_of_le_left ?_)) <;> rw [norm_mul]
      · refine (mul_le_mul_of_nonneg_left (i a m) (norm_nonneg _)).trans ?_
        rw [mul_max_of_nonneg _ _ (norm_nonneg _), pow_succ']
        exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) r.le) le_rfl
      · exact mul_le_of_le_one_right (norm_nonneg _) (norm_point_le_one_of_mem_discRing hA n m)
  replace g : ∀ a ∈ W.A, ‖z' a - z a‖ ≤ ‖z' t - z t‖ := fun a m => by
    simpa using ge_of_tendsto' (tendsto_const_nhds.max (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) r)) fun k => g k a m
  refine (g a m).trans ?_
  have mi := inv_mem_discRing_of_valuation_eq_one hA mu u1
  have u2 : 1 ≤ ‖z u‖ := by
    have := congrArg norm (n.2.1 _ (le_discRing₂ mu) _ (le_discRing₂ mi)).2
    rw [mul_inv_cancel₀ (by rintro rfl; simp at u1), show z 1 = 1 from n.h.map_one, norm_one, norm_mul] at this
    exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_point_le_one_of_mem_discRing hA n mi))
  have k := IsUltrametricDist.norm_add_le_max (z' s - z s) (-(z' t * (z' u - z u)))
  rw [norm_neg, show z' s - z s + -(z' t * (z' u - z u)) = (z' t - z t) * z u by rw [e, f b mu]; ring, norm_mul, norm_mul] at k
  rcases le_max_iff.1 ((le_mul_of_one_le_right (norm_nonneg _) u2).trans k) with k | k
  · exact k
  · nlinarith [g u mu, norm_nonneg (z' s - z s), norm_nonneg (z' t), norm_nonneg (z' t - z t)]
omit n in
open Classical in
theorem exists_point_parameter_eq_of_norm_lt_one {s : F} (ms : s ∈ W.A) (lip : ∀ z z', pointCondition p W.W W.A z → pointCondition p W.W W.A z' → ∀ a ∈ W.A, ‖z' a - z a‖ ≤ ‖z' s - z s‖) (h : ∀ c : Qb p, ‖c‖ < 1 → ∃ z, pointCondition p W.W W.A z ∧ z s = c)
    (c : ℂ_[p]) (l : ‖c‖ < 1) : ∃ z, pointCondition p W.W W.A z ∧ z s = c := by
  choose d hd using fun k : ℕ => (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt c (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have d1 : ∀ k, ‖c - d k‖ < 1 := fun k => (dist_eq_norm c _ ▸ hd k).trans_le (div_le_one_of_le₀ (by simp) (by positivity))
  have td : Tendsto (fun k => (d k : ℂ_[p])) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm c _ ▸ hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  choose y n e using fun k => h (d k) (by
    rw [← PadicComplex.norm_extends, ← sub_add_cancel (d k : ℂ_[p]) c]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_sub_rev c _ ▸ d1 k) l))
  have : ∀ a : ptM p W.A, ∃ w, Tendsto (fun k => y k a) atTop (𝓝 w) := fun ⟨a, m⟩ => by
    obtain ⟨b, b0, b1, b2⟩ := id m
    obtain ⟨w, o⟩ := cauchySeq_tendsto_of_complete (u := fun k => y k (algebraMap _ _ b * a)) (Metric.cauchySeq_iff.2 fun ε ε0 => (Metric.cauchySeq_iff.1 td.cauchySeq ε ε0).imp fun N o i i1 j j1 => by
      have := o i i1 j j1
      rw [dist_eq_norm] at this ⊢
      exact (lip _ _ (n j) (n i) _ b2).trans_lt (by rwa [e, e]))
    refine ⟨_, (o.const_mul (b : ℂ_[p])⁻¹).congr fun k => ?_⟩
    rw [((n k).2.1 _ (le_discRing₂ b1) _ (discSubring_le_discRing m)).2, (n k).1]
    exact inv_mul_cancel_left₀ ((map_ne_zero (algebraMap _ ℂ_[p])).2 b0 :) _
  choose ψ t using this
  obtain ⟨χ, g⟩ := OpenSubgroupCriterionThirdCase.exists_ringHom_extend_of_isIntegral₂ (Subring.inclusion (discSubring_le_discRing (p := p) (A := W.A))) (Subring.inclusion_injective _) (integralClosure.isIntegral (R := ptM p W.A) (A := F))
    (RingHom.mk' ⟨⟨ψ, tendsto_nhds_unique (t 1) (tendsto_const_nhds.congr fun k => (n k).h.map_one.symm)⟩,
      fun a b => tendsto_nhds_unique (t _) (((t a).mul (t b)).congr fun k => ((n k).2.1 _ (discSubring_le_discRing a.2) _ (discSubring_le_discRing b.2)).2.symm)⟩
      fun a b => tendsto_nhds_unique (t _) (((t a).add (t b)).congr fun k => ((n k).2.1 _ (discSubring_le_discRing a.2) _ (discSubring_le_discRing b.2)).1.symm))
  let z : F → ℂ_[p] := fun a => if m : a ∈ ptR p W.A then χ ⟨a, m⟩ else 0
  have z1 : ∀ a m, z a = χ ⟨a, m⟩ := fun a m => dif_pos m
  have z2 : ∀ a ∈ ptM p W.A, Tendsto (fun k => y k a) atTop (𝓝 (z a)) := fun a m => ((z1 a (discSubring_le_discRing m)).trans (g ⟨a, m⟩)).symm ▸ t ⟨a, m⟩
  refine ⟨z, ⟨fun b => tendsto_nhds_unique (z2 _ (discPoint_cM hA b)) (tendsto_const_nhds.congr fun k => ((n k).1 b).symm), fun a m b o => ?_, fun a m o => ?_⟩,
    tendsto_nhds_unique (z2 s (pt_AM ms)) (td.congr fun k => (e k).symm)⟩
  · rw [z1 a m, z1 b o, z1 _ (add_mem m o), z1 _ (mul_mem m o), ← map_add, ← map_mul]
    exact ⟨rfl, rfl⟩
  · rw [← sub_add_cancel (z a) (y 0 a)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((le_of_tendsto_of_tendsto' ((z2 a (pt_AM m)).sub_const _).norm (td.sub_const _).norm fun k => by
      simpa only [e] using lip _ _ (n 0) (n k) a m).trans_lt (d1 0)) ((n 0).2.2 a m o))
end ProPGrothendieck.CurveTowers.T.L
