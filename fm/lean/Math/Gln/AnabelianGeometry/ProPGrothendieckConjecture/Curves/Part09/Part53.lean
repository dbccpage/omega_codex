import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {x a : F} {W : ValuationSubring F} {A : Subring F}
variable (p A) in
def ptM : Subring F where
  carrier := {z | ∃ c ≠ 0, algebraMap (Qb p) F c ∈ A ∧ algebraMap _ F c * z ∈ A}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert mul_mem c2 d2 using 1; ring⟩⟩
  add_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert add_mem (mul_mem d1 c2) (mul_mem c1 d2) using 1; ring⟩⟩
  neg_mem' := fun ⟨c, c0, c1, c2⟩ => ⟨c, c0, c1, by simpa using c2⟩
variable (p A) in
def ptR : Subring F := (integralClosure (ptM p A) F).toSubring
theorem pt_AM : A ≤ ptM p A := fun z m => ⟨1, one_ne_zero, by simpa using m⟩
theorem discSubring_le_discRing : ptM p A ≤ ptR p A := fun z m => isIntegral_algebraMap (x := (⟨z, m⟩ : ptM p A))
theorem le_discRing₂ : A ≤ ptR p A := pt_AM.trans discSubring_le_discRing
theorem pt_MU {U : Subring F} (l : A ≤ U) (c : ∀ c : Qb p, algebraMap _ F c ∈ U) : ptM p A ≤ U := fun z ⟨d, d0, _, d2⟩ => by
  simpa [d0] using mul_mem (c d⁻¹) (l d2)
theorem pt_sc (h : a ∈ ptR p A) : ∃ c ≠ 0, algebraMap (Qb p) F c ∈ A ∧ IsIntegral A (c • a) := by
  obtain ⟨_, ⟨m, c, c0, rfl⟩, i⟩ := d1_sc A (ptM p A) (A.toSubmonoid ⊓ (nonZeroDivisors (Qb p)).map (algebraMap (Qb p) F)) (fun _ m => m.1)
    (fun s ⟨c, c0, c1, c2⟩ => ⟨_, ⟨c1, c, mem_nonZeroDivisors_of_ne_zero c0, rfl⟩, c2⟩) h
  exact ⟨c, nonZeroDivisors.ne_zero c0, m, Algebra.smul_def c a ▸ i⟩
theorem pt_nrm {y : ℂ_[p]} (h : y ≠ 0) : ∃ c : Qb p, ‖c‖ = ‖y‖ := by
  obtain ⟨c, d⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt y (norm_pos_iff.2 h)
  rw [dist_comm, dist_eq_norm] at d
  refine ⟨c, (PadicComplex.norm_extends p c).symm.trans ?_⟩
  rw [← sub_add_cancel (c : ℂ_[p]) y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm d.ne, max_eq_right d.le]
variable (p A W) in
def pointCondition (z : F → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ ptR p A, ∀ b ∈ ptR p A, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ A, W.valuation a < 1 → ‖z a‖ < 1
variable {z z' : F → ℂ_[p]}
def pointCondition.h (n : pointCondition p W A z) : ptR p A →+* ℂ_[p] := RingHom.mk' ⟨⟨fun a => z a, by simpa [PadicComplex.coe_eq] using n.1 1⟩, fun a b => (n.2.1 _ a.2 _ b.2).2⟩ fun a b => (n.2.1 _ a.2 _ b.2).1
variable (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W)
include hA
theorem algebraMap_inv_mem_of_one_le_norm₂ {c : Qb p} (l : 1 ≤ ‖c‖) : algebraMap _ F c⁻¹ ∈ A := hA.2 (a0_c ((norm_inv c).trans_le (inv_le_one_of_one_le₀ l)))
theorem pt_cM (c : Qb p) : algebraMap _ F c ∈ ptM p A := (le_total ‖c‖ 1).elim (fun l => pt_AM (hA.2 (a0_c l))) fun l =>
  have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
  ⟨c⁻¹, inv_ne_zero c0, algebraMap_inv_mem_of_one_le_norm₂ hA l, by simp [c0]⟩
theorem pt_rw : (∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing L x W)) (c • a)) ↔ a ∈ ptR p A := by
  rw [show ModelLocalRing L x W = A from Set.ext fun _ => hA.symm, Subring.closure_eq]
  refine ⟨fun ⟨c, c0, i⟩ => ?_, fun h => (pt_sc h).imp fun _ h => ⟨h.1, h.2.2⟩⟩
  simpa [Algebra.smul_def, c0] using mul_mem (discSubring_le_discRing (pt_cM hA c⁻¹)) (show c • a ∈ ptR p A from i.map_of_comp_eq (Subring.inclusion pt_AM) (RingHom.id F) rfl)
theorem pt_LM (mx : x ∈ L) (m : a ∈ L) (h : a ∈ ptR p A) : a ∈ ptM p A := by
  obtain ⟨c, c0, c1, i⟩ := pt_sc h
  obtain ⟨y, o, e⟩ : ∃ y ∈ W, y = x ∨ y = x⁻¹ := (W.mem_or_inv_mem x).elim (fun m => ⟨_, m, .inl rfl⟩) fun m => ⟨_, m, .inr rfl⟩
  have l : A ≤ chartLocalizationAt L y W := fun _ m => a4_lr le_rfl mx o e (hA.1 m)
  exact ⟨c, c0, c1, hA.2 ⟨y, o, e, Algebra.smul_def c a ▸ a4_int (L.smul_mem m) (i.map_of_comp_eq (Subring.inclusion l) (RingHom.id F) rfl)⟩⟩
theorem mem_place_of_mem_discRing {V : ValuationSubring F} (h : PlaceLiesInResidueDisc L x W V) (m : a ∈ ptR p A) : a ∈ V :=
  mem_valuationSubring_of_isIntegral₆ m V fun r => pt_MU (U := V.toSubring) (fun b o => let ⟨_, e, _⟩ := h.2 b (hA.1 o); SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ h.1 e) (SurfaceActionLimitTower.A.place_algebraMap_mem h.1) r.2
theorem pointCondition_value_at_place [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] {V : ValuationSubring F} (h : PlaceLiesInResidueDisc L x W V) : pointCondition p W A fun a => SurfaceActionLimitTower.A.vl (algebraMap (Qb p) ℂ_[p]) a V :=
  ⟨SurfaceActionLimitTower.A.placeValue_algebraMap₄ _ h.1, fun _ m _ o => ⟨SurfaceActionLimitTower.A.placeValue_add₃ _ x h.1 (mem_place_of_mem_discRing hA h m) (mem_place_of_mem_discRing hA h o), SurfaceActionLimitTower.A.placeValue_mul₅ _ x h.1 (mem_place_of_mem_discRing hA h m) (mem_place_of_mem_discRing hA h o)⟩, fun a m l => by
    obtain ⟨c, e, o⟩ := h.2 a (hA.1 m)
    exact ((congrArg norm (SurfaceActionLimitTower.A.placeValue_eq_of_valuation_sub_lt_one₃ _ h.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (o l)⟩
theorem pt_bd (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (n : pointCondition p W A z) (m : a ∈ ptR p A) (h : ∀ c : Qb p, v (algebraMap _ F c * a) < 1 → ‖z (algebraMap _ F c * a)‖ < 1) : ‖z a‖ ≤ v a := by
  by_contra! l
  have l0 := (v.nonneg a).trans_lt l
  obtain ⟨c, e⟩ := pt_nrm (norm_pos_iff.1 l0)
  have := h c⁻¹ (by rwa [map_mul, vc, norm_inv, e, inv_mul_lt_one₀ l0])
  rw [(n.2.1 _ (discSubring_le_discRing (pt_cM hA _)) _ m).2, n.1, norm_mul, PadicComplex.norm_extends, norm_inv, e, inv_mul_cancel₀ l0.ne'] at this
  exact this.false
variable (pt : IsSpecialFibrePoint₂ p v W)
include pt
theorem pt_sz [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) (v1 : A ≤ V.toSubring) : PlaceLiesInResidueDisc L x W V := by
  refine ⟨pl, fun b m => ?_⟩
  obtain ⟨c, e⟩ := SurfaceActionLimitTower.A.place_exists_residue x pl (v1 (hA.2 m))
  refine ⟨c, e, fun u => not_le.1 fun l => ?_⟩
  have c0 : algebraMap _ F c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le l))
  have w : W.valuation (1 - algebraMap _ F c⁻¹ * b) = 1 := W.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (a0_W pt (hA.1 (algebraMap_inv_mem_of_one_le_norm₂ hA l))))).trans_lt u)
  have := mul_mem (hA.2 (a0_inv (hA.1 (sub_mem (one_mem A) (mul_mem (algebraMap_inv_mem_of_one_le_norm₂ hA l) (hA.2 m)))) w)) (algebraMap_inv_mem_of_one_le_norm₂ hA l)
  rw [map_inv₀, ← mul_inv, sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at this
  rw [V.valuation.map_sub_swap] at e
  refine ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim (fun k => ?_) (· (v1 this))
  simp [← sub_eq_zero.1 k, c0] at w
theorem mem_discRing_of_forall_place [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] (h : ∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) : a ∈ ptR p A := isIntegral_of_forall_valuationSubring_mem fun V o => (em (V = ⊤)).elim (fun e => e ▸ ValuationSubring.mem_top a) fun e =>
  h V (pt_sz hA pt (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed e fun c => o ⟨_, pt_cM hA c⟩) fun b m => o ⟨b, pt_AM m⟩)
variable (gd : Gd v D L x) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (n : pointCondition p W A z)
include gd n
theorem pt_m1 (m : a ∈ ptM p A) (l : v a < 1) : ‖z a‖ < 1 := by
  obtain ⟨c, c0, -, o⟩ := m
  have := a0_sat pt gd (hA.1 o) (c := c⁻¹)
  rw [← Algebra.smul_def, inv_smul_smul₀ c0] at this
  exact n.2.2 a (hA.2 (this l.le)) (a0_lt pt l)
include vc
theorem pt_a1 (m : a ∈ A) : ‖z a‖ ≤ 1 := (pt_bd hA vc n (le_discRing₂ m) fun c => pt_m1 hA pt gd n (mul_mem (pt_cM hA c) (pt_AM m))).trans (pt.1 _ (a0_W pt (hA.1 m)))
theorem pt_lip (n' : pointCondition p W A z') {s t u : F} {b : Qb p} (mt : t ∈ A) (lt : W.valuation t < 1) (dv : ∀ a ∈ A, ∃ b : Qb p, ∃ a' ∈ A, a = algebraMap _ _ b + t * a') (mu : u ∈ A) (u1 : W.valuation u = 1)
    (e : s = algebraMap _ _ b + t * u) (m : a ∈ A) : ‖z' a - z a‖ ≤ ‖z' s - z s‖ := by
  have f : ∀ (b : Qb p) {a}, a ∈ A → z' (algebraMap _ _ b + t * a) - z (algebraMap _ _ b + t * a) = z' t * (z' a - z a) + (z' t - z t) * z a := fun b a m => by
    have c := discSubring_le_discRing (pt_cM hA b)
    have d := le_discRing₂ (p := p) (mul_mem mt m)
    rw [(n.2.1 _ c _ d).1, (n'.2.1 _ c _ d).1, (n.2.1 _ (le_discRing₂ mt) _ (le_discRing₂ m)).2, (n'.2.1 _ (le_discRing₂ mt) _ (le_discRing₂ m)).2, n.1, n'.1]; ring
  have r := n'.2.2 t mt lt
  have g : ∀ k, ∀ a ∈ A, ‖z' a - z a‖ ≤ max ‖z' t - z t‖ (‖z' t‖ ^ k) := fun k => by
    induction k with
    | zero => exact fun a m => le_max_of_le_right (sub_eq_add_neg (z' a) _ ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (pt_a1 hA pt gd vc n' m) (norm_neg (z a) ▸ pt_a1 hA pt gd vc n m)))
    | succ k i =>
      intro a o
      obtain ⟨b, a, m, rfl⟩ := dv a o
      rw [f b m]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (le_max_of_le_left ?_)) <;> rw [norm_mul]
      · refine (mul_le_mul_of_nonneg_left (i a m) (norm_nonneg _)).trans ?_
        rw [mul_max_of_nonneg _ _ (norm_nonneg _), pow_succ']
        exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) r.le) le_rfl
      · exact mul_le_of_le_one_right (norm_nonneg _) (pt_a1 hA pt gd vc n m)
  replace g : ∀ a ∈ A, ‖z' a - z a‖ ≤ ‖z' t - z t‖ := fun a m => by
    simpa using ge_of_tendsto' (tendsto_const_nhds.max (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) r)) fun k => g k a m
  refine (g a m).trans ?_
  have mi := hA.2 (a0_inv (hA.1 mu) u1)
  have u2 : 1 ≤ ‖z u‖ := by
    have := congrArg norm (n.2.1 _ (le_discRing₂ mu) _ (le_discRing₂ mi)).2
    rw [mul_inv_cancel₀ (by rintro rfl; simp at u1), show z 1 = 1 from n.h.map_one, norm_one, norm_mul] at this
    exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pt_a1 hA pt gd vc n mi))
  have k := IsUltrametricDist.norm_add_le_max (z' s - z s) (-(z' t * (z' u - z u)))
  rw [norm_neg, show z' s - z s + -(z' t * (z' u - z u)) = (z' t - z t) * z u by rw [e, f b mu]; ring, norm_mul, norm_mul] at k
  rcases le_max_iff.1 ((le_mul_of_one_le_right (norm_nonneg _) u2).trans k) with k | k
  · exact k
  · nlinarith [g u mu, norm_nonneg (z' s - z s), norm_nonneg (z' t), norm_nonneg (z' t - z t)]
omit pt gd vc n in
open Classical in
theorem pt_ex {s : F} (ms : s ∈ A) (lip : ∀ z z', pointCondition p W A z → pointCondition p W A z' → ∀ a ∈ A, ‖z' a - z a‖ ≤ ‖z' s - z s‖) (h : ∀ c : Qb p, ‖c‖ < 1 → ∃ z, pointCondition p W A z ∧ z s = c)
    (c : ℂ_[p]) (l : ‖c‖ < 1) : ∃ z, pointCondition p W A z ∧ z s = c := by
  choose d hd using fun k : ℕ => (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt c (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have d1 : ∀ k, ‖c - d k‖ < 1 := fun k => (dist_eq_norm c _ ▸ hd k).trans_le (div_le_one_of_le₀ (by simp) (by positivity))
  have td : Tendsto (fun k => (d k : ℂ_[p])) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm c _ ▸ hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  choose y n e using fun k => h (d k) (by
    rw [← PadicComplex.norm_extends, ← sub_add_cancel (d k : ℂ_[p]) c]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_sub_rev c _ ▸ d1 k) l))
  have : ∀ a : ptM p A, ∃ w, Tendsto (fun k => y k a) atTop (𝓝 w) := fun ⟨a, m⟩ => by
    obtain ⟨b, b0, b1, b2⟩ := id m
    obtain ⟨w, o⟩ := cauchySeq_tendsto_of_complete (u := fun k => y k (algebraMap _ _ b * a)) (Metric.cauchySeq_iff.2 fun ε ε0 => (Metric.cauchySeq_iff.1 td.cauchySeq ε ε0).imp fun N o i i1 j j1 => by
      have := o i i1 j j1
      rw [dist_eq_norm] at this ⊢
      exact (lip _ _ (n j) (n i) _ b2).trans_lt (by rwa [e, e]))
    refine ⟨_, (o.const_mul (b : ℂ_[p])⁻¹).congr fun k => ?_⟩
    rw [((n k).2.1 _ (le_discRing₂ b1) _ (discSubring_le_discRing m)).2, (n k).1]
    exact inv_mul_cancel_left₀ ((map_ne_zero (algebraMap _ ℂ_[p])).2 b0 :) _
  choose ψ t using this
  obtain ⟨χ, g⟩ := OpenSubgroupCriterionThirdCase.exists_ringHom_extend_of_isIntegral₂ (Subring.inclusion (discSubring_le_discRing (p := p) (A := A))) (Subring.inclusion_injective _) (integralClosure.isIntegral (R := ptM p A) (A := F))
    (RingHom.mk' ⟨⟨ψ, tendsto_nhds_unique (t 1) (tendsto_const_nhds.congr fun k => (n k).h.map_one.symm)⟩,
      fun a b => tendsto_nhds_unique (t _) (((t a).mul (t b)).congr fun k => ((n k).2.1 _ (discSubring_le_discRing a.2) _ (discSubring_le_discRing b.2)).2.symm)⟩
      fun a b => tendsto_nhds_unique (t _) (((t a).add (t b)).congr fun k => ((n k).2.1 _ (discSubring_le_discRing a.2) _ (discSubring_le_discRing b.2)).1.symm))
  let z : F → ℂ_[p] := fun a => if m : a ∈ ptR p A then χ ⟨a, m⟩ else 0
  have z1 : ∀ a m, z a = χ ⟨a, m⟩ := fun a m => dif_pos m
  have z2 : ∀ a ∈ ptM p A, Tendsto (fun k => y k a) atTop (𝓝 (z a)) := fun a m => ((z1 a (discSubring_le_discRing m)).trans (g ⟨a, m⟩)).symm ▸ t ⟨a, m⟩
  refine ⟨z, ⟨fun b => tendsto_nhds_unique (z2 _ (pt_cM hA b)) (tendsto_const_nhds.congr fun k => ((n k).1 b).symm), fun a m b o => ?_, fun a m o => ?_⟩,
    tendsto_nhds_unique (z2 s (pt_AM ms)) (td.congr fun k => (e k).symm)⟩
  · rw [z1 a m, z1 b o, z1 _ (add_mem m o), z1 _ (mul_mem m o), ← map_add, ← map_mul]
    exact ⟨rfl, rfl⟩
  · rw [← sub_add_cancel (z a) (y 0 a)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((le_of_tendsto_of_tendsto' ((z2 a (pt_AM m)).sub_const _).norm (td.sub_const _).norm fun k => by
      simpa only [e] using lip _ _ (n 0) (n k) a m).trans_lt (d1 0)) ((n 0).2.2 a m o))
end ProPGrothendieck.CurveTowers.O
