import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ iteratedDifferenceLinearMap)
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_comp_of_equivariant iteratedDifference_append tendsto_iteratedDifference padicComplex_p_ne_zero_and_norm_lt_one padicComplex_norm_sub_le_of_le₂)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {δ c d : ℝ} {S T U : Module.End ℂ_[p] (G → ℂ_[p])}
def hasAugmentationPowerBound (M δ : ℝ) (f : G → ℂ_[p]) : Prop := Continuous f ∧ ∀ l y, ‖IteratedDifference₂ l f y‖ ≤ M * δ ^ l.length
variable (p) in
def isTrivialOnFrattiniQuotient (e : G →* G) : Prop := Continuous e ∧ ∀ D : Subgroup G, IsClosed (D : Set G) → (∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ D) → (∀ x : G, x ^ p ∈ D) → ∀ q, e q / q ∈ D
section
omit [IsTopologicalGroup G]
theorem p1_nn {M δ : ℝ} {f : G → ℂ_[p]} (h : hasAugmentationPowerBound M δ f) : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.2 [] 1)
theorem p1_smul {M δ : ℝ} {f : G → ℂ_[p]} (c : ℂ_[p]) (a : hasAugmentationPowerBound M δ f) : hasAugmentationPowerBound (‖c‖ * M) δ (c • f) := ⟨a.1.const_smul c, fun l y => by
  rw [show IteratedDifference₂ l (c • f) = c • IteratedDifference₂ l f from (iteratedDifferenceLinearMap l).map_smul c f, mul_assoc, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (a.2 l y) (norm_nonneg _)⟩
omit [TopologicalSpace G] in
theorem dl_sub_eq_sub (l : List G) (f h : G → ℂ_[p]) : IteratedDifference₂ l (f - h) = IteratedDifference₂ l f - IteratedDifference₂ l h := (iteratedDifferenceLinearMap l).map_sub f h
def hasAugmentationOpNormLe (δ c : ℝ) (T : Module.End ℂ_[p] (G → ℂ_[p])) : Prop := ∀ M f, hasAugmentationPowerBound M δ f → hasAugmentationPowerBound (c * M) δ (T f)
def precomposeEnd (ψ : G → G) : Module.End ℂ_[p] (G → ℂ_[p]) := LinearMap.funLeft _ _ ψ
theorem hasAugmentationOpNormLe.mul (a : hasAugmentationOpNormLe δ c S) (b : hasAugmentationOpNormLe δ d T) : hasAugmentationOpNormLe δ (c * d) (S * T) := fun M _ h => mul_assoc c d M ▸ a _ _ (b _ _ h)
theorem hasAugmentationOpNormLe.mono (a : hasAugmentationOpNormLe δ c S) (b : c ≤ d) (o : 0 ≤ δ) : hasAugmentationOpNormLe δ d S := fun _ _ h => ⟨(a _ _ h).1, fun l y => ((a _ _ h).2 l y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (p1_nn h)) (pow_nonneg o _))⟩
theorem hasAugmentationOpNormLe.sub (a : hasAugmentationOpNormLe δ c S) (b : hasAugmentationOpNormLe δ c T) : hasAugmentationOpNormLe δ c (S - T) := fun M f h => ⟨(a _ _ h).1.sub (b _ _ h).1, fun l y => by
  rw [LinearMap.sub_apply, dl_sub_eq_sub]
  exact padicComplex_norm_sub_le_of_le₂ ((a _ _ h).2 l y) ((b _ _ h).2 l y)⟩
theorem hasAugmentationOpNormLe.smul (a : hasAugmentationOpNormLe δ c S) (x : ℂ_[p]) : hasAugmentationOpNormLe δ (‖x‖ * c) (x • S) := fun M _ h => mul_assoc ‖x‖ c M ▸ p1_smul x (a _ _ h)
theorem hasAugmentationOpNormLe.neg (a : hasAugmentationOpNormLe δ c S) : hasAugmentationOpNormLe δ c (-S) := by simpa using a.smul (-1)
theorem hasAugmentationOpNormLe.add (a : hasAugmentationOpNormLe δ c S) (b : hasAugmentationOpNormLe δ c T) : hasAugmentationOpNormLe δ c (S + T) := by simpa using a.sub b.neg
theorem p1_one : hasAugmentationOpNormLe δ 1 (1 : Module.End ℂ_[p] (G → ℂ_[p])) := fun M f h => by simpa using h
theorem hasAugmentationOpNormLe.sq (a : hasAugmentationOpNormLe δ 1 U) (b : hasAugmentationOpNormLe δ c (U - 1)) (o : 0 ≤ δ) (n : ℕ) : hasAugmentationOpNormLe δ (c * c) (U ^ n - 1 - (n : ℂ_[p]) • (U - 1)) := by
  induction n with
  | zero => simpa using (b.mul b).sub (b.mul b)
  | succ n i =>
    convert ((a.mul i).mono (one_mul _).le o).add (((b.mul b).smul n).mono (mul_le_of_le_one_left (mul_self_nonneg c) (IsUltrametricDist.norm_natCast_le_one _ n)) o) using 1
    simp only [Nat.cast_smul_eq_nsmul, pow_succ', add_smul, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_sub, mul_one, one_mul]
    abel
theorem hasAugmentationOpNormLe.un (b : hasAugmentationOpNormLe δ c (U - 1)) (h : c ≤ 1) (o : 0 ≤ δ) : hasAugmentationOpNormLe δ 1 U := by simpa using (b.mono h o).add p1_one
theorem hasAugmentationOpNormLe.pw (b : hasAugmentationOpNormLe δ c (U - 1)) (h : c ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ c) (o : 0 ≤ δ) (k : ℕ) : hasAugmentationOpNormLe δ (c ^ (k + 1)) (U ^ p ^ k - 1) := by
  have c0 := (norm_nonneg _).trans r
  induction k with
  | zero => simpa using b
  | succ k i =>
    have := (((i.un (pow_le_one₀ c0 h) o).sq i o p).mono (mul_le_mul_of_nonneg_right (pow_le_of_le_one c0 h k.succ_ne_zero) (pow_nonneg c0 _)) o).add
      ((i.smul p).mono (mul_le_mul_of_nonneg_right r (pow_nonneg c0 _)) o)
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ, ← pow_succ'] at this
end
theorem hasAugmentationOpNormLe_precomposeEnd (x : G) : hasAugmentationOpNormLe δ δ (precomposeEnd (p := p) (x * ·) - 1) := fun M f h => ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l y => by
  refine (congrArg (‖· y‖) (iteratedDifference_append l [x] f).symm).trans_le ((h.2 _ y).trans_eq ?_)
  simp only [List.length_append, List.length_singleton]; ring⟩
section
omit [TopologicalSpace G] [IsTopologicalGroup G]
theorem p1_lm (x y : G) : precomposeEnd (p := p) (x * y * ·) = precomposeEnd (y * ·) * precomposeEnd (x * ·) := LinearMap.ext fun f => funext fun _ => congrArg f (mul_assoc _ _ _)
theorem p1_l1 : precomposeEnd (p := p) ((1 : G) * ·) = 1 := LinearMap.ext fun f => funext fun _ => congrArg f (one_mul _)
theorem p1_lp (x : G) (n : ℕ) : precomposeEnd (p := p) (x ^ n * ·) = precomposeEnd (x * ·) ^ n := by
  induction n with
  | zero => simpa using p1_l1 (G := G)
  | succ n i => rw [pow_succ', p1_lm, i, pow_succ]
end
theorem p1_fr (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) {e : G →* G} (he : isTrivialOnFrattiniQuotient p e) (q) : hasAugmentationOpNormLe δ (δ * δ) (precomposeEnd (p := p) (e q / q * ·) - 1) := by
  have o := (norm_nonneg _).trans r
  have u := fun x : G => (hasAugmentationOpNormLe_precomposeEnd (p := p) x).un h o
  refine he.2 ⟨⟨⟨{x | hasAugmentationOpNormLe δ (δ * δ) (precomposeEnd (p := p) (x * ·) - 1)}, fun {x y} s t => ?_⟩, ?_⟩, fun {x} s => ?_⟩ (isClosed_of_closure_subset fun x m M f w => ?_) (fun x y => ?_)
    (fun x => ?_) q
  · show hasAugmentationOpNormLe _ _ _
    convert (((u y).mul s).mono (one_mul _).le o).add t using 1
    rw [p1_lm]; noncomm_ring
  · show hasAugmentationOpNormLe _ _ _
    simpa only [p1_l1, sub_self] using ((hasAugmentationOpNormLe_precomposeEnd (δ := δ) (1 : G)).mul (hasAugmentationOpNormLe_precomposeEnd 1)).sub ((hasAugmentationOpNormLe_precomposeEnd 1).mul (hasAugmentationOpNormLe_precomposeEnd 1))
  · show hasAugmentationOpNormLe _ _ _
    convert (((u x⁻¹).mul s).mono (one_mul _).le o).neg using 1
    rw [mul_sub, ← p1_lm, mul_inv_cancel, p1_l1]; noncomm_ring
  · refine ⟨(hasAugmentationOpNormLe_precomposeEnd x _ _ w).1, fun j y => ?_⟩
    refine closure_minimal (fun z t => (t M f w).2 j y) (isClosed_le (f := fun z => ‖IteratedDifference₂ j ((precomposeEnd (z * ·) - 1) f) y‖) (continuous_iff_continuousAt.2 fun z =>
      (tendsto_iteratedDifference (fun y => ((w.1.comp (continuous_mul_const y)).sub continuous_const).tendsto z) j y).norm) continuous_const) m
  · show hasAugmentationOpNormLe _ _ _
    convert (((u (y * x)⁻¹).mul (((hasAugmentationOpNormLe_precomposeEnd y).mul (hasAugmentationOpNormLe_precomposeEnd x)).sub ((hasAugmentationOpNormLe_precomposeEnd x).mul (hasAugmentationOpNormLe_precomposeEnd y)))).mono (one_mul _).le o) using 1
    rw [show x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ by group, show (precomposeEnd (y * ·) - 1) * _ - _ = precomposeEnd (x * y * ·) - precomposeEnd (y * x * ·) by rw [p1_lm, p1_lm]; noncomm_ring,
      mul_sub, ← p1_lm, ← p1_lm, mul_inv_cancel, p1_l1]
  · show hasAugmentationOpNormLe _ _ _
    simpa only [p1_lp, pow_one, one_add_one_eq_two, pow_two] using (hasAugmentationOpNormLe_precomposeEnd x).pw h r o 1
theorem p1_k (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) {e : G →* G} (he : isTrivialOnFrattiniQuotient p e) : hasAugmentationOpNormLe δ δ (precomposeEnd (p := p) e - 1) := by
  have o := (norm_nonneg _).trans r
  have c : ∀ (x : G) l, iteratedDifferenceLinearMap (x :: l) = (precomposeEnd (p := p) (x * ·) - 1) * iteratedDifferenceLinearMap l := fun _ _ => rfl
  have s : ∀ l : List G, hasAugmentationOpNormLe (p := p) δ (δ ^ l.length) (iteratedDifferenceLinearMap l) ∧ hasAugmentationOpNormLe (p := p) δ (δ * δ ^ l.length) (iteratedDifferenceLinearMap (l.map e) - iteratedDifferenceLinearMap l) := fun l => by
    induction l with
    | nil => exact ⟨(pow_zero δ).symm ▸ p1_one, by simpa using (hasAugmentationOpNormLe_precomposeEnd (δ := δ) (1 : G)).sub (hasAugmentationOpNormLe_precomposeEnd 1)⟩
    | cons x l i =>
      rw [List.length_cons, pow_succ', List.map_cons, c, c]
      refine ⟨(hasAugmentationOpNormLe_precomposeEnd x).mul i.1, ?_⟩
      convert ((hasAugmentationOpNormLe_precomposeEnd (e x)).mul i.2).add (((((hasAugmentationOpNormLe_precomposeEnd x).un h o).mul (p1_fr h r he x)).mul i.1).mono (le_of_eq (by ring)) o) using 1
      rw [mul_sub (precomposeEnd (x * ·)), ← p1_lm, div_mul_cancel]; noncomm_ring
  refine fun M f w => ⟨(w.1.comp he.1).sub w.1, fun l y => ?_⟩
  have a := w.2 (e y / y :: l.map e) y
  have b := ((s l).2.neg M f w).2 [] y
  convert padicComplex_norm_sub_le_of_le₂ (M := δ * M * δ ^ l.length) (a.trans_eq (by simp; ring)) (b.trans_eq (by simp; ring)) using 2
  rw [show IteratedDifference₂ l ((precomposeEnd e - 1) f) = IteratedDifference₂ l (fun q => f (e q)) - IteratedDifference₂ l f from dl_sub_eq_sub l _ _, Pi.sub_apply, iteratedDifference_comp_of_equivariant _ _ (map_mul e)]
  simp [IteratedDifference₂, iteratedDifferenceLinearMap]
theorem p1_log (h : δ < 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) : ∃ C C' : ℝ, ∀ e : G →* G, isTrivialOnFrattiniQuotient p e → (∀ k, hasAugmentationOpNormLe δ (‖(p : ℂ_[p])‖ ^ k * C) (precomposeEnd (p := p) e ^ p ^ k - 1)) ∧ ∀ M f (F : ℕ → G → ℂ_[p]), hasAugmentationPowerBound M δ f →
    (∀ k, F k = (((p : ℂ_[p]) ^ k)⁻¹ • (precomposeEnd (p := p) e ^ p ^ k - 1) : Module.End ℂ_[p] _) f) → hasAugmentationPowerBound (C * M) δ (fun q => limUnder atTop (F · q)) ∧ ∀ k q, ‖F k q - limUnder atTop (F · q)‖ ≤ C' * M * ‖(p : ℂ_[p])‖ ^ k := by
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  have r0 := norm_pos_iff.2 p0
  have o := r0.le.trans r
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 h
  set s := ‖(p : ℂ_[p])‖ with hs
  refine ⟨(s ^ n)⁻¹, s⁻¹ * (s ^ n)⁻¹ ^ 2 / (1 - s), fun e he => ?_⟩
  have a := (p1_k h.le r he).pw h.le r o
  have u := fun k => (a k).mono (pow_le_one₀ o h.le) o
  have b : ∀ k, hasAugmentationOpNormLe δ (s ^ k * (s ^ n)⁻¹) (precomposeEnd (p := p) e ^ p ^ k - 1) := fun k => by
    rcases le_total k n with j | j
    · exact (u k).mono ((one_le_div₀ (by positivity)).2 (pow_le_pow_of_le_one r0.le p1.le j)) o
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le j
    rw [pow_add p, pow_mul]
    refine (((a n).mono ((pow_le_pow_of_le_one o h.le n.le_succ).trans hn.le) o).pw p1.le le_rfl o k).mono ?_ o
    rw [add_comm n, pow_add s k n, mul_inv_cancel_right₀ (by positivity)]
    exact pow_le_pow_of_le_one r0.le p1.le k.le_succ
  refine ⟨b, fun M f F w hF => ?_⟩
  have c : ∀ k, hasAugmentationPowerBound ((s ^ n)⁻¹ * M) δ (F k) := fun k => by
    convert (b k).smul ((p : ℂ_[p]) ^ k)⁻¹ M f w using 2
    exacts [by rw [norm_inv, norm_pow, inv_mul_cancel_left₀ (by positivity)], hF k]
  have d : ∀ q k, dist (F k q) (F (k + 1) q) ≤ (s⁻¹ * (s ^ n)⁻¹ ^ 2 * M) * s ^ k := fun q k => by
    convert (((((u k).un le_rfl o).sq (b k) o p).smul ((p : ℂ_[p]) ^ (k + 1))⁻¹) M f w).2 [] q using 1
    · rw [dist_comm, dist_eq_norm, hF, hF, smul_sub _ (_ - _), smul_smul, ← pow_mul, ← pow_succ, pow_succ (p : ℂ_[p]), mul_inv, inv_mul_cancel_right₀ p0]; rfl
    · rw [norm_inv, norm_pow, ← hs]; simp only [List.length_nil]; field_simp; ring
  have t : ∀ q, Tendsto (F · q) atTop (nhds (limUnder atTop (F · q))) := fun q => (cauchySeq_of_le_geometric s _ p1 (d q)).tendsto_limUnder
  have v : TendstoUniformly F (fun q => limUnder atTop (F · q)) atTop := Metric.tendstoUniformly_iff.2 fun ε e0 =>
    (((((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le p1).const_mul _).div_const (1 - s)).eventually_lt_const (by simpa using e0)).mono fun k j q =>
      (dist_comm _ _).trans_lt ((dist_le_of_le_geometric_of_tendsto s _ p1 (d q) (t q) k).trans_lt j))
  exact ⟨⟨v.continuous (.of_forall fun k => (c k).1), fun l y => le_of_tendsto' (tendsto_iteratedDifference t l y).norm fun k => (c k).2 l y⟩, fun k q =>
    ((dist_eq_norm _ _).symm.trans_le (dist_le_of_le_geometric_of_tendsto s _ p1 (d q) (t q) k)).trans_eq (by ring)⟩
end ProPGrothendieck.HyperbolicCurves
