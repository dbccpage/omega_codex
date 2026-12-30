import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
noncomputable section
namespace ArtinSoluble.L.Op.Ker
open Loc
variable {K F E E' X Y S : Type} [Field K] [Field F] [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  {ι : K →+* F} {f : X → E} {a : X → F}

variable (ι f) in
def fac : Submodule F (X → F) where
  carrier := {a | ∃ L : E →ₛₗ[ι] F, ∀ x, L (f x) = a x}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := fun ⟨L, h⟩ ⟨L', h'⟩ => ⟨L + L', by simp [h, h']⟩
  smul_mem' := fun c _ ⟨L, h⟩ => ⟨c • L, by simp [h]⟩

variable (K f) in
theorem exists_coord : ∃ G : E →ₗ[K] X →₀ K, ∀ x, Finsupp.linearCombination K f (G (f x)) = f x := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K f).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, rfl⟩ := g.exists_extend
  exact ⟨G, fun x => congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, .single x 1, by simp⟩)⟩

theorem fac_of_rel (h : ∀ (s : Finset X) (c : X → K), ∑ x ∈ s, c x • f x = 0 → ∑ x ∈ s, ι (c x) * a x = 0) : a ∈ fac ι f := by
  letI : Module K F := .compHom F ι
  obtain ⟨G, hG⟩ := exists_coord K f
  let L := Finsupp.linearCombination K a ∘ₗ G
  refine ⟨⟨L.toAddHom, L.map_smul⟩, fun x => ?_⟩
  have this (c : X →₀ K) : Finsupp.linearCombination K f c = 0 → Finsupp.linearCombination K a c = 0 := h c.support c
  simpa [L, hG, sub_eq_zero] using this (G (f x) - .single x 1)

theorem fac_rel (h : a ∈ fac ι f) {s : Finset Y} {c : Y → K} {x : Y → X} (e : ∑ i ∈ s, c i • f (x i) = 0) :
    ∑ i ∈ s, ι (c i) * a (x i) = 0 := by
  obtain ⟨L, h⟩ := h
  simpa [h] using congrArg L e

theorem fac_comp (h : a ∈ fac ι f) (x : Y → X) : a ∘ x ∈ fac ι (f ∘ x) := h.imp fun _ h _ => h _

theorem fac_linear (f : E' →ₗ[K] E) (hf : Function.Injective f) {a : E' → F} (add : ∀ x y, a (x + y) = a x + a y)
    (smul : ∀ (c : K) x, a (c • x) = ι c * a x) : a ∈ fac ι f := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  exact ⟨LinearMap.comp (⟨⟨a, add⟩, smul⟩ : E' →ₛₗ[ι] F) g, fun x => congrArg a (LinearMap.congr_fun hg x)⟩

theorem fac_prod (f : X → S → K) (g : Y → E) (a : X → Y → F) (h : ∀ y, (a · y) ∈ fac ι f) (h' : ∀ x, a x ∈ fac ι g) :
    (fun z : X × Y => a z.1 z.2) ∈ fac ι fun (z : X × Y) s => f z.1 s • g z.2 := by
  classical
  obtain ⟨G, hG⟩ := exists_coord K g
  refine fac_of_rel fun s c e => ?_
  obtain ⟨t, ht⟩ : ∃ t, ∀ z ∈ s, (G (g z.2)).support ⊆ t := ⟨_, Finset.biUnion_subset.1 subset_rfl⟩
  have this (z) (hz : z ∈ s) : ι (c z) * a z.1 z.2 = ∑ y ∈ t, ι (c z * G (g z.2) y) * a z.1 y := by
    obtain ⟨L, hL⟩ := h' z.1
    conv_lhs => rw [← hL, ← hG, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (ht z hz) _ (by simp)]
    simp [hL, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => fac_rel (h y) (funext fun u => ?_)
  simpa [mul_assoc, mul_comm (f _ u)] using congrArg (fun v => G (v u) y) e

variable (X) in
def cc [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {Ψ | IsCc Ψ}
  zero_mem' := ⟨.const 0, .zero⟩
  add_mem' h k := ⟨h.smooth.add k.smooth, h.compact.add k.compact⟩
  smul_mem' c _ h := ⟨h.smooth.comp (c * ·), h.compact.comp_left (mul_zero c)⟩

variable [MetricSpace X] {Ψ : X → ℂ}

theorem exists_radius (h : IsCc Ψ) : ∃ r > 0, ∀ x y, dist x y ≤ r → Ψ x = Ψ y := by
  obtain ⟨r, hr, H⟩ := lebesgue_number_lemma_of_metric h.compact h.smooth.isOpen_fiber fun x _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  have k (x y) (d : dist x y ≤ r / 2) (n : Ψ y ≠ 0) : Ψ x = Ψ y := (H y (subset_closure n)).elim fun c hc =>
    Eq.trans (hc (d.trans_lt (half_lt_self hr))) (Eq.symm (hc (Metric.mem_ball_self hr)))
  refine ⟨_, half_pos hr, fun x y d => ?_⟩
  have := k x y d; have := k y x (by rwa [dist_comm])
  grind

def ind (r : ℝ) (a x : X) : ℂ := if dist x a ≤ r then 1 else 0

variable [IsUltrametricDist X]

theorem isCc_ind [ProperSpace X] {r : ℝ} (hr : 0 < r) (a : X) : IsCc (ind r a) := by
  refine ⟨?_, .intro (isCompact_closedBall a r) fun _ h => if_neg h⟩
  convert (LocallyConstant.charFn ℂ (IsUltrametricDist.isClopen_closedBall a hr.ne')).isLocallyConstant
  ext; simp [ind, LocallyConstant.coe_charFn, Set.indicator]

theorem mem_span_ind (h : IsCc Ψ) : ∃ r > 0, Ψ ∈ Submodule.span ℂ (Set.range (ind r)) := by
  obtain ⟨r, hr, H⟩ := exists_radius h
  obtain ⟨s, -, fin, cov⟩ := finite_cover_balls_of_compact h.compact hr
  replace cov (x) (n : Ψ x ≠ 0) : ∃ a ∈ s, dist x a < r := by simpa using cov (subset_closure n)
  refine ⟨r, hr, ?_⟩
  clear h
  induction s, fin using Set.Finite.induction_on generalizing Ψ with
  | empty => simp [show Ψ = 0 from funext (by simpa using cov)]
  | @insert a s _ _ ih =>
    refine (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ (Ψ a) (Submodule.subset_span (Set.mem_range_self a)))).1
      (ih (fun x y d => ?_) fun x n => ?_)
    · have : dist x a ≤ r ↔ dist y a ≤ r := ⟨fun e => (dist_triangle_max y x a).trans (max_le (by rwa [dist_comm]) e),
        fun e => (dist_triangle_max x y a).trans (max_le d e)⟩
      simp [ind, this, H x y d]
    · by_cases d : dist x a ≤ r
      · simp [ind, d, H x a d] at n
      · simpa [mt le_of_lt d] using cov x (by simpa [ind, d] using n)

end ArtinSoluble.L.Op.Ker
