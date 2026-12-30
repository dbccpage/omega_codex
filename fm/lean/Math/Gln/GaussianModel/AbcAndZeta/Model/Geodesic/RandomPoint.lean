import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.LogBounds
later_mathlib

open Filter MeasureTheory Real

namespace Tensor

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {P : Type}

abbrev RandomPoint (P : Type) : Type := SimpleFunc ℝ P

namespace RandomPoint

def of (p : P) : RandomPoint P := .const ℝ p

@[simp] theorem of_apply (p : P) (ω) : of p ω = p := rfl

noncomputable def along (a b : P) (r : ℝ) : RandomPoint P :=
  .piecewise {ω | Int.fract ω < r} (by measurability) (of b) (of a)

theorem along_apply (a b : P) (r ω) : along a b r ω = if Int.fract ω < r then b else a := by
  simp [along, Set.piecewise]

@[simp] theorem along_zero (a b : P) : along a b 0 = of a := by
  simp [along, (Int.fract_nonneg _).not_gt]

@[simp] theorem along_one (a b : P) : along a b 1 = of b := by simp [along, Int.fract_lt_one]

@[simp] theorem along_self (a : P) (r) : along a a r = of a := SimpleFunc.piecewise_same ..

noncomputable def mean : RandomPoint ℝ →+ ℝ :=
  .mk' (∫ ω in Set.Ico 0 1, · ω) fun x y =>
    integral_add x.integrable_of_isFiniteMeasure y.integrable_of_isFiniteMeasure

theorem mean_of (x : ℝ) : mean (of x) = x := (integral_const x).trans (by simp)

theorem exists_le_mean (x : RandomPoint ℝ) : ∃ ω, x ω ≤ mean x :=
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  exists_le_integral x.integrable_of_isFiniteMeasure

theorem mean_along (s t : ℝ) {r} (hr : r ∈ Set.Icc 0 1) :
    mean (along s t r) = (1 - r) * s + r * t :=
  calc _ = ∫ ω in Set.Ico 0 1, s + (Set.Iio r).indicator (fun _ => t - s) ω :=
        setIntegral_congr_fun measurableSet_Ico fun ω hω => by
          by_cases ω < r <;> simp [along_apply, Int.fract_eq_self.2 hω, *]
    _ = s + r * (t - s) := by
        rw [integral_add (by simp) ((integrable_const _).indicator measurableSet_Iio)]
        simp [Set.inter_comm, hr.1, hr.2]
    _ = _ := by ring

end RandomPoint

namespace Functional

open RandomPoint

variable {F : Functional K P} {γ : ℝ → P} {r u w : ℝ} {p c q : P}

variable (F) in
structure IsMeanExtension (G : Functional K (RandomPoint P)) : Prop where
  comap_eq : G.comap of = F
  le_exp_mean (a) (x : RandomPoint ℝ) : (∀ ω, F.comap (· ω) a ≤ exp (x ω)) → G a ≤ exp (mean x)

omit [ValuedDomainWithHeight K] in
theorem _root_.Tensor.Classes.finite_range_push (a : Classes K (RandomPoint P)) :
    (Set.range fun ω => a.push (· ω)).Finite := by
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  refine ((Set.Finite.pi' fun X : Q => X.1.finite_range).image
    (.push · (classOf T.partitions T.weight))).subset (Set.range_subset_iff.2 fun ω => ?_)
  exact ⟨(·.1 ω), by simp, (Classes.push_push _ (fun X : RandomPoint P => X ω) _).symm⟩

variable (K P) in
def outcome (ω : ℝ) : Classes K (RandomPoint P) × RandomPoint ℝ →+ Classes K P × ℝ :=
  (Classes.push (· ω)).prodMap (.mk' (· ω) fun _ _ => rfl)

variable (F) in
noncomputable def meanLogBounds : AddSubmonoid (Classes K (RandomPoint P) × ℝ) :=
  (⨅ ω, F.logBounds.comap (outcome K P ω)).map ((AddMonoidHom.id _).prodMap mean)

theorem mem_meanLogBounds {a} {x : RandomPoint ℝ} (h : ∀ ω, F.comap (· ω) a ≤ exp (x ω)) :
    (a, mean x) ∈ F.meanLogBounds := ⟨(a, x), AddSubmonoid.mem_iInf.2 h, rfl⟩

open scoped Pointwise in
theorem le_exp_of_mem_impliedBounds {b x} (cost : (.push of b, x) ∈ impliedBounds F.meanLogBounds) :
    F b ≤ exp x := by
  obtain ⟨B, goods, hB, hull⟩ := Set.exists_subset_image_finite_and.1 cost
  let C := ⋃ q ∈ B, Set.range (outcome K P · q)
  have finite : C.Finite := hB.biUnion fun q _ =>
    (q.1.finite_range_push.prod q.2.finite_range).subset (Set.range_pair_subset ..)
  have outcomes (ω) (k : ℕ) : outcome K P ω '' (k • B) ⊆ k • C := by
    rw [Set.image_nsmul]
    gcongr
    exact Set.forall_mem_image.2 fun q hq => Set.mem_biUnion hq ⟨ω, rfl⟩
  have cheap (k : ℕ) (q) (hq : q ∈ k • B) :
      ∃ r, r ∘ of = id ∧ ∃ y ≤ mean q.2, (q.1.push r, y) ∈ k • C := by
    obtain ⟨ω, le⟩ := exists_le_mean q.2
    exact ⟨(· ω), rfl, q.2 ω, le, outcomes ω k ⟨q, hq, rfl⟩⟩
  have below : (.push id b, x) ≼ C := by
    refine ⟨C, le_rfl, finite, fun ε hε => (hull ε hε).reposition fun k => ?_⟩
    rw [← Set.image_nsmul]
    exact Set.forall_mem_image.2 (cheap k)
  have bounds : C ⊆ F.logBounds :=
    Set.iUnion₂_subset fun q hq => Set.range_subset_iff.2 (AddSubmonoid.mem_iInf.1 (goods hq))
  simpa using F.obeys.le_exp below bounds

variable (F) in
theorem exists_isMeanExtension : ∃ G, F.IsMeanExtension G := by
  have const {a x} (h : ∀ ω, F.comap (· ω) a ≤ exp x) : (a, x) ∈ F.meanLogBounds :=
    mean_of x ▸ mem_meanLogBounds h
  have finite (a) : ∃ x, (a, x) ∈ impliedBounds F.meanLogBounds := by
    obtain ⟨b, le⟩ : ∃ b, ∀ ω, F.comap (· ω) a ≤ b := by
      simpa using! (a.finite_range_push.image F).exists_le
    exact ⟨log b, le_impliedBounds (const fun ω => (le ω).trans (le_exp_log b))⟩
  have old (q) (le : q ∈ F.logBounds) : (.push of q.1, q.2) ∈ F.meanLogBounds :=
    const (by simpa [Function.comp_def])
  have sharp (q : Classes K P × ℝ) (value : F q.1 = exp q.2) (x : ℝ)
      (cost : (.push of q.1, x) ∈ impliedBounds F.meanLogBounds) : q.2 ≤ x :=
    exp_le_exp.1 (value.ge.trans (le_exp_of_mem_impliedBounds cost))
  obtain ⟨G, obeys : F.meanLogBounds ≤ G.logBounds, -, keeps, -⟩ :=
    F.exists_comp_le finite (ι := Classes.push of) (Γ := F.logGraph) le_rfl old sharp (s := 0)
  exact ⟨G, {
    comap_eq := DFunLike.ext _ _ fun b => keeps b fun _ => id
    le_exp_mean a x h := (obeys (mem_meanLogBounds h) :) }⟩

theorem IsMeanExtension.comap_along_le {G} (hG : F.IsMeanExtension G) (hr : r ∈ Set.Icc 0 1)
    {V : Type} {a c : V → P} {x s t} (ha : F.comap a x ≤ exp s) (hc : F.comap c x ≤ exp t) :
    G.comap (fun v => along (a v) (c v) r) x ≤ exp ((1 - r) * s + r * t) := by
  rw [← mean_along s t hr]
  refine hG.le_exp_mean (.push _ x) _ fun ω => ?_
  by_cases Int.fract ω < r <;> simp [along_apply, Function.comp_def, *]

theorem IsBetween.of_le (hp : F.dist p c ≤ r * F.dist p q)
    (hq : F.dist c q ≤ (1 - r) * F.dist p q) : F.IsBetween r p c q := by
  have triangle := F.dist_triangle p c q
  constructor <;> linarith

variable (F γ) in
def IsGeodesic : Prop :=
  ∀ u w, 0 ≤ u → u ≤ w → w ≤ 1 → F.dist (γ u) (γ w) ≤ (w - u) * F.dist (γ 0) (γ 1)

namespace IsGeodesic

variable (h : F.IsGeodesic γ) (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1)
include h hu

theorem isBetween : F.IsBetween u (γ 0) (γ u) (γ 1) :=
  .of_le (by simpa using h 0 u le_rfl hu.1 hu.2) (h u 1 hu.1 hu.2 le_rfl)

include hw

theorem dist_eq : F.dist (γ u) (γ w) = |w - u| * F.dist (γ 0) (γ 1) := by
  wlog le : u ≤ w generalizing u w
  · rw [F.dist_comm, abs_sub_comm, this hw hu (le_of_not_ge le)]
  rw [abs_of_nonneg (sub_nonneg.2 le)]
  linarith [h u w hu.1 le hw.2, (h.isBetween hu).left, (h.isBetween hw).left,
    F.dist_triangle (γ 0) (γ u) (γ w)]

end IsGeodesic

variable (F) in
theorem exists_isGeodesic :
    ∃ G : Functional K (RandomPoint P), G.comap of = F ∧ ∀ a b, G.IsGeodesic (along a b) := by
  obtain ⟨G, rfl, le_exp_mean⟩ := F.exists_isMeanExtension
  refine ⟨G, rfl, fun a b u w _ le _ => ?_⟩
  let d := G.dist (of a) (of b) * log 2
  let x := along 0 d w - along 0 d u
  have apart (ω) : G.dist (of (along a b u ω)) (of (along a b w ω)) * log 2 ≤ x ω := by
    simp only [x, SimpleFunc.sub_apply, along_apply]
    split_ifs <;> first | (exfalso; linarith) | simp [d, dist_self]
  have mean_eq : mean x = (w - u) * d := by
    rw [map_sub, mean_along _ _ (by grind), mean_along _ _ (by grind)]
    ring
  have bound : G (.boolEdgeWire K (along a b u) (along a b w)) ≤ exp ((w - u) * d) :=
    mean_eq ▸ le_exp_mean _ x (by simpa using apart)
  simpa [d, ← mul_assoc, log_pos] using bound

end Functional

end Tensor
