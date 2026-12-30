import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.PencilQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.ComplexTransfer

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout)
open scoped NNReal

variable {V V' V'' : Values} {s s' : ℝ≥0} {γ δ η η' : ℝ}

section
variable {A : Type} {C : ℝ≥0} {X : Words.Ops A V} {Y : Words.Ops A V'}

theorem eventually_onto (h : Onto .univ δ ((s : ℝ) • X.type) Y.type) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ φ : (W.ops V s).obj X.spaces ⟶ (W.ops V' 1).obj Y.spaces,
    len (cokernel φ) ≤ δ ∧ isoError φ ≤ s * X.space.len - Y.space.len + 2 * δ := by
  filter_upwards [eventually_hom (X := X.spaces) (Y := Y.spaces) (s := s) (s' := 1) (η := s * X.space.len - Y.space.len + δ) fun p => by
    have := h p; rw [typeOf_spaces, typeOf_spaces]; simp at this ⊢; linarith, eventually_unit V s, eventually_unit V' 1] with W ⟨φ, l⟩ a b
  refine ⟨φ, ?_⟩
  rw [isoError_eq, len_cokernel, Ops.rank_eq]
  simp only [Ops.len_eq, len_obj (W.J V s), len_obj (W.J V' 1), a, b, len_toSpace, NNReal.coe_one] at l ⊢
  constructor <;> linarith

theorem eventually_near (h : Words.Near .univ δ ((s : ℝ) • X.type) Y.type) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ φ : (W.ops V s).obj X.spaces ⟶ (W.ops V' 1).obj Y.spaces, isoError φ ≤ 3 * δ :=
  (eventually_onto h.1).mono fun _ ⟨φ, _, _⟩ => ⟨φ, by have := h.2; simp at this; linarith⟩

theorem Family.le_of_onto (f : Family A C) (h : Onto .univ δ ((s : ℝ) • X.type) Y.type) : f.limit.c V' Y.spaces ≤ s * f.limit.c V X.spaces + C * δ :=
  le_of_tendsto_of_tendsto (f.tendsto_one V' _) ((f.tendsto V s _).add_const _) <| (eventually_onto h).mono fun W ⟨φ, l, _⟩ =>
    ((f.sylvester W.U).le_add φ).trans (add_le_add le_rfl ((f.le ..).trans (mul_le_mul_of_nonneg_left l C.2)))

end

variable {G B S K Λ Γ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Fintype K] {𝓐 : Set (FreeRing (Sym A))}

variable (A) in
structure Part : Type 1 where
  D : Support A
  t (V : Values) : 𝔸.Mod V.R → ℝ
  test (V : Values) : D.IsTest (t V)

namespace Part
variable (P P' : Part A) {F : 𝔸.Mod V.R} {Z : Ops (Sym A) (Spaces V.R)}

def family : Family (Sym A) (.mk (huge r) huge_pos.le) := ⟨fun V => P.D.length (P.t V), fun V => (P.test V).isSylvester, fun V => (P.test V).length_le⟩

def expectedLength (F : 𝔸.Mod V.R) : ℝ := (charge P.D.h F).re + limitTest P.t V F

theorem abs_le (n : P.D.Near Z.e F η) : |P.family.limit.c V Z - P.expectedLength F| ≤ huge r * η :=
  le_of_tendsto ((P.family.tendsto_one V Z).sub ((tendsto_test P.test n.has).const_add _)).abs <| (eventually_copy F).mono fun W c => by
    simpa only [charge, c.chi, NNReal.coe_one, one_mul, family] using (c.near n).abs_le (P.test W.U)

theorem below {μ} (eq : P'.D = P.D) (pos : 0 ≤ μ) (le : ∀ V Y, P.D.Has Y → P.t V Y + huge r * μ * lean P.D.h Y ≤ P'.t V Y + μ * Transport.size P.D.h Y) :
    P.family.Below P'.family := fun V _ _ u => by simpa only [family, eq] using (P.test V).rank_le (eq ▸ P'.test V) pos (le V) u

variable (Z η) in
structure Holds (β : Bridge A) (T : ∀ V : Values, 𝔸.Mod V.R → ℝ) (w : ℝ) : Prop where
  eq : P.D.h = β.h
  close (V : Values) {Y} : P.D.Has Y → Inv β.charts Y → β.far.Has Y → |P.t V Y - T V Y| ≤ w * Transport.size P.D.h Y
  near : ∃ F, Nonempty ((β.joint P.D eq).Near Z.e F η) ∧ β.far.Has F ∧ w * Transport.size P.D.h F ≤ η

variable (𝓐 Z η η') in
def Linked (Z' : Ops (Sym A) (Spaces V'.R)) : Prop := ∃ (β : Bridge A) (T : ∀ V : Values, 𝔸.Mod V.R → ℝ), ∃ w ∈ Set.Icc 0 (huge r)⁻¹,
  (∀ V, β.far.IsTest (T V)) ∧ preservedPolynomials β ⊆ 𝓐 ∧ P.Holds η Z β T w ∧ P'.Holds η' Z' β T w

end Part

variable (P P' : K → Part A) (w : K → Λ → ℤ) {F : K → 𝔸.Mod V.R} {Z : Words.Ops (Sym A) V} {Z' : Words.Ops (Sym A) V'}

abbrev ruleOf : Words.Rule (Sym A) Λ := rule (P · |>.family) w

theorem ruleOf_C : (ruleOf P w).C = Fintype.card K * huge r := NNReal.coe_mul ..

theorem len_eq_zero (z : Z.op .row = 0) : (ruleOf P w).len Z = 0 := (rule_len ..).trans <| Finset.sum_eq_zero fun k _ => ((P k).family.limit.nonneg _).antisymm' <|
  le_of_tendsto' ((P k).family.tendsto_one V _) fun W => (Rule.size_le_len (s := (P k).D.rule _) ((P k).test W.U).cls _).trans <| by
    change _ * len (cokernel (𝟙 _ - (W.J V 1).map (spaceMap (Z.op .row)))) ≤ _; simp [len_cokernel, z]

theorem abs_len_le (n : ∀ k, (P k).D.Near Z.spaces.e (F k) η) : |(ruleOf P w).len Z - ∑ k, (P k).expectedLength (F k)| ≤ (ruleOf P w).C * η := by
  grw [rule_len, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun k _ => (P k).abs_le (n k), ruleOf_C]; simp [mul_assoc]

theorem len_le_of_near {X : Words.Ops (Sym A) V'} {Y : Words.Ops (Sym A) V''} {N : ℝ} (n : ∀ k, (P k).D.Near Z.spaces.e (F k) η) (pos : 0 ≤ N)
    (onto : Onto .univ 0 (N • Z.type) Y.type) (near : Words.Near .univ δ X.type Y.type) :
    (ruleOf P w).len X ≤ (ruleOf P w).len Y + (ruleOf P w).C * (2 * (N * η) + 3 * δ) := by
  refine ge_of_tendsto (x := 𝓝[>] N) ((((((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const η).const_mul 2).add_const _).const_mul _).const_add _)
    (eventually_nhdsWithin_of_forall fun N (l : _ < N) => ?_)
  replace onto : Onto .univ 0 (N • Z.type) Y.type := fun p => by
    have := onto p; have _ : Z.type p ≤ _ := Z.space.dim_le _; simp at this ⊢; nlinarith
  replace pos := pos.trans_lt l
  lift N to ℝ≥0 using pos.le
  rw [rule_len, rule_len, ruleOf_C, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => le_of_tendsto_of_tendsto ((P k).family.tendsto_one V' _) (((P k).family.tendsto_one V'' _).add_const _) ?_
  filter_upwards [eventually_onto onto, eventually_near (X := X) (Y := Y) (δ := δ) (s := 1) (by simpa), eventually_copy (F k) N (NNReal.coe_pos.1 pos).ne'] with W ⟨q, z, _⟩ ⟨φ, l⟩ c
  have := Preadditive.epi_of_isZero_cokernel q (len_eq_zero_iff.1 (z.antisymm (len_nonneg _)))
  have := huge_pos (r := r)
  grw [← l]; exact length_le_of_epi ((P k).test _) (c.near (n k)) q φ

theorem tied {L : Layout Γ (Sym A) Λ} {X Y : Words.Ops Γ V''} {m T U} {s s' : ℝ} (link : ∀ k, (P k).Linked η η' 𝓐 (P' k) Z.spaces Z'.spaces)
    (v : L.Valid X) (v' : L.Valid Y) (pos : 0 < γ) (p : 0 < s) (p' : 0 < s') (l : s * η ≤ γ) (l' : s' * η' ≤ γ)
    (near : Words.Near .univ γ (s • Z.type) (X.comap (L.arr m)).type) (near' : Words.Near .univ γ (s' • Z'.type) (Y.comap (L.arr m)).type)
    (long : s * (ruleOf P w).len Z ≤ (ruleOf P w).len (X.comap (L.arr m)) + γ) (long' : s' * (ruleOf P' w).len Z' ≤ (ruleOf P' w).len (Y.comap (L.arr m)) + γ)
    (sub : T ⊆ (Orders.polys {g | L.tag m g = 1} : Set (FreeRing Γ)) ∪ .range .of) (tie : X.IsApproximateGraph Y (FreeRing.map (L.arr m) '' 𝓐 ∪ T) γ U) :
    L.Tied T (10 * (Fintype.card K * huge r) * (Fintype.card K * huge r + 3) * γ) ((ruleOf P w).type L [m] X) ((ruleOf P' w).type L [m] Y) := by
  lift s to ℝ≥0 using p.le; lift s' to ℝ≥0 using p'.le
  have := huge_pos (r := r)
  have _ := mul_pos this pos
  have _ : 0 ≤ Fintype.card K * huge r * γ := by positivity
  obtain ⟨δ, e⟩ : ∃ δ, δ = (Fintype.card K * huge r + 3) * γ := ⟨_, rfl⟩
  have side {P : K → Part A} {V k β T u η} {s : ℝ≥0} {Z : Words.Ops _ V} {X : Words.Ops _ V''} (h : (P k).Holds η Z.spaces β T u) (p : 0 < s) (l : s * η ≤ γ)
      (near : Words.Near .univ γ ((s : ℝ) • Z.type) X.type) (long : s * (ruleOf P w).len Z ≤ (ruleOf P w).len X + γ) : ∀ᶠ W : LimitModel in valueSystemUltrafilter,
      (Bridge.ApproximatingLocalClass.mk _ _ h.eq ((P k).test W.U) (h.close _)).Holds ((W.ops V s).obj Z.spaces).e δ ∧ (∃ φ : (W.ops V s).obj Z.spaces ⟶ (W.ops _ 1).obj X.spaces, isoError φ ≤ δ) ∧
        (P k).family.c _ ((W.ops V s).obj Z.spaces) ≤ (P k).family.c _ ((W.ops _ 1).obj X.spaces) + δ := by
    have one := Finset.single_le_sum (fun k _ => sub_nonneg.2 ((P k).family.le_of_onto near.1)) (Finset.mem_univ k)
    rw [rule_len, rule_len] at long
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at one
    change _ + huge r * γ - _ ≤ _ + huge r * _ - _ at one
    obtain ⟨F, ⟨n⟩, far, size⟩ := h.near
    filter_upwards [eventually_copy F s, eventually_near near, ((P k).family.tendsto V s Z.spaces).eventually_lt (((P k).family.tendsto_one _ X.spaces).add_const δ) (by linarith)]
      with W c ⟨φ, _⟩ lt
    exact ⟨⟨_, ⟨nearOf (c.near n) (𝟙 _) (by rw [isoError_of_isIso]; linarith)⟩, c.has far, by grw [c.size, mul_left_comm, size]; linarith⟩, ⟨φ, by linarith⟩, lt.le⟩
  rw [show 10 * _ * _ * γ = Fintype.card K * (10 * huge r * δ) by rw [e]; ring]
  refine rule_tied w v v' sub tie fun k => ?_
  obtain ⟨β, T, u, small, test, sub, h, h'⟩ := link k
  filter_upwards [side h p l near long, side h' p' l' near' long'] with W ⟨x, ⟨φ, a⟩, b⟩ ⟨x', ⟨φ', a'⟩, b'⟩
  exact passes (b := ⟨_, _, h.eq, (P k).test W.U, h.close _⟩) (b' := ⟨_, _, h'.eq, (P' k).test W.U, h'.close _⟩) (γ := δ) (test _) small (by linarith)
    x x' φ φ' a a' b b' sub (by linarith)

end FormsAsCovers.Summit.Far.Lift.Worlds
