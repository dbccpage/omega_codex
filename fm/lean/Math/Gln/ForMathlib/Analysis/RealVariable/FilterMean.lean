import Gln.ForMathlib.Analysis.Normed.MarkovKakutani

open Topology

namespace Filter

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ}

variable (l) in
structure IsGeneralizedLimit (μ : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop where
  map_const : ∀ a, μ (fun _ => a) = a
  mono : ∀ {f g}, l.BoundedAtFilter (g - f) → f ≤ᶠ[l] g → μ f ≤ μ g

theorem Eventually.boundedAtFilter {a b} (mem : ∀ᶠ i in l, f i ∈ Set.Icc a b) :
    l.BoundedAtFilter f :=
  .of_bound (max |a| |b|) <| mem.mono fun _ ⟨lower, upper⟩ => by
    simpa using abs_le_max_abs_abs lower upper

theorem IsGeneralizedLimit.mem_Icc {μ : (ι → ℝ) →ₗ[ℝ] ℝ} (hμ : l.IsGeneralizedLimit μ) {a b}
    (mem : ∀ᶠ i in l, f i ∈ Set.Icc a b) : μ f ∈ Set.Icc a b := by
  rw [← hμ.map_const a, ← hμ.map_const b]
  exact ⟨hμ.mono (mem.boundedAtFilter.sub (const_boundedAtFilter l a)) (mem.mono fun _ => And.left),
    hμ.mono ((const_boundedAtFilter l b).sub mem.boundedAtFilter) (mem.mono fun _ => And.right)⟩

theorem IsGeneralizedLimit.apply_eq_of_tendsto_sub_zero {μ : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hμ : l.IsGeneralizedLimit μ) (h : Tendsto (f - g) l (𝓝 0)) : μ f = μ g := by
  rw [← sub_eq_zero, ← map_sub, ← abs_nonpos_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => abs_le.2 ?_
  exact hμ.mem_Icc (h.eventually (Icc_mem_nhds (neg_neg_of_pos hε) hε))

theorem exists_isGeneralizedLimit_nonneg_invariant {A : Type*} {T : A → ι → ι}
    (comm : ∀ a b, (T a).Commute (T b)) (keeps : ∀ a, Tendsto (T a) l l) (C : AddSubmonoid (ι → ℝ))
    (closed : ∀ a, ∀ c ∈ C, c ∘ T a ∈ C) (hC : ∀ c ∈ C, ∃ᶠ i in l, -1 < c i) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (∀ c ∈ C, l.BoundedAtFilter c → 0 ≤ μ c) ∧
      ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f := by
  let E := l.boundedFilterSubmodule ℝ (β := ℝ)
  let R (g f : E) (x : ℝ) := ∃ c ∈ C, ∀ᶠ i in l, g.1 i + c i ≤ f.1 i + x
  have of_le {g f : E} {x} (le : ∀ᶠ i in l, g.1 i ≤ f.1 i + x) : R g f x :=
    ⟨0, zero_mem _, by simpa⟩
  have bound (g : E) : ∃ B, ∀ᶠ i in l, |g.1 i| ≤ B := by
    simpa using Asymptotics.isBigO_iff.1 g.2
  have prices : IsIncrementBoundRelationPrice R :=
    { trans := fun ⟨c, hc, le⟩ ⟨c', hc', le'⟩ =>
        ⟨c + c', add_mem hc hc', (le.and le').mono fun i le => by simp; linarith⟩
      add_right := fun ⟨c, hc, le⟩ _ => ⟨c, hc, le.mono fun i le => by simp; linarith⟩
      add_right_comm _ _ _ := of_le (by simp [add_right_comm])
      zero_add _ := ⟨of_le (by simp), of_le (by simp)⟩
      from_zero g := (bound g).imp fun B hB => of_le (hB.mono fun i => by simpa using le_of_abs_le)
      to_zero g := (bound g).imp fun B hB =>
        of_le (hB.mono fun i hi => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le hi))
      bddBelow := ⟨-1, fun x ⟨c, hc, le⟩ => by
        obtain ⟨i, lt, le : 0 + c i ≤ 0 + x⟩ := ((hC c hc).and_eventually le).exists
        linarith⟩ }
  let pull (a) (f : E) : E := ⟨f.1 ∘ T a, f.2.comp_tendsto (keeps a)⟩
  have kept (a) {g f x} : R g f x → R (pull a g) (pull a f) x :=
    fun ⟨c, hc, le⟩ => ⟨c ∘ T a, closed a c hc, (keeps a).eventually le⟩
  let S (a) : (E → ℝ) →L[ℝ] E → ℝ := .pi fun f => .proj (pull a f)
  have maps (a) : Set.MapsTo (S a) (additiveValues R) (additiveValues R) := fun ν ⟨hν, additive⟩ =>
    ⟨⟨hν.1, fun f g x price => hν.2 _ _ x (kept a price)⟩,
      fun f g => additive (pull a f) (pull a g)⟩
  obtain ⟨ν, ⟨hν, additive⟩, fixed⟩ :=
    prices.isCompact_additiveValues.exists_forall_apply_eq_of_commute convex_additiveValues
      prices.additiveValues_nonempty S maps fun a b ν _ => funext fun f =>
        congrArg ν (Subtype.ext (congrArg (f.1 ∘ ·) (comm a b).comp_eq))
  have homogeneous (t : ℝ) (f : E) : ν (t • f) = t * ν f := by
    obtain ⟨B, hB⟩ := bound f
    let line : ℝ →+ ℝ := .mk' (ν <| · • f) fun _ _ => by simp only [add_smul, additive _ _]
    have near (s t : ℝ) : ∀ᶠ i in l, s * f.1 i ≤ t * f.1 i + B * |s - t| := hB.mono fun i hi => by
      grw [← sub_le_iff_le_add', ← sub_mul, le_abs_self (_ * _), abs_mul, hi, mul_comm]
    have lipschitz :=
      LipschitzWith.of_le_add_mul' (f := line) B fun s t => hν.2 _ _ _ (of_le (near s t))
    simpa [line] using map_real_smul line lipschitz.continuous t 1
  obtain ⟨μ, extension⟩ := (⟨⟨ν, additive⟩, homogeneous⟩ : E →ₗ[ℝ] ℝ).exists_extend
  obtain rfl : (μ ·.1) = ν := funext fun f => congr($extension f)
  have lower (f bounded x) (price : R 0 ⟨f, bounded⟩ x) : 0 ≤ μ f + x := by
    simpa using hν.2 _ 0 x price
  have limit : l.IsGeneralizedLimit μ :=
    { map_const a := by
        have le (a) : a ≤ μ fun _ => a := by
          simpa using! lower _ (const_boundedAtFilter l a) (-a) (of_le (by simp))
        exact le_antisymm (by simpa [← Pi.neg_def] using le (-a)) (le a)
      mono bounded le := by simpa using lower _ bounded 0 (of_le (by simpa)) }
  exact ⟨μ, limit, fun c hc bounded => by simpa using lower c bounded 0 ⟨c, hc, by simp⟩,
    fun a f bounded => congrFun (fixed a) ⟨f, bounded⟩⟩

end Filter
