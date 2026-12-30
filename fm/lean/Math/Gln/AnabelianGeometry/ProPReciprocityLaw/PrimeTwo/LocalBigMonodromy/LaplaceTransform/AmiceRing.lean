import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.MomentFunctionals

set_option autoImplicit false

noncomputable section

open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

namespace MainClauses.AnabelianReciprocity.ProP.Two.Laplace

variable {P K : Type} [NormedField K] {ω : P → K} {ε ε' B B' : ℝ} {f g : K⟦X⟧} {ι : Type*}

theorem IsSmooth.mono {θ : P → K} (h : IsSmooth ω ε θ) (hε : ε' ≤ ε) : IsSmooth ω ε' θ :=
  fun x y hxy => h x y (hxy.trans hε)

theorem isSmooth_const (ω : P → K) (ε : ℝ) (c : K) : IsSmooth ω ε fun _ => c := fun _ _ _ => rfl

theorem apply_one_eq_zero [Group P] (hω : ∀ x y, ω (x * y) = ω x + ω y) : ω 1 = 0 := by
  simpa using hω 1 1

theorem apply_div [Group P] (hω : ∀ x y, ω (x * y) = ω x + ω y) (x y : P) :
    ω (x / y) = ω x - ω y := by
  rw [eq_sub_iff_add_eq, ← hω, div_mul_cancel]

variable [CharZero K]

theorem IsExpansion.momentBound {F : P →₀ K⟦X⟧} (h : IsExpansion ω ε B f F) (y : P) :
    MomentBound ε B (F y) := h.norm_le y

theorem IsExpansion.mono {F : P →₀ K⟦X⟧} (h : IsExpansion ω ε B f F) (h0 : 0 ≤ ε) (hε : ε ≤ ε')
    (hB : B ≤ B') : IsExpansion ω ε' B' f F :=
  ⟨h.sum_eq, fun y => (h.momentBound y).mono h0 hε hB⟩

theorem MomentBound.isExpansion (h : MomentBound ε B g) (ω : P → K) (y : P) :
    IsExpansion ω ε B (expSeries (ω y) * g) (Finsupp.single y g) := by
  classical
  refine ⟨by simp, fun x => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs
  exacts [h, h.zero]

theorem IsExpansion.smul {F : P →₀ K⟦X⟧} (h : IsExpansion ω ε B f F) (c : K) :
    IsExpansion ω ε (‖c‖ * B) (c • f) (c • F) :=
  ⟨by simp [Finsupp.sum_smul_index', ← h.sum_eq, Finsupp.smul_sum],
    fun y => (h.momentBound y).smul c⟩

theorem MomentBound.hasBound_expSeries_mul (h : MomentBound ε B g) (ω : P → K) (y : P) :
    HasBound ω ε B (expSeries (ω y) * g) := ⟨_, h.isExpansion ω y⟩

theorem HasBound.nonneg [Nonempty P] (h : HasBound ω ε B f) : 0 ≤ B :=
  (h.choose_spec.momentBound (Classical.arbitrary P)).nonneg

theorem HasBound.mono (h : HasBound ω ε B f) (h0 : 0 ≤ ε) (hε : ε ≤ ε') (hB : B ≤ B') :
    HasBound ω ε' B' f := h.imp fun _ h => h.mono h0 hε hB

theorem hasBound_zero (hε : 0 ≤ ε) (hB : 0 ≤ B) : HasBound ω ε B 0 :=
  ⟨0, by simp, fun _ => momentBound_zero hε hB⟩

theorem HasBound.smul (h : HasBound ω ε B f) (c : K) : HasBound ω ε (‖c‖ * B) (c • f) :=
  ⟨_, h.choose_spec.smul c⟩

theorem HasBound.C_mul (h : HasBound ω ε B f) (c : K) : HasBound ω ε (‖c‖ * B) (C c * f) :=
  smul_eq_C_mul f c ▸ h.smul c

theorem HasBound.neg (h : HasBound ω ε B f) : HasBound ω ε B (-f) := by simpa using h.smul (-1)

theorem hasBound_expSeries (hε : 0 ≤ ε) (y : P) : HasBound ω ε 1 (expSeries (ω y)) := by
  simpa using (momentBound_C hε (1 : K)).hasBound_expSeries_mul ω y

theorem isAnalytic_zero_powerSeries : IsAnalytic ω 0 := fun _ hε => ⟨0, hasBound_zero hε.le le_rfl⟩

theorem isAnalytic_expSeries (y : P) : IsAnalytic ω (expSeries (ω y)) :=
  fun _ hε => ⟨1, hasBound_expSeries hε.le y⟩

theorem IsAnalytic.smul (h : IsAnalytic ω f) (c : K) : IsAnalytic ω (c • f) :=
  fun ε hε => ⟨_, (h ε hε).choose_spec.smul c⟩

theorem IsAnalytic.neg (h : IsAnalytic ω f) : IsAnalytic ω (-f) := by simpa using h.smul (-1)

section Group

variable [Group P] (hω : ∀ x y, ω (x * y) = ω x + ω y)
include hω

theorem MomentBound.hasBound (h : MomentBound ε B f) : HasBound ω ε B f := by
  simpa [apply_one_eq_zero hω] using h.hasBound_expSeries_mul ω 1

theorem hasBound_C (hε : 0 ≤ ε) (c : K) : HasBound ω ε ‖c‖ (C c) := (momentBound_C hε c).hasBound hω

theorem hasBound_one (hε : 0 ≤ ε) : HasBound ω ε 1 1 := by simpa using hasBound_C hω hε 1

theorem hasBound_X (hε : 0 < ε) : HasBound ω ε ε⁻¹ X := (momentBound_X hε).hasBound hω

theorem hasBound_expSeries_sub_one (hε : 0 < ε) {a : K} (h : ‖a‖ ≤ ε) :
    HasBound ω ε (‖a‖ / ε) (expSeries a - 1) := (momentBound_expSeries_sub_one hε h).hasBound hω

theorem isAnalytic_C (c : K) : IsAnalytic ω (C c) := fun _ hε => ⟨_, hasBound_C hω hε.le c⟩

theorem isAnalytic_one : IsAnalytic ω 1 := fun _ hε => ⟨_, hasBound_one hω hε.le⟩

theorem isAnalytic_X : IsAnalytic ω X := fun _ hε => ⟨_, hasBound_X hω hε⟩

end Group

variable [IsUltrametricDist K]

theorem IsExpansion.add {F G : P →₀ K⟦X⟧} (hf : IsExpansion ω ε B f F)
    (hg : IsExpansion ω ε B g G) : IsExpansion ω ε B (f + g) (F + G) :=
  ⟨by rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), hf.sum_eq, hg.sum_eq],
    fun y => (hf.momentBound y).add (hg.momentBound y)⟩

theorem HasBound.add (hf : HasBound ω ε B f) (hg : HasBound ω ε B g) : HasBound ω ε B (f + g) :=
  ⟨_, hf.choose_spec.add hg.choose_spec⟩

theorem HasBound.sub (hf : HasBound ω ε B f) (hg : HasBound ω ε B g) : HasBound ω ε B (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem hasBound_sum (hε : 0 ≤ ε) (hB : 0 ≤ B) {S : Finset ι} {f : ι → K⟦X⟧}
    (h : ∀ i ∈ S, HasBound ω ε B (f i)) : HasBound ω ε B (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => HasBound.add) (hasBound_zero hε hB) h

theorem IsAnalytic.add (hf : IsAnalytic ω f) (hg : IsAnalytic ω g) : IsAnalytic ω (f + g) :=
  fun ε hε => by
    obtain ⟨B, hB⟩ := hf ε hε
    obtain ⟨B', hB'⟩ := hg ε hε
    exact ⟨max B B', (hB.mono hε.le le_rfl (le_max_left _ _)).add
      (hB'.mono hε.le le_rfl (le_max_right _ _))⟩

theorem IsAnalytic.sub (hf : IsAnalytic ω f) (hg : IsAnalytic ω g) : IsAnalytic ω (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem isAnalytic_sum {S : Finset ι} {f : ι → K⟦X⟧} (h : ∀ i ∈ S, IsAnalytic ω (f i)) :
    IsAnalytic ω (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IsAnalytic.add) isAnalytic_zero_powerSeries h

variable [Group P]

@[elab_as_elim]
theorem HasBound.induction {motive : K⟦X⟧ → Prop} (h : HasBound ω ε B f)
    (single : ∀ y g, MomentBound ε B g → motive (expSeries (ω y) * g))
    (add : ∀ f g, HasBound ω ε B f → HasBound ω ε B g → motive f → motive g → motive (f + g)) :
    motive f := by
  obtain ⟨F, hF⟩ := h
  have h (y g) (hg : MomentBound ε B g) := And.intro (hg.hasBound_expSeries_mul ω y) (single y g hg)
  rw [← hF.sum_eq]
  exact (Finset.sum_induction _ (fun f => HasBound ω ε B f ∧ motive f)
    (fun f g hf hg => ⟨hf.1.add hg.1, add f g hf.1 hg.1 hf.2 hg.2⟩)
    (by simpa using h 1 0 (hF.momentBound 1).zero) fun y _ => h y _ (hF.momentBound y)).2

theorem HasBound.momentBound (h : HasBound ω ε B f) (h0 : 0 ≤ ε) {R : ℝ} (hε : ε ≤ R)
    (hR : ∀ y, ‖ω y‖ ≤ R) : MomentBound R B f := by
  refine h.induction (fun y g hg => ?_) fun _ _ _ _ => MomentBound.add
  simpa using (momentBound_expSeries (hR y)).mul (hg.mono h0 hε le_rfl)

theorem tendsto_zero_of_hasBound [TopologicalSpace P] [CompactSpace P] (hc : Continuous ω)
    (hε : 0 ≤ ε) {l : Filter ι} {u : ι → K⟦X⟧} {b : ι → ℝ}
    (h : ∀ᶠ k in l, HasBound ω ε (b k) (u k)) (hb : Tendsto b l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  obtain ⟨R, hR⟩ := (isCompact_range hc).isBounded.exists_norm_le
  refine tendsto_iff_moment.2 fun n => ?_
  rw [moment_zero]
  exact squeeze_zero_norm' (h.mono fun k hk => hk.momentBound hε (le_max_left ε R)
    (fun y => le_max_of_le_right (hR _ ⟨y, rfl⟩)) n) (by simpa using hb.mul_const (max ε R ^ n))

theorem HasBound.rescale_map (h : HasBound ω ε B f) {σ : K →+* K} (hσ : ∀ x, ‖σ x‖ = ‖x‖) {u : K}
    (hu : ‖u‖ = 1) (hτ : ∀ y, u * σ (ω y) ∈ Set.range ω) :
    HasBound ω ε B (rescale u (PowerSeries.map σ f)) := by
  refine h.induction (fun y g hg => ?_) fun _ _ _ _ hf hg => by simpa only [map_add] using hf.add hg
  obtain ⟨z, hz⟩ := hτ y
  rw [map_mul, map_mul, map_expSeries_eq_expSeries_apply, rescale_expSeries_eq_expSeries_mul, ← hz]
  exact MomentBound.hasBound_expSeries_mul (fun n => by simpa [moment, hσ, hu] using hg n) ω z

theorem IsAnalytic.rescale_map (h : IsAnalytic ω f) {σ : K →+* K} (hσ : ∀ x, ‖σ x‖ = ‖x‖) {u : K}
    (hu : ‖u‖ = 1) (hτ : ∀ y, u * σ (ω y) ∈ Set.range ω) :
    IsAnalytic ω (rescale u (PowerSeries.map σ f)) :=
  fun ε hε => (h ε hε).imp fun _ h => h.rescale_map hσ hu hτ

variable (hω : ∀ x y, ω (x * y) = ω x + ω y)
include hω

theorem HasBound.mul (hf : HasBound ω ε B f) (hg : HasBound ω ε B' g) :
    HasBound ω ε (B * B') (f * g) := by
  refine hf.induction (fun x u hu => ?_) fun _ _ _ _ h h' => by rw [add_mul]; exact h.add h'
  refine hg.induction (fun y v hv => ?_) fun _ _ _ _ h h' => by rw [mul_add]; exact h.add h'
  rw [mul_mul_mul_comm, ← expSeries_add_eq_mul, ← hω]
  exact (hu.mul hv).hasBound_expSeries_mul ω _

theorem HasBound.pow (hf : HasBound ω ε B f) (hε : 0 ≤ ε) (n : ℕ) :
    HasBound ω ε (B ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using hasBound_one hω hε
  | succ n ih => simpa only [pow_succ] using ih.mul hω hf

theorem IsAnalytic.mul (hf : IsAnalytic ω f) (hg : IsAnalytic ω g) : IsAnalytic ω (f * g) :=
  fun ε hε => ⟨_, (hf ε hε).choose_spec.mul hω (hg ε hε).choose_spec⟩

def amiceRing : Subalgebra K K⟦X⟧ where
  carrier := {f | IsAnalytic ω f}
  mul_mem' := IsAnalytic.mul hω
  add_mem' := IsAnalytic.add
  algebraMap_mem' := isAnalytic_C hω

@[simp]
theorem mem_amiceRing : f ∈ amiceRing hω ↔ IsAnalytic ω f := Iff.rfl

end MainClauses.AnabelianReciprocity.ProP.Two.Laplace
