import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} {X C A : Type} [NormedField C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormedAlgebra C A] {M : Submonoid (X → C)} {U : Set X}

variable (p A M U) in
structure Fn where
  R : Type
  [ring : NormedCommRing R] [alg : NormedAlgebra (PadicAlgCl p) R] [algC : NormedAlgebra C R] [one : NormOneClass R]
  [ultra : IsUltrametricDist R] [complete : CompleteSpace R]
  bdd : UnifLim.Bdd M U
  ev : X → R →+* A
  lin : ∀ x, IsLin p (ev x)
  ev_const : ∀ x (c : C), ev x (algebraMap C R c) = algebraMap C A c
  hol : ∀ r, UnifLim M U (ev · r)
  surj : ∀ {f : X → A}, UnifLim M U f → ∃ r, ∀ x ∈ U, ev x r = f x
  le_norm : ∀ x r, ‖ev x r‖ ≤ ‖r‖
  norm_le : ∀ {r B}, (∀ x ∈ U, ‖ev x r‖ ≤ B) → ‖r‖ ≤ B
attribute [instance] Fn.ring Fn.algC Fn.alg Fn.one Fn.ultra Fn.complete

namespace Fn
variable (R : Fn p A M U)
theorem continuous (x : X) : Continuous (R.ev x) := AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using R.le_norm x)
theorem isHom (x : X) : IsHom p (R.ev x) := (R.lin x).isHom (R.continuous x)
@[simp] theorem ev_algebraMap (x : X) (a : PadicAlgCl p) : R.ev x (algebraMap _ _ a) = algebraMap _ _ a := R.lin x a
theorem ext {r s : R.R} (h : ∀ x ∈ U, R.ev x r = R.ev x s) : r = s :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (R.norm_le fun x hx => by simp [h x hx]))
instance [Algebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) C A] : IsScalarTower (PadicAlgCl p) C R.R :=
  .of_algebraMap_eq fun a => R.ext fun x _ => by rw [R.ev_const, R.ev_algebraMap, ← IsScalarTower.algebraMap_apply]
theorem isUnit {r : R.R} {g : X → A} (hg : UnifLim M U g) (h : ∀ x ∈ U, g x * R.ev x r = 1) : IsUnit r :=
  let ⟨s, e⟩ := R.surj hg; .of_mul_eq_one_right s (R.ext fun x hx => by simp [e x hx, h x hx])
theorem tendsto {α : Type} {l : Filter α} {f : α → R.R} {r : R.R}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ U, ‖R.ev x (f i) - R.ev x r‖ ≤ ε) : Tendsto f l (𝓝 r) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (h ε hε).mono fun _ h =>
    mem_closedBall_iff_norm.2 (R.norm_le (by simpa using h))

theorem exists_hom {S : Type} [Ring S] [TopologicalSpace S] [IsTopologicalAddGroup S] (e : X → S →+* A) (h : ∀ s, UnifLim M U (e · s))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 0, ∀ x ∈ U, ‖e x s‖ ≤ ε) : ∃ f : S →+* R.R, Continuous f ∧ ∀ s, ∀ x ∈ U, R.ev x (f s) = e x s := by
  choose f hf using fun s => R.surj (h s)
  obtain ⟨f, rfl⟩ : ∃ F : S →+* R.R, ⇑F = f := by
    refine ⟨⟨⟨⟨f, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, rfl⟩ <;> exact R.ext fun x hx => by simp [hf _ x hx]
  exact ⟨f, continuous_of_continuousAt_zero f (R.tendsto fun ε hε => (k ε hε).mono fun s h x hx => by simpa [hf _ x hx] using h x hx), hf⟩

theorem exists_char {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (δ : X → Γ →ₜ* Aˣ)
    (h : ∀ g, UnifLim M U fun x => (δ x g : A)) (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 1, ∀ x ∈ U, ‖(δ x g : A) - 1‖ ≤ ε) :
    ∃ η : Γ →ₜ* R.Rˣ, ∀ g, ∀ x ∈ U, R.ev x (η g) = δ x g := by
  choose f hf using fun s => R.surj (h s)
  obtain ⟨f, rfl⟩ : ∃ F : Γ →* R.R, ⇑F = f := by
    refine ⟨⟨⟨f, ?_⟩, fun _ _ => ?_⟩, rfl⟩ <;> exact R.ext fun x hx => by simp [hf _ x hx]
  exact ⟨⟨f.toHomUnits, Continuous.of_coeHom_comp <| continuous_of_continuousAt_one f
    (R.tendsto fun ε hε => (k ε hε).mono fun s h x hx => by simpa [hf _ x hx] using h x hx)⟩, hf⟩

def IsUniversalCharacter₂ (η : Kˣ →ₜ* R.Rˣ) (δ : X → Kˣ →ₜ* Aˣ) : Prop := ∀ x ∈ U, Spec (R.ev x) η (δ x)

theorem exists_is {δ : X → Kˣ →ₜ* Aˣ} (h : IsFam M U δ) : ∃ η, R.IsUniversalCharacter₂ η δ :=
  (R.exists_char δ h.hol h.equi).imp fun _ e x hx => ⟨R.isHom x, fun u => e u x hx⟩
end Fn

variable [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]

open scoped BoundedContinuousFunction in
variable (p A) in
theorem Fn.nonempty (hM : UnifLim.Bdd M U) (ne : U.Nonempty) : Nonempty (Fn p A M U) := by
  classical
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have := ne.to_subtype
  obtain ⟨π, hπ⟩ := (Subtype.val_injective (p := (· ∈ U))).hasLeftInverse
  let S : Subalgebra (PadicAlgCl p) (U →ᵇ A) :=
    { carrier := {f | UnifLim M U fun x => f (π x)}
      mul_mem' := fun a b => UnifLim.mul hM a b
      add_mem' := fun a b => UnifLim.add a b
      algebraMap_mem' := fun a => UnifLim.const (algebraMap _ A a) }
  let S' : Subalgebra C (U →ᵇ A) := ⟨S.toSubsemiring, fun a => UnifLim.const (algebraMap _ A a)⟩
  let _ : NormedAlgebra C S := (inferInstance : NormedAlgebra C S')
  have : IsUltrametricDist (U →ᵇ A) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun f g =>
    BoundedContinuousFunction.norm_le_of_nonempty.2 fun x =>
      (IsUltrametricDist.norm_add_le_max (f x) (g x)).trans (max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x))
  have c : IsClosed (S : Set (U →ᵇ A)) := isClosed_of_closure_subset fun f hf => UnifLim.of_approx 1 fun ε hε => by
    obtain ⟨g, hg, h⟩ := Metric.mem_closure_iff.1 hf ε hε
    exact ⟨_, hg, fun x _ => by rw [one_mul, ← dist_eq_norm]; exact (f.dist_coe_le_dist _).trans h.le⟩
  have : NormOneClass S := ⟨norm_one (α := U →ᵇ A)⟩
  have : CompleteSpace S := c.completeSpace_coe
  refine ⟨⟨S, hM, fun x => ⟨⟨⟨fun f => f.1 (π x), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun r => r.2,
    fun {f} hf => ?_, fun x r => r.1.norm_coe_le_norm _, fun {r B} h => (BoundedContinuousFunction.norm_le_of_nonempty (f := r.1)).2 fun x => ?_⟩⟩
  · obtain ⟨B, hB⟩ := hf.bdd hM
    have e (x) (hx : x ∈ U) : f (π x) = f x := congrArg (f ·.1) (hπ ⟨x, hx⟩)
    exact ⟨⟨.ofNormedAddCommGroupDiscrete (f ·.1) B fun x => hB x x.2, hf.congr fun x hx => (e x hx).symm⟩, e⟩
  · rw [← hπ x]; exact h x x.2

variable {δ : X → Kˣ →ₜ* Aˣ} {s : ∀ x, H (δ x)}

theorem IsFam.exists_fn (h : IsFam M U δ) (ne : U.Nonempty) : ∃ (R : Fn p A M U) (η : Kˣ →ₜ* R.Rˣ), R.IsUniversalCharacter₂ η δ :=
  (Fn.nonempty p A h.bdd ne).elim fun R => ⟨R, R.exists_is h⟩

theorem unifLim_empty (f : X → A) : UnifLim M ∅ f := (UnifLim.const 0).congr nofun
theorem isSec_empty (s : ∀ x, H (δ x)) : IsSec M ∅ s :=
  ⟨A, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, fun _ => .id A, 0, 1, 0, fun _ _ => ⟨0, nofun⟩, fun _ => unifLim_empty _, nofun⟩

namespace Fn.IsUniversalCharacter₂
variable {R : Fn p A M U} {η : Kˣ →ₜ* R.Rˣ} (u : R.IsUniversalCharacter₂ η δ)

theorem isSec (c : H η) (e : ∀ x hx, (u x hx).map c = s x) : IsSec M U s :=
  ⟨R.R, R.ring, R.alg, R.one, R.ultra, R.complete, R.ev, 1, η, c, R.bdd, R.hol,
    fun x hx => ⟨R.lin x, by simpa using R.le_norm x, u x hx, e x hx⟩⟩

theorem exists_sec (c : H η) : ∃ s : ∀ x, H (δ x), IsSec M U s ∧ ∀ x hx, (u x hx).map c = s x := by
  classical
  exact ⟨fun x => if hx : x ∈ U then (u x hx).map c else 0, u.isSec c fun x hx => by simp [hx], fun x hx => by simp [hx]⟩

theorem exists_cls (h : IsSec M U s) : ∃ c : H η, ∀ x hx, (u x hx).map c = s x := by
  obtain ⟨S, _, _, _, _, _, e, B, ξ, c, -, he, h⟩ := h
  choose l b k h using h
  obtain ⟨f, hc, hf⟩ := R.exists_hom e he fun ε hε =>
    ((tendsto_norm_zero.const_mul B).eventually_le_const (u := ε) (by simpa)).mono fun r h x hx => (b x hx r).trans h
  have m : Spec f ξ η := ⟨IsLin.isHom (fun a => R.ext fun x hx => by rw [hf _ x hx, l x hx, R.lin]) hc,
    fun v => R.ext fun x hx => by rw [hf _ x hx, (k x hx).eq, (u x hx).eq]⟩
  exact ⟨m.map c, fun x hx => ((u x hx).map_map m (k x hx) (hf · x hx) c).trans (h x hx)⟩
end Fn.IsUniversalCharacter₂
end ArtinSoluble.L.Blk
