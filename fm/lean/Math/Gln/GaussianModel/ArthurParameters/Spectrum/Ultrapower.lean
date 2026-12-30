import Mathlib

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum
open Filter Topology
variable {I V Γ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Group Γ]

variable (I V) in
def boundedNets : Submodule ℂ (I → V) where
  carrier := {x | ∃ c, ∀ i, ‖x i‖ ≤ c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, fun i => norm_add_le_of_le (p i) (q i)⟩
  smul_mem' := fun z _ ⟨c, p⟩ => ⟨‖z‖ * c, fun i => by rw [Pi.smul_apply, norm_smul]; gcongr; exact p i⟩

variable (V) in
def Net (_ : Ultrafilter I) : Type := boundedNets I V
deriving AddCommGroup, Module ℂ

variable {U : Ultrafilter I}

theorem Net.exists_lim (x y : Net V U) : ∃ z, Tendsto (fun i => inner ℂ (x.1 i) (y.1 i)) U (𝓝 z) := by
  obtain ⟨⟨c, p⟩, d, q⟩ := And.intro x.2 y.2
  obtain ⟨z, -, h⟩ := (isCompact_closedBall (0 : ℂ) (c * d)).ultrafilter_le_nhds' (U.map fun i => inner ℂ (x.1 i) (y.1 i))
    (univ_mem' (f := (U : Filter I)) fun i => mem_closedBall_zero_iff.2 ((norm_inner_le_norm _ _).trans
      (mul_le_mul (p i) (q i) (norm_nonneg _) ((norm_nonneg _).trans (p i)))))
  exact ⟨z, h⟩

instance Net.core : PreInnerProductSpace.Core ℂ (Net V U) :=
  have T (x y : Net V U) := (x.exists_lim y).choose_spec
  { inner x y := (x.exists_lim y).choose
    conj_inner_symm x y := tendsto_nhds_unique ((T y x).star.congr fun _ => inner_conj_symm _ _) (T x y)
    re_inner_nonneg x := ge_of_tendsto' ((RCLike.continuous_re.tendsto _).comp (T x x)) fun _ => inner_self_nonneg
    add_left x y z := tendsto_nhds_unique ((T (x + y) z).congr fun _ => inner_add_left _ _ _) ((T x z).add (T y z))
    smul_left x y c := tendsto_nhds_unique ((T (c • x) y).congr fun _ => inner_smul_left _ _ _) ((T x y).const_mul _) }

instance : SeminormedAddCommGroup (Net V U) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ (Net V U) := .ofCore Net.core

theorem Net.tendsto (x : Net V U) : Tendsto (‖x.1 ·‖) U (𝓝 ‖x‖) :=
  ((RCLike.continuous_re.tendsto _).comp (x.exists_lim x).choose_spec).sqrt.congr fun _ => (norm_eq_sqrt_re_inner _).symm

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
open SeparationQuotient in
theorem exists_limit (π : Representation ℂ Γ V) (unitary : ∀ γ x, ‖π γ x‖ = ‖x‖) (l : Filter I) [l.NeBot] {x : I → V} (one : ∀ i, ‖x i‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (ρ : Representation ℂ Γ H) (ξ : H), ‖ξ‖ = 1 ∧ (∀ γ y, ‖ρ γ y‖ = ‖y‖) ∧
      ∀ {J : Type} (s : Finset J) (z : J → ℂ) (γ : J → Γ),
        (∀ c : ℂ, Tendsto (fun i => ‖∑ j ∈ s, z j • π (γ j) (x i) - c • x i‖) l (𝓝 0) → ∑ j ∈ s, z j • ρ (γ j) ξ = c • ξ) ∧
        ∀ c : ℝ, (∀ y, ‖∑ j ∈ s, z j • π (γ j) y‖ ≤ c * ‖y‖) → ∀ y, ‖∑ j ∈ s, z j • ρ (γ j) y‖ ≤ c * ‖y‖ := by
  obtain ⟨U, le⟩ := Ultrafilter.exists_le l
  let A (γ) : Net V U →ₗ[ℂ] Net V U :=
    ((π γ).compLeft I).restrict (p := boundedNets I V) (q := boundedNets I V) fun _ ⟨c, h⟩ => ⟨c, fun i => (unitary _ _).trans_le (h i)⟩
  let B (γ) : Net V U →ₗᵢ[ℂ] Net V U := ⟨A γ, fun y => tendsto_nhds_unique ((A γ y).tendsto.congr fun _ => unitary _ _) y.tendsto⟩
  let ρ : Representation ℂ Γ (SeparationQuotient (Net V U)) :=
    { toFun γ := (liftCLM (mkCLM ℂ _ ∘L (B γ).toContinuousLinearMap) fun _ _ h => mk_eq_mk.2 (h.map (B γ).continuous)).1
      map_one' := LinearMap.ext (surjective_mk.forall.2 fun y => congrArg mk (Subtype.ext (funext fun i => congr($(map_one π) (y.1 i)))))
      map_mul' γ δ := LinearMap.ext (surjective_mk.forall.2 fun y => congrArg mk (Subtype.ext (funext fun i => congr($(map_mul π γ δ) (y.1 i))))) }
  let ξ : Net V U := ⟨x, 1, fun i => (one i).le⟩
  refine ⟨_, _, _, ρ, mk ξ, tendsto_nhds_unique (ξ.tendsto.congr one) tendsto_const_nhds, fun γ => surjective_mk.forall.2 (B γ).norm_map,
    fun s z γ => ?_⟩
  have key (y : Net V U) (c : ℂ) :
      Tendsto (fun i => ‖∑ j ∈ s, z j • π (γ j) (y.1 i) - c • y.1 i‖) U (𝓝 ‖∑ j ∈ s, z j • ρ (γ j) (mk y) - c • mk y‖) := by
    let ev (i : I) : Net V U →ₗ[ℂ] V := LinearMap.proj i ∘ₗ (boundedNets I V).subtype
    have (y : Net V U) : Tendsto (‖ev · y‖) U (𝓝 ‖mkCLM ℂ _ y‖) := y.tendsto
    have := this (∑ j ∈ s, z j • A (γ j) y - c • y)
    simp only [map_sub, map_sum, map_smul] at this
    exact this
  exact ⟨fun c h => sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique (key ξ c) (h.mono_left le))),
    fun c h => surjective_mk.forall.2 fun y => le_of_tendsto_of_tendsto' (by simpa only [zero_smul, sub_zero] using key y 0)
      (y.tendsto.const_mul c) fun _ => h _⟩

end ArthurParameters.Spectrum
