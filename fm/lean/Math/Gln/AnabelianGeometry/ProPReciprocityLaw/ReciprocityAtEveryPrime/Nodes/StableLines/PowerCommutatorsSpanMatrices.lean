import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliPowerCommutators

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Topology Module Submodule ProP.Count
open scoped commutatorElement

namespace Powers

section algebra
variable {k G W : Type} [Field k] [Group G] [AddCommGroup W] [Module k W] {r n : ℕ} {ρ : G →* Mat r k}

theorem eq_zero_or_eq_zero {S : Set (End k (Dual k W))} (top : span k S = ⊤) {m : Dual k W} {f : W}
    (h : ∀ A ∈ S, A m f = 0) : m = 0 ∨ f = 0 := by
  refine or_iff_not_imp_left.2 fun ne => (forall_dual_apply_eq_zero_iff k f).1 fun w => ?_
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one k ne
  have : Dual.eval k W f ∘ₗ LinearMap.applyₗ (R := k) m = 0 := LinearMap.ext_on top h
  simpa [hφ] using LinearMap.congr_fun this (φ.smulRight w)

def IsScalarOn (ρ : G →* Mat r k) (S : Set G) : Prop := ∀ a ∈ S, ∃ c : k, ρ a = c • 1

theorem exists_eq_smul {S : Set G} (top : span k (ρ '' S) = ⊤) {X : Mat r k} (h : ∀ a ∈ S, Commute (ρ a) X) :
    ∃ c : k, X = c • 1 := by
  obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ =>
    Commute.span_left (Set.forall_mem_image.2 h) (Matrix.single i j 1) (top.ge trivial)
  exact ⟨c, (Matrix.smul_one_eq_diagonal c).symm⟩

theorem pow_eq_one {a b : G} {c : k} (h : ρ (⁅a, b⁆ ^ n) = c • 1) : c ^ r = 1 := by
  have : (Matrix.detMonoidHom.comp ρ).toHomUnits (⁅a, b⁆ ^ n) = 1 := by
    rw [map_pow, map_commutatorElement, (Commute.all _ _).commutator_eq, one_pow]
  have : (ρ (⁅a, b⁆ ^ n)).det = 1 := congrArg Units.val this
  rwa [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this

theorem mul_eq_commutator_mul (ρ : G →* Mat r k) (a b : G) : ρ a * ρ b = ρ ⁅a, b⁆ * (ρ b * ρ a) := by
  simp [← map_mul, commutatorElement_def, mul_assoc]

theorem commute_pow_of_heisenberg_relation {a b : G} {c : k} (h : ρ ⁅a, b⁆ = c • 1) : Commute (ρ a) (ρ b ^ r) := by
  have : SemiconjBy (ρ a) (ρ b) (c • ρ b) := by
    rw [SemiconjBy, mul_eq_commutator_mul, h, smul_one_mul, smul_mul_assoc]
  have := this.pow_right r
  rwa [_root_.smul_pow, pow_eq_one (n := 1) ((congrArg ρ (pow_one _)).trans h), one_smul] at this

theorem isScalarOn_or_span [CharZero k] [NeZero r] (full : IsFull ⊤ ρ) (H : Subgroup G) [hH : H.Normal] (n : ℕ) :
    IsScalarOn ρ ((· ^ n) '' (H : Set G)) ∨ span k (ρ '' ((· ^ n) '' (H : Set G))) = ⊤ := by
  set A := span k (ρ '' ((· ^ n) '' (H : Set G)))
  have scalar (c : k) : c • 1 ∈ A := A.smul_mem c (subset_span ⟨1, ⟨1, H.one_mem, one_pow n⟩, ρ.map_one⟩)
  have trace (X : Mat r k) : (X - (X.trace / r) • 1).trace = 0 := by simp [NeZero.ne r]
  have stable (γ : G) : A ≤ A.comap (LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹)) := span_le.2 <| by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact subset_span ⟨_, ⟨_, hH.conj_mem a ha γ, conj_pow⟩, by simp⟩
  refine (full (A ⊓ Density.Clifford.traceless k r) (fun _ h => h.2) (.of_forall fun γ X hX => ?_)).imp
    (fun h a ha => ⟨_, sub_eq_zero.1 (h.le ⟨A.sub_mem (subset_span ⟨a, ha, rfl⟩) (scalar _), trace _⟩)⟩)
    fun h => eq_top_iff'.2 fun X => (A.sub_mem_iff_left (scalar _)).1 (h _ (trace X)).1
  rw [Density.Clifford.inv_apply]
  exact ⟨stable γ hX.1, (Density.Clifford.trace_conj ρ γ X).trans hX.2⟩

end algebra

variable {k G : Type} [NormedField k] [CharZero k] [Group G] {r n : ℕ} {ρ : G →* Mat r k}

theorem eventually_eq_one (hn : n ≠ 0) : ∀ᶠ X : Mat r k in 𝓝 1, X ^ n = 1 → X = 1 := by
  have : Continuous fun X : Mat r k => (∑ i ∈ .range n, X ^ i).det := by fun_prop
  filter_upwards [(this.tendsto 1).eventually_ne (b₂ := 0) (by simp [← Matrix.diagonal_natCast, hn])] with X ne h
  exact sub_eq_zero.1 (((Matrix.isUnit_iff_isUnit_det _).2 ne.isUnit).mul_right_eq_zero.1 (by rw [geom_sum_mul, h, sub_self]))

variable [NeZero r] (spans : ∀ S ∈ 𝓝 1, span k (ρ '' (ρ ⁻¹' S)) = ⊤) {H : Subgroup G} [hH : H.Normal]
include spans

theorem IsScalarOn.of_pow (hn : n ≠ 0) (h : IsScalarOn ρ ((· ^ n) '' (H : Set G))) : IsScalarOn ρ H := fun a ha => by
  have inv := continuousAt_matrix_inv (1 : Mat r k) (by simpa using continuousAt_inv₀ (one_ne_zero (α := k)))
  have : Tendsto (fun X => X * ρ a * X⁻¹ * ρ a⁻¹) (𝓝 1) (𝓝 1) := by
    simpa [← map_mul] using ((tendsto_id.mul_const (ρ a)).mul inv.tendsto).mul_const (ρ a⁻¹)
  refine exists_eq_smul (spans _ (this.eventually (eventually_eq_one (mul_ne_zero hn (NeZero.ne r))))) fun γ hγ => ?_
  obtain ⟨c, hc⟩ := h (⁅γ, a⁆ ^ n) ⟨_, H.mul_mem (hH.conj_mem a ha γ) (H.inv_mem ha), rfl⟩
  have : ρ ⁅γ, a⁆ ^ (n * r) = 1 → ρ ⁅γ, a⁆ = 1 := by simpa [Density.Clifford.inv_apply, commutatorElement_def] using hγ
  rw [commute_iff_eq, mul_eq_commutator_mul, this, one_mul]
  rw [pow_mul, ← map_pow, hc, _root_.smul_pow, pow_eq_one hc, one_pow, one_smul]

theorem IsScalarOn.of_powerCommutators (full : IsFull ⊤ ρ) (hn : n ≠ 0) (h : IsScalarOn ρ (powerCommutators n H)) :
    IsScalarOn ρ H := by
  refine (isScalarOn_or_span full H n).elim (.of_pow spans hn) fun top => .of_pow spans (mul_ne_zero hn (NeZero.ne r)) ?_
  refine Set.forall_mem_image.2 fun b hb => exists_eq_smul top (Set.forall_mem_image.2 fun a ha => ?_)
  obtain ⟨c, hc⟩ := h _ (mem_powerCommutators ha hb)
  simpa [pow_mul] using commute_pow_of_heisenberg_relation hc

theorem span_iterate (full : IsFull ⊤ ρ) (hn : n ≠ 0) (top : span k (ρ '' H) = ⊤) (i : ℕ) :
    span k (ρ '' ((powerCommutators n)^[i] H : Subgroup G)) = ⊤ := by
  induction i generalizing H with
  | zero => exact top
  | succ i ih =>
  have := isScalarOn_or_span full (powerCommutators n H) 1
  simp only [pow_one, Set.image_id'] at this
  refine ih (this.elim (fun h => eq_top_mono (span_le.2 (Set.forall_mem_image.2 fun a ha => ?_)) top) id)
  obtain ⟨c, hc⟩ := h.of_powerCommutators spans full hn a ha
  exact hc ▸ smul_mem _ c (subset_span ⟨1, one_mem _, ρ.map_one⟩)

end Powers

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {θ : Character p P}

theorem hasNoInvariants_of_span {M : Set (MulAut P)} (rank : 1 < finrank (PadicAlgCl p) (cohomology θ))
    (top : span (PadicAlgCl p) (memberAction θ '' M) = ⊤) : HasNoInvariants θ M := by
  have := Module.finite_of_finrank_pos (zero_lt_one.trans rank)
  refine ⟨(Submodule.eq_bot_iff _).2 fun m hm => ?_, (Submodule.eq_bot_iff _).2 fun f hf => ?_⟩
  · obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := m) (by simpa using rank))
    exact (Powers.eq_zero_or_eq_zero top (m := m) (f := f) (Set.forall_mem_image.2 fun α hα =>
      (LinearMap.congr_fun (mem_fixedSpace.1 hm α hα) f).trans hf)).resolve_right ne
  · obtain ⟨m, hm, ne⟩ := exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := Dual.eval (PadicAlgCl p) _ f) (by simpa using rank))
    exact (Powers.eq_zero_or_eq_zero top (m := m) (f := f) (Set.forall_mem_image.2 fun α hα =>
      (congrArg m (mem_fixedSpace.1 hf α hα)).trans hm)).resolve_left ne

open Density Density.Torelli in
theorem isLargeAt_of_hasGram [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    {Y : Curve p (PadicAlgCl p) P} (deep : IsDeep Y g) (hθ : IsOpen (θ.ker : Set P)) (ne : θ ≠ 1)
    (gram : HasGram (adjoint (memberTrace θ)) ((2 * g - 2) ^ 2 - 1) (torelli Y)) : IsLargeAt Y θ := by
  intro Γ _ ψ mem onto n hn i
  have hg := deep.six_le
  have : NeZero (2 * g - 2) := ⟨by omega⟩
  have := deep.surface.finiteDimensional_cohomology hθ
  obtain ⟨b⟩ := Nonempty.intro (finBasisOfFinrankEq _ _ (deep.surface.finrank_member hθ ne))
  let ρ := (representation Y hθ b).comp (ψ.codRestrict (part Y) mem)
  have small : TendsToOne (localGalois p) Y.aut :=
    ⟨.of_forall Y.continuous_aut, fun N => localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem N.toOpenSubgroup)⟩
  have limit : Tendsto (Density.memberMatrix Y b) (localGalois p) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simpa [Density.memberMatrix, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm,
      -memberAction_apply] using small.tendsto_memberAction hθ (b j) ((evalEquiv (PadicAlgCl p) _).symm (b.coord i))
  have big (S) (hS : S ∈ 𝓝 1) : span (PadicAlgCl p) (ρ '' (ρ ⁻¹' S)) = ⊤ ∧ IsFull ⊤ ρ := by
    obtain ⟨H, cover, top, full, -⟩ := exists_clifford clifford deep hθ ne gram b (onto.and (limit.eventually_mem hS))
    have lift (a) (ha : a ∈ H) : representation Y hθ b a ∈ ρ '' (ρ ⁻¹' S) := by
      obtain ⟨σ, h, e⟩ := cover a ha
      rw [Density.memberMatrix, e] at h
      obtain ⟨γ, hγ⟩ := h.1 a.2
      rw [Set.image_preimage_eq_inter_range]
      exact ⟨h.2, γ, congrArg (representation Y hθ b) (Subtype.ext hγ)⟩
    refine ⟨eq_top_mono (span_mono (Set.image_subset_iff.2 lift)) top,
      fun U hU h => full U hU (eventually_principal.2 fun a ha => ?_)⟩
    obtain ⟨γ, -, e⟩ := lift a ha
    exact e ▸ h γ
  refine hasNoInvariants_of_span (by rw [deep.surface.finrank_cohomology hθ ne]; omega) ?_
  rw [← Submodule.map_eq_top_iff (e := LinearMap.toMatrix b b), Submodule.map_span, Set.image_image, Set.image_image]
  exact Powers.span_iterate (H := ⊤) (fun S hS => (big S hS).1) (big _ univ_mem).2 hn.ne' (big _ univ_mem).1 i

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
