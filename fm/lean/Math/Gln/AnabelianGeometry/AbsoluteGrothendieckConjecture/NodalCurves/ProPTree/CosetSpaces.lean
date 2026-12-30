import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Action.Sigma

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
noncomputable section
open Topology

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

theorem totallySeparatedSpace_quotient_closed (N : Subgroup A) (hN : IsClosed (N : Set A)) : TotallySeparatedSpace (A ⧸ N) := by
  have hI := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := A) ⟨N, hN⟩
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro y y' hyy'
  induction y using QuotientGroup.induction_on with | _ a => ?_
  induction y' using QuotientGroup.induction_on with | _ b => ?_
  have hab : a⁻¹ * b ∉ N := fun h => hyy' (QuotientGroup.eq.2 h)
  obtain ⟨W, hWo, hNW, hW⟩ : ∃ W : Subgroup A, IsOpen (W : Set A) ∧ N ≤ W ∧ a⁻¹ * b ∉ W := by
    by_contra hc
    push Not at hc
    refine hab ?_
    have h1 : a⁻¹ * b ∈ ((⟨N, hN⟩ : ClosedSubgroup A) : Subgroup A) := by
      rw [hI]
      exact Subgroup.mem_sInf.2 fun W hW => hc W hW.1 hW.2
    exact h1
  let U : Set (A ⧸ N) := {q | ∃ f : A, (f : A ⧸ N) = q ∧ a⁻¹ * f ∈ W}
  have hpre : ((↑) : A → A ⧸ N) ⁻¹' U = (fun f => a⁻¹ * f) ⁻¹' (W : Set A) := by
    ext f
    constructor
    · rintro ⟨f', hf', hW'⟩
      have h1 := hNW (QuotientGroup.eq.1 hf')
      have h2 := W.mul_mem hW' h1
      rw [mul_assoc, mul_inv_cancel_left] at h2
      exact h2
    · intro hf
      exact ⟨f, rfl, hf⟩
  refine ⟨U, ?_, ⟨a, rfl, by rw [inv_mul_cancel]; exact W.one_mem⟩, ?_⟩
  · rw [← (QuotientGroup.isQuotientMap_mk N).isClopen_preimage]
    have hcl : IsClopen (W : Set A) := ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
    rw [hpre]
    exact hcl.preimage (continuous_const_mul a⁻¹)
  · intro hb
    have : b ∈ ((↑) : A → A ⧸ N) ⁻¹' U := hb
    rw [hpre] at this
    exact hW this

variable {ι : Type} (H : ι → Subgroup A)

theorem pt_sig_t2 (hH : ∀ i, IsClosed (H i : Set A)) : T2Space (Σ i, A ⧸ H i) := by
  have := fun i => totallySeparatedSpace_quotient_closed (H i) (hH i)
  infer_instance

theorem totallyDisconnectedSpace_sigma_quotient (hH : ∀ i, IsClosed (H i : Set A)) : TotallyDisconnectedSpace (Σ i, A ⧸ H i) := by
  have := fun i => totallySeparatedSpace_quotient_closed (H i) (hH i)
  infer_instance

theorem pt_sig_cpt [Finite ι] : CompactSpace (Σ i, A ⧸ H i) := by
  infer_instance

theorem pt_sig_cs : ContinuousSMul A (Σ i, A ⧸ H i) := by
  refine ⟨?_⟩
  let g : (Σ i, (A ⧸ H i) × A) → Σ i, A ⧸ H i := fun z => ⟨z.1, z.2.2 • z.2.1⟩
  have hg : Continuous g :=
    continuous_sigma fun i => continuous_sigmaMk.comp (continuous_snd.smul continuous_fst)
  have h2 := hg.comp ((Homeomorph.sigmaProdDistrib (X := fun i => A ⧸ H i) (Y := A)).continuous.comp
    (continuous_snd.prodMk continuous_fst))
  convert h2 using 1
  funext z
  rfl
end

theorem pt_unif {A X Y : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] [TopologicalSpace X] [CompactSpace X] [MulAction A X] [ContinuousSMul A X]
    (f : X → Y) (hf : IsLocallyConstant f) :
    ∃ N : Subgroup A, IsOpen (N : Set A) ∧ N.Normal ∧ ∀ n ∈ N, ∀ x : X, f (n • x) = f x := by
  have hP : ∀ y ∈ (Set.univ : Set X), ∀ᶠ z : A × X in 𝓝 ((1 : A), y), f (z.1 • z.2) = f z.2 := by
    intro y _
    have h1 := (hf.comp_continuous (continuous_fst.smul continuous_snd : Continuous
      fun z : A × X => z.1 • z.2)).eventually_eq ((1 : A), y)
    have h2 := (hf.comp_continuous (continuous_snd : Continuous fun z : A × X => z.2)).eventually_eq
      ((1 : A), y)
    filter_upwards [h1, h2] with z hz1 hz2
    change f (z.1 • z.2) = f ((1 : A) • y) at hz1
    change f z.2 = f y at hz2
    rw [hz1, hz2, one_smul]
  have h3 := isCompact_univ.eventually_forall_of_forall_eventually (P := fun (a : A) (y : X) => f (a • y) = f y) hP
  obtain ⟨U, hU, hUo, h1U⟩ := mem_nhds_iff.1 h3
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  exact ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen', N.isNormal',
    fun n hn x => hU (hN hn) x (Set.mem_univ x)⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
