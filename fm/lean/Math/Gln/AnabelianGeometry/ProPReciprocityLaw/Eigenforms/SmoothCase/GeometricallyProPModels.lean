import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Library

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]

theorem mem_proKernel_iff (C : FieldCurve k) (s : ProPGrothendieck.Ge C.F) : s ∈ ProPGrothendieck.NuS C.F C.cusps {p} ↔
    ∀ N : OpenNormalSubgroup (ProPGrothendieck.Ge C.F), C.kernel.subgroupOf (ProPGrothendieck.Ge C.F) ≤ N.toSubgroup →
      IsPGroup p (ProPGrothendieck.Ge C.F ⧸ N.toSubgroup) → s ∈ N := by
  have : CompactSpace (ProPGrothendieck.Ge C.F) := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  rw [ProPGrothendieck.proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ProPGrothendieck.MaxProPUnramifiedKernel, Subgroup.mem_sInf]
  constructor
  · exact fun h N hN hp => h N.toSubgroup ⟨inferInstance, N.isOpen, IsPGroup.iff_card.1 hp,
      fun V hV hv t ht => hN (inertia_subset_kernel C hV hv ht)⟩
  · rintro h U ⟨hn, ho, ⟨e, he⟩, hU⟩
    exact h ⟨⟨U, ho⟩, hn⟩ (fun t ht => Subgroup.mem_sInf.1 ((mem_kernel_iff C t).1 ht) U
      ⟨hn, ho, fun _ _ _ => trivial, hU⟩) (.of_card he)

theorem nonempty_proModel {K κ E : Type} [Field K] [Algebra K k] [Field κ] [Algebra k κ] [Group E]
    [TopologicalSpace E] {X : Extension K} (ι : AlgebraicClosure K →+* κ)
    (hι : ∀ x : K, ι (algebraMap K _ x) = algebraMap k κ (algebraMap K k x)) {j : X.Δ →* E} {π : E →* Gal(κ/k)}
    (f : E →* X.E) (hf : Continuous f) (hj : ∀ x, f (j x) = x) (hπ : ∀ e y, ι (X.proj (f e) y) = π e (ι y))
    (h : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} {{1}} j π) : Nonempty (ProModel p X k) := by
  obtain ⟨Ω, _, _, _, F, S, θ, h, i, ⟨⟨fg, trdeg, constants, algebraic, -⟩, -, hs, hker, -, hI⟩, hi, -, hh, hθ⟩ := h
  let C : FieldCurve k := { Ω, F, fg, trdeg, constants, algebraic, cusps := ∅, finite := Set.finite_empty }
  have hfi (s : ProPGrothendieck.Ge F) : f (i s.1) = h s := by rw [← hh, hj]
  have hS : h.ker = ProPGrothendieck.NuS F ∅ {p} := by
    refine hker.trans (congrArg sInf (Set.ext fun U => ⟨fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV _ s hs => ?_⟩,
      fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV _ => hU.2.2.2 V hV id⟩⟩))
    exact Subgroup.mem_sInf.1
      (hker.le ((Set.eq_of_mem_singleton (hI.superset ⟨V, hV, rfl⟩)).subset ⟨s, hs, rfl⟩)) U hU
  have hone (s : ProPGrothendieck.Ge F) : f (i s.1) = 1 ↔ s ∈ ProPGrothendieck.NuS F ∅ {p} := by
    rw [hfi, OneMemClass.coe_eq_one, ← MonoidHom.mem_ker, hS]
  refine ⟨⟨C, rfl, θ.toRingHom.comp ι, fun x => (congrArg θ (hι x)).trans (θ.commutes _), f.comp i, hf.comp hi,
    fun s y => (congrArg θ (hπ (i s) y)).trans (hθ s _), le_antisymm ?_ fun x hx => ?_,
    fun s => (hone s).trans (mem_proKernel_iff C s)⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_of_eq_of_mem (hfi ⟨s, hs⟩) (h ⟨s, hs⟩).2
  · obtain ⟨s, e⟩ := hs ⟨x, hx⟩
    exact ⟨s.1, s.2, (hfi s).trans (congrArg Subtype.val e)⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
