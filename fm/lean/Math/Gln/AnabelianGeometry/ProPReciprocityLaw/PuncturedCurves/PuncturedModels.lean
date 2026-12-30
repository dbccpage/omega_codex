import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.GeometricallyProPModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.MapsOfFunctionFields

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Library
open Eigenforms.Smooth (mem_proKernel_iff ker_le_geometric)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharZero K] {X : Extension K}

theorem completeCurve_of_proModel (M : ProModel p X K) {κ : Type} [Field κ] [Algebra K κ]
    (τ : κ →ₐ[K] AlgebraicClosure K) {π : X.E →* Gal(κ/K)} (hπ : ∀ e y, τ (π e y) = X.proj e (τ y)) : ProPGrothendieck.SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π := by
  have one (s : ProPGrothendieck.Ge M.C.F) : M.f s = 1 ↔ s ∈ ProPGrothendieck.MaxProPUnramifiedKernel M.C.F ∅ p := by
    rw [← ProPGrothendieck.proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← M.cusps]
    exact (M.eq_one_iff s).trans (mem_proKernel_iff M.C s).symm
  refine ⟨M.C.Ω, _, _, inferInstance, M.C.F, AlgHom.comp ⟨M.θ, M.θ_algebraMap⟩ τ, M.f,
    ⟨M.C.fg, M.C.trdeg, M.C.constants, M.C.algebraic, Set.finite_empty⟩, M.continuous, Eigenforms.Smooth.surjective M,
    le_antisymm (fun s hs => ⟨⟨s, ker_le_geometric M hs⟩, (one _).1 hs, rfl⟩) ?_,
    fun s y => (congrArg M.θ (hπ _ y)).trans (M.proj_apply s _)⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (one s).2 hs

theorem nonempty_puncturedModel (hX : IsProHyperbolic p X) (H : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} X.inertiaSets X.Δ.subtype X.proj) :
    Nonempty (Cusps.PuncturedModel p X K) := by
  obtain ⟨Ω, _, _, _, F, S, θ, h, f, ⟨⟨fg, trdeg, constants, algebraic, finite⟩, -, hs, hker, -, hI⟩, hf, -, hfh, hθ⟩ := H
  replace hfh (s : ProPGrothendieck.Ge F) : (h s : X.E) = f s.1 := hfh s
  let C : FieldCurve K := { Ω, F, fg, trdeg, constants, algebraic, cusps := S, finite }
  have one (s : ProPGrothendieck.Ge F) : f s.1 = 1 ↔ s ∈ ProPGrothendieck.NuS F S {p} := by
    rw [← hfh, OneMemClass.coe_eq_one, ← MonoidHom.mem_ker, hker]
  let S' : Set (ValuationSubring F) := {v | ∃ V ∈ C.places, V.comap (algebraMap F Ω) = v ∧ ∃ s ∈ C.inertia V, f s ≠ 1}
  have hS : S' ⊆ S := by
    rintro _ ⟨V, hV, rfl, s, hs, ne⟩
    by_contra hv
    exact ne ((one ⟨s, C.inertia_subset_geometric hV hs⟩).2 (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V hV hv _ hs))
  have same : ProPGrothendieck.NuS F S {p} = ProPGrothendieck.NuS F S' {p} := congrArg sInf <| Set.ext fun U =>
    ⟨fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV hv s hs =>
      Subgroup.mem_sInf.1 ((one s).1 (by_contra fun ne => hv ⟨V, hV, rfl, s.1, hs, ne⟩)) U hU⟩,
    fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV hv => hU.2.2.2 V hV fun mem => hv (hS mem)⟩⟩
  rw [same] at one
  let C' : FieldCurve K := { C with cusps := S', finite := finite.subset hS }
  have image {I V} (hI : I ∈ X.cuspGroups) (hV : V ∈ C.places)
      (e : {x : X.Δ | (x : X.E) ∈ I} = h '' {s | s.1 ∈ C.inertia V}) : (I : Set X.E) = f '' C.inertia V := by
    refine .trans ?_ ((congrArg (Subtype.val '' ·) e).trans (image_inertia C hfh hV))
    exact (Set.image_preimage_eq_of_subset (f := ((↑) : X.Δ → X.E)) (s := I)
      fun x hx => ⟨⟨x, hX.cuspidal_subset ⟨I, hI, hx⟩⟩, rfl⟩).symm
  refine ⟨⟨C', θ, θ.commutes, f, hf, hθ, le_antisymm ?_ fun x hx => ?_, fun s => (one s).trans (mem_proKernel_iff C' s),
    Set.ext fun I => ⟨fun hc => ?_, ?_⟩⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_of_eq_of_mem (hfh ⟨s, hs⟩).symm (h ⟨s, hs⟩).2
  · obtain ⟨s, e⟩ := hs ⟨x, hx⟩
    exact ⟨s.1, s.2, (hfh s).symm.trans (congrArg Subtype.val e)⟩
  · obtain ⟨V, hV, e⟩ := hI.subset (.inr ⟨I, hc, rfl⟩)
    obtain ⟨x, hx, ne⟩ := I.bot_or_exists_ne_one.resolve_left fun e => hX.bot_notMem (e ▸ hc)
    obtain ⟨s, hs, rfl⟩ := (image hc hV e).subset hx
    exact ⟨V, hV, ⟨V, hV, rfl, s, hs, ne⟩, image hc hV e⟩
  · rintro ⟨V, hV, ⟨W, -, hW, s, hs, ne⟩, hIV⟩
    obtain e | ⟨J, hJ, e⟩ := hI.superset ⟨V, hV, rfl⟩
    · obtain ⟨t, rfl⟩ := C.exists_smul_eq hW.symm
      have ht := (C.mem_inertia_smul t s).1 hs
      have : f (t⁻¹ * s * t) = 1 := (hfh ⟨_, C.inertia_subset_geometric hV ht⟩).symm.trans
        (congrArg Subtype.val (e.subset ⟨_, ht, rfl⟩))
      exact (ne (by simpa [mul_eq_one_iff_eq_inv] using this)).elim
    · rwa [SetLike.coe_injective (hIV.trans (image hJ hV e.symm).symm)]

end MainClauses.AnabelianReciprocity.ProP.Punctured
