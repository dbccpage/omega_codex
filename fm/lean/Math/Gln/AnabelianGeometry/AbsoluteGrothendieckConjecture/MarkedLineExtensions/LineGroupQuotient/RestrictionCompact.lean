import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.FieldAction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

theorem isLocallyConstant_of_mul_invariant {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : G → X) {S : Set G}
    (hS : IsOpen S) (h1 : (1 : G) ∈ S) (h : ∀ g h : G, h ∈ S → f (g * h) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h0 : g⁻¹ * g ∈ S := by rwa [inv_mul_cancel]
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (hS.mem_nhds h0)]
    with g' hg'
  have h2 := h g (g⁻¹ * g') hg'
  rwa [mul_inv_cancel_left] at h2

theorem ev_lc {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L] (z : L) :
    IsLocallyConstant (fun σ : L ≃ₐ[F] L ↦ σ z) :=
  isLocallyConstant_of_mul_invariant _ (stabilizer_isOpen_of_isIntegral (K := F) z) (MulAction.mem_stabilizer_iff.2 (one_smul _ _))
    fun g h hh ↦ by
      have h2 : h z = z := MulAction.mem_stabilizer_iff.1 hh
      change g (h z) = g z
      rw [h2]

theorem isClosed_eq_of_isLocallyConstant {X Y : Type} [TopologicalSpace X] {f g : X → Y} (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) : IsClosed {a | f a = g a} := by
  have h : IsLocallyConstant (fun a ↦ (f a, g a)) := hf.prodMk hg
  have h2 := h {q : Y × Y | q.1 ≠ q.2}
  refine ⟨?_⟩
  convert h2 using 1
  ext a
  simp

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb p)

theorem isClosed_localFibreGroup (hc : Continuous pr) : IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) := by
  have h : (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) =
      ⋂ z : Kb k, {g : E × padicAbsGaloisGroup p | ι (pr g.1 z) = g.2 (ι z)} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun z ↦ isClosed_eq_of_isLocallyConstant ?_ ?_
  · exact (((ev_lc z).comp_continuous hc).comp_continuous continuous_fst).comp ι
  · exact (ev_lc (ι z)).comp_continuous continuous_snd

theorem gam_cpt [CompactSpace E] (hc : Continuous pr) : CompactSpace (Gam pr p ι) :=
  isCompact_iff_compactSpace.1 (isClosed_localFibreGroup pr ι hc).isCompact

theorem isClosed_snd_eq_one : IsClosed {g : Gam pr p ι | (g : E × padicAbsGaloisGroup p).2 = 1} :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
