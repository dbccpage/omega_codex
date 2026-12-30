import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.IntegralConstants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Pf
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem map_mem_It_of_fixed {e : F ≃+* F}
    (h1 : ∀ c, ∃ c', e (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O))
    (u : F) (hu : e u = u) (a : F) (ha : a ∈ IntegralOverChart b u) : e a ∈ IntegralOverChart b u := by
  obtain ⟨X, hX⟩ : ∃ X : Set F, X = insert u (algebraMap Ω F '' (b.O : Set Ω)) := ⟨_, rfl⟩
  change IsIntegral (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) a at ha
  change IsIntegral (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (e a)
  rw [← hX] at ha ⊢
  have hS : ∀ x ∈ Subring.closure X, e x ∈ Subring.closure X := by
    intro x hx
    refine (Subring.closure_le (t := (Subring.closure X).comap e.toRingHom)).2 ?_ hx
    rw [hX]
    rintro y (hy | ⟨c, hc, rfl⟩)
    · show e y ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
      rw [hy, hu]; exact Subring.subset_closure (Set.mem_insert _ _)
    · obtain ⟨c', hc', hO⟩ := h1 c
      show e (algebraMap Ω F c) ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
      rw [hc']
      exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c', hO.1 hc, rfl⟩)
  let ψ : Subring.closure X →+* Subring.closure X :=
    (e.toRingHom.comp (Subring.closure X).subtype).codRestrict _ (fun x => hS x x.2)
  exact IsIntegral.map_of_comp_eq ψ e.toRingHom (by ext x; rfl) ha

variable (M : GaussModel b F)

def DiscTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) : M.SpecialFibrePlace :=
  ⟨j, PadicSections.G.PlaceTransport (ComponentResidueFieldEquiv M e w.1 j h) (exists_componentResidueFieldEquiv_symm_algebraMap M he w.1 j h) w.2⟩

theorem red_discTransport_mem_iff {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) (a : F) :
    M.red (DiscTransport M he w j h).1 (e a) ∈ (DiscTransport M he w j h).2.1 ↔ M.red w.1 a ∈ w.2.1 := by
  have e1 : M.red (DiscTransport M he w j h).1 (e a) = ComponentResidueFieldEquiv M e w.1 j h (M.red w.1 a) :=
    red_map_eq_componentResidueFieldEquiv M e w.1 j h a
  rw [e1]
  exact (PadicSections.G.placeTransport_mem (ComponentResidueFieldEquiv M e w.1 j h) (exists_componentResidueFieldEquiv_symm_algebraMap M he w.1 j h) w.2 _).trans
    (by rw [RingEquiv.symm_apply_apply])

theorem ch_discTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) : M.ch (DiscTransport M he w j h) = M.ch w := by
  have h1 := red_discTransport_mem_iff M he w j h M.t
  rw [he.2.2] at h1
  unfold GaussModel.ch
  by_cases hc : M.red w.1 M.t ∈ w.2.1
  · rw [if_pos hc, if_pos (h1.2 hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h1.1 h'))]

theorem map_ch_eq_ch {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) : e (M.ch w) = M.ch w := by
  unfold GaussModel.ch
  split_ifs
  · exact he.2.2
  · rw [map_inv₀, he.2.2]

theorem map_mem_It_ch_discTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) (a : F) (ha : a ∈ IntegralOverChart b (M.ch w)) :
    e a ∈ IntegralOverChart b (M.ch (DiscTransport M he w j h)) := by
  rw [ch_discTransport]
  exact map_mem_It_of_fixed he.1 _ (map_ch_eq_ch M he w) a ha

theorem symm_mem_It_ch_of_discTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (w : M.SpecialFibrePlace) (j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V w.1) (a : F) (ha : a ∈ IntegralOverChart b (M.ch (DiscTransport M he w j h))) :
    e.symm a ∈ IntegralOverChart b (M.ch w) := by
  rw [ch_discTransport] at ha
  have hf : e.symm (M.ch w) = M.ch w := by
    rw [RingEquiv.symm_apply_eq]; exact (map_ch_eq_ch M he w).symm
  exact map_mem_It_of_fixed (preservesIntegralConstants_symm he).1 _ hf a ha

end Pf
end PadicSections.G.LocalCurveModels
