import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.ValuationRingMap
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Pm
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

def PreservesIntegralConstants (b : ConstantFieldWithResidueMap l Ω κ) (t : F) (e : F ≃+* F) : Prop :=
  (∀ c, ∃ c', e (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) ∧
  (∀ c, ∃ c', e.symm (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) ∧ e t = t

theorem preservesIntegralConstants_symm {b : ConstantFieldWithResidueMap l Ω κ} {t : F} {e : F ≃+* F} (h : PreservesIntegralConstants b t e) :
    PreservesIntegralConstants b t e.symm :=
  ⟨h.2.1, by simpa using h.1, by rw [RingEquiv.symm_apply_eq]; exact h.2.2.symm⟩

theorem preservesIntegralConstants_of_kAut (b : ConstantFieldWithResidueMap l Ω κ) (t : F) (s : ConstantPreservingAut₃ Ω F)
    (hs : ∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) (ht : s.σ t = t) :
    PreservesIntegralConstants b t s.σ := by
  refine ⟨hs, fun c => ?_, ht⟩
  obtain ⟨c'', hc''⟩ := s.keep_symm c
  obtain ⟨c', h1, h2⟩ := hs c''
  have h3 : s.σ (algebraMap Ω F c'') = algebraMap Ω F c := by rw [← hc'']; simp
  have h4 : c' = c := (algebraMap Ω F).injective (h1.symm.trans h3)
  exact ⟨c'', hc'', by rw [h4] at h2; exact h2.symm⟩

theorem gs_comap_symm {b : ConstantFieldWithResidueMap l Ω κ} {t : F} {e : F ≃+* F} (h : PreservesIntegralConstants b t e)
    (V : ValuationSubring F) (hV : LiesOverGaussPoint₂ b t V) : LiesOverGaussPoint₂ b t (V.comap e.symm.toRingHom) := by
  obtain ⟨_, h2, h3⟩ := h
  have h3' : e.symm t = t := by rw [RingEquiv.symm_apply_eq]; exact h3.symm
  have hm : ∀ z, z ∈ V.comap e.symm.toRingHom ↔ e.symm z ∈ V := fun z => Iff.rfl
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · obtain ⟨c', hc', hO⟩ := h2 c
    rw [hm, hc', hV.1 c', hO]
  · obtain ⟨c', hc', hO⟩ := h2 c
    have hv : V.valuation (e.symm (t - algebraMap Ω F c)) = 1 := by
      rw [map_sub, h3', hc']; exact hV.2 c' (hO.1 hc)
    apply le_antisymm
    · have := (LtL_Tr_le e V _ hm (t - algebraMap Ω F c) 1).2 (by rw [hv, map_one, map_one])
      rwa [map_one] at this
    · have := (LtL_Tr_le e V _ hm 1 (t - algebraMap Ω F c)).2 (by rw [hv, map_one, map_one])
      rwa [map_one] at this

variable {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_index_mem_V_iff_symm {e : F ≃+* F} (h : PreservesIntegralConstants b M.t e) (i : Fin M.n) :
    ∃ j, ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i := by
  obtain ⟨j, hj⟩ := (M.ff.2.2.2 _).1 (gs_comap_symm h _ ((M.ff.2.2.2 _).2 ⟨i, rfl⟩))
  exact ⟨j, fun z => by rw [hj]; exact Iff.rfl⟩

theorem algebraMap_mem_V_iff (i : Fin M.n) (c : Ω) : algebraMap Ω F c ∈ M.V i ↔ c ∈ b.O :=
  ((M.ff.2.2.2 _).2 ⟨i, rfl⟩).1 c

def ComponentResidueFieldEquiv (e : F ≃+* F) (i j : Fin M.n) (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i) :
    M.Fb i ≃+* M.Fb j :=
  ResidueFieldEquivOfEquiv e (M.V i) (M.V j) h (M.R i) (M.R j) (M.rd i).2.2.1 (M.rd j).2.2.1

theorem red_map_eq_componentResidueFieldEquiv (e : F ≃+* F) (i j : Fin M.n) (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i) (a : F) :
    M.red j (e a) = ComponentResidueFieldEquiv M e i j h (M.red i a) := by
  unfold GaussModel.red
  by_cases ha : a ∈ M.V i
  · have hb : e a ∈ M.V j := (h _).2 (by simpa using ha)
    rw [dif_pos ha, dif_pos hb, ComponentResidueFieldEquiv, residueFieldEquivOfEquiv_apply]
  · have hb : e a ∉ M.V j := fun hb => ha (by simpa using (h _).1 hb)
    rw [dif_neg ha, dif_neg hb, map_zero]

theorem componentResidueFieldEquiv_algebraMap_r (e : F ≃+* F) (i j : Fin M.n) (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i)
    (c c' : b.O) (hc : e (algebraMap Ω F c.1) = algebraMap Ω F c'.1) :
    ComponentResidueFieldEquiv M e i j h (algebraMap κ _ (b.r c)) = algebraMap κ _ (b.r c') := by
  have hi : algebraMap Ω F c.1 ∈ M.V i := (algebraMap_mem_V_iff M i _).2 c.2
  have hj : algebraMap Ω F c'.1 ∈ M.V j := (algebraMap_mem_V_iff M j _).2 c'.2
  rw [← (M.rd i).2.2.2 c hi, ← (M.rd j).2.2.2 c' hj, ComponentResidueFieldEquiv, residueFieldEquivOfEquiv_apply]
  congr 1
  exact Subtype.ext hc

theorem exists_componentResidueFieldEquiv_symm_algebraMap {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (i j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i) :
    ∀ c : κ, ∃ c' : κ, (ComponentResidueFieldEquiv M e i j h).symm (algebraMap κ _ c) = algebraMap κ _ c' := by
  intro c
  obtain ⟨x, rfl⟩ := b.ok.2.1 c
  obtain ⟨x'', hx'', hO⟩ := he.2.1 x.1
  have hx2 : x'' ∈ b.O := hO.1 x.2
  have he2 : e (algebraMap Ω F x'') = algebraMap Ω F x.1 := by rw [← hx'']; simp
  refine ⟨b.r ⟨x'', hx2⟩, ?_⟩
  rw [RingEquiv.symm_apply_eq]
  exact (componentResidueFieldEquiv_algebraMap_r M e i j h ⟨x'', hx2⟩ x he2).symm

end Pm
end PadicSections.G.LocalCurveModels
