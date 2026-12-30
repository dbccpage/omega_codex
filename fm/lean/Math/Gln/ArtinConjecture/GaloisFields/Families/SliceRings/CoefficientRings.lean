import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.CompletedUltrapower
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SliceCompleteLocal
open ArtinGalois.Fam IsLocalRing ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
variable {B : Base}

theorem exists_good_Obr (c : Coef B) : ∃ π, Good (Obr (Oof B c.Ep)) π := by
  have := c.fin
  obtain ⟨π, h⟩ := exists_good c.Ep
  exact ⟨_, Obr_good h⟩

theorem norm_natCast_p_lt : ‖((B.p : ℕ) : PadicComplexUltrapower B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)), ArtinSoluble.Ultra.norm_const, ← map_natCast (algebraMap (Ql B.p) ℂ_[B.p]), norm_aC]
  exact p_lt_one

theorem WW_complete_dvr_properties (hO : CoefficientRingProperties) (c : Coef B) :
    ∃ (_ : IsDomain c.WW) (_ : IsDiscreteValuationRing c.WW), IsAdicComplete (maximalIdeal c.WW) c.WW ∧
      ArtinSoluble.PComplete B.p c.WW ∧ IsAlgClosed (ResidueField c.WW) ∧ CharZero c.WW ∧
      ∀ o : c.WW, o ∈ maximalIdeal c.WW ↔ ‖o.1‖ < 1 := by
  obtain ⟨⟨_, _, -, -, -, -, ⟨i1, i2, hcW, -, hA, hu⟩⟩, -⟩ := hO B c
  obtain ⟨π, hQ⟩ := exists_good_Obr c
  have hm : ∀ o : c.WW, o ∈ maximalIdeal c.WW ↔ ‖o.1‖ < 1 := fun o => by
    rw [mem_maximalIdeal, mem_nonunits_iff, hu]
    exact ⟨fun h => lt_of_le_of_ne (norm_le_one_W hQ o.2) h, fun h => h.ne⟩
  refine ⟨i1, i2, hcW, ?_, hA, ⟨fun a b h => ?_⟩, hm⟩
  · exact ArtinSoluble.PComplete.of_mem (maximalIdeal c.WW) ((hm _).2 (by simpa using norm_natCast_p_lt))
  · have h1 : ((a : ℕ) : PadicComplexUltrapower B.p) = (b : ℕ) := by simpa using congrArg Subtype.val h
    exact Nat.cast_injective (R := ℂ_[B.p]) ((algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)).injective (by simpa using h1))

theorem exists_WW_norm_sub_lt_one (hO : CoefficientRingProperties) {c c' : Coef B} (h : c.Ep ≤ c'.Ep) (z : c'.WW) :
    ∃ w : c.WW, ‖z.1 - w.1‖ < 1 := by
  obtain ⟨π, hQ⟩ := exists_good_Obr c
  obtain ⟨π', hQ'⟩ := exists_good_Obr c'
  obtain ⟨a, ha, hl⟩ := z.2
  choose t ht hat using fun m => ball_teich (hQ'.le_one _ (ha m))
  have hT : ∀ (d : Coef B) (u : ℂ_[B.p]), IsTeichmuellerElement B.p u → u ∈ Obr (Oof B d.Ep) := by
    rintro d u (rfl | hu)
    · exact zero_mem _
    · exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inr hu))
  obtain ⟨y, hy⟩ := ArtinSoluble.Ultra.exists_hasLim (a := t) (C := 1) (.of_forall fun m => hQ.le_one _ (hT c _ (ht m)))
  exact ⟨⟨y, t, fun m => hT c _ (ht m), hy⟩, ((hl.sub hy).norm_le
    (.of_forall fun m => hQ'.le_pi (sub_mem (ha m) (hT c' _ (ht m))) (hat m))).trans_lt hQ'.lt_one⟩

theorem incl_facts {R : Type} [CommRing R] {S T : Subring R} [IsLocalRing S] [IsLocalRing T] (h : S ≤ T) (Pn : R → Prop)
    (hS : ∀ o : S, o ∈ maximalIdeal S ↔ Pn o.1) (hT : ∀ o : T, o ∈ maximalIdeal T ↔ Pn o.1)
    (hres : ∀ z : T, ∃ w : S, Pn (z.1 - w.1)) :
    ∃ i : S →+* T, (∀ o, (i o).1 = o.1) ∧ (∀ o, i o ∈ maximalIdeal T ↔ o ∈ maximalIdeal S) ∧
      ∀ z : T, ∃ o, z - i o ∈ maximalIdeal T := by
  refine ⟨Subring.inclusion h, fun o => rfl, fun o => ?_, fun z => ?_⟩
  · rw [hS, hT]
    exact Iff.rfl
  · obtain ⟨w, hw⟩ := hres z
    exact ⟨w, (hT _).2 hw⟩

theorem coef_map (hO : CoefficientRingProperties) {c c' : Coef B} (h : c.Ep ≤ c'.Ep) [IsLocalRing c.WW] [IsLocalRing c'.WW]
    (hm : ∀ o : c.WW, o ∈ maximalIdeal c.WW ↔ ‖o.1‖ < 1) (hm' : ∀ o : c'.WW, o ∈ maximalIdeal c'.WW ↔ ‖o.1‖ < 1) :
    ∃ i : c.WW →+* c'.WW, (∀ o, (i o).1 = o.1) ∧ (∀ o, i o ∈ maximalIdeal c'.WW ↔ o ∈ maximalIdeal c.WW) ∧
      ∀ z : c'.WW, ∃ o, z - i o ∈ maximalIdeal c'.WW :=
  incl_facts ((hO B c).2 c' h) (fun u => ‖u‖ < 1) hm hm' (exists_WW_norm_sub_lt_one hO h)

end ArtinGaloisProofs.SliceCompleteLocal
