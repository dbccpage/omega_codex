import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part02
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6A
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem preservesIntegralConstants_of_OnK_one {s : ConstantPreservingAut₃ Ω F} (hs : OnK s 1) (ht : s.σ M.t = M.t) : PreservesIntegralConstants b M.t s.σ :=
  preservesIntegralConstants_of_kAut b M.t s (fun c => ⟨c, by simpa using hs c, Iff.rfl⟩) ht

theorem placeValue_unique {P : HPlace Ω F} {a : F} {c1 c2 : Ω} (h1 : Val P a c1) (h2 : Val P a c2) : c1 = c2 := by
  by_contra hne
  have hd : algebraMap Ω F (c1 - c2) ≠ 0 := by
    rw [map_ne_zero]; exact sub_ne_zero.2 hne
  have hv : P.1.valuation (algebraMap Ω F (c1 - c2)) < 1 := by
    have e : algebraMap Ω F (c1 - c2) = (a - algebraMap Ω F c2) - (a - algebraMap Ω F c1) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  have hi : algebraMap Ω F ((c1 - c2)⁻¹) ∈ P.1 := P.2.1 _
  have hv2 : P.1.valuation (algebraMap Ω F ((c1 - c2)⁻¹)) ≤ 1 := (P.1.valuation_le_one_iff _).2 hi
  have hm : algebraMap Ω F (c1 - c2) * algebraMap Ω F ((c1 - c2)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 hne), map_one]
  have := congrArg P.1.valuation hm
  rw [map_mul, map_one] at this
  have h3 : P.1.valuation (algebraMap Ω F (c1 - c2)) * P.1.valuation (algebraMap Ω F ((c1 - c2)⁻¹)) < 1 :=
    calc _ ≤ P.1.valuation (algebraMap Ω F (c1 - c2)) * 1 := by gcongr
      _ = P.1.valuation (algebraMap Ω F (c1 - c2)) := mul_one _
      _ < 1 := hv
  rw [this] at h3
  exact lt_irrefl _ h3

theorem mem_place_of_mem_integralOverChart {P : HPlace Ω F} {w : M.SpecialFibrePlace} (hP : M.PlaceReducesTo₂ P w) {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) : a ∈ P.1 := by
  obtain ⟨c, hv, -⟩ := hP a ha
  have h1 : a - algebraMap Ω F c.1 ∈ P.1 := (P.1.valuation_le_one_iff _).1 (le_of_lt hv)
  have h2 : algebraMap Ω F c.1 ∈ P.1 := P.2.1 _
  simpa using P.1.add_mem _ _ h1 h2

theorem same_point_of_place_over_of_chart_eq {P : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hP : M.PlaceReducesTo₂ P w) (hP' : M.PlaceReducesTo₂ P w') (hc : M.ch w = M.ch w') : M.SameChartValues w w' := by
  intro a ha
  obtain ⟨c, hv, hw⟩ := hP a ha
  obtain ⟨c', hv', hw'⟩ := hP' a (hc ▸ ha)
  have e : c = c' := Subtype.ext (placeValue_unique hv hv')
  exact ⟨b.r c, hw, e ▸ hw'⟩

theorem eq_of_place_over_of_chart_eq {P : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hg : M.Gd w) (hP : M.PlaceReducesTo₂ P w) (hP' : M.PlaceReducesTo₂ P w') (hc : M.ch w = M.ch w') :
    w' = w := hg.1 w' (same_point_of_place_over_of_chart_eq hP hP' hc)

end O6A

section O6A2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem chart_discCentre_eq_inv (j : Fin (r + 1)) : M.ch (X.w j) = M.t⁻¹ := by
  unfold GaussModel.ch
  rw [if_neg ((X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩)]

theorem exists_disc_eq_discTransport {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (j : Fin (r + 1)) :
    ∃ (j' : Fin (r + 1)) (i : Fin M.n) (h : ∀ z, z ∈ M.V i ↔ e.symm z ∈ M.V (X.w j).1),
      X.w j' = DiscTransport M he (X.w j) i h := by
  obtain ⟨i, h⟩ := exists_index_mem_V_iff_symm M he (X.w j).1
  have hd : M.red (DiscTransport M he (X.w j) i h).1 M.t ∉ (DiscTransport M he (X.w j) i h).2.1 := by
    intro hm
    have h2 := red_discTransport_mem_iff M he (X.w j) i h M.t
    rw [he.2.2] at h2
    exact ((X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩) (h2.1 hm)
  obtain ⟨j', hj'⟩ := (X.pl.2.2.2.1 _).1 hd
  exact ⟨j', i, h, hj'⟩

end O6A2

section O6A3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

def ImageDisc {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (j : Fin (r + 1)) : Fin (r + 1) :=
  Classical.choose (exists_disc_eq_discTransport X he j)

theorem imageDisc_spec {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (j : Fin (r + 1)) :
    ∃ (i : Fin M.n) (h : ∀ z, z ∈ M.V i ↔ e.symm z ∈ M.V (X.w j).1),
      X.w (ImageDisc X he j) = DiscTransport M he (X.w j) i h :=
  Classical.choose_spec (exists_disc_eq_discTransport X he j)

theorem push_place_over_imageDisc (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin (r + 1)) (Q : HPlace Ω F)
    (hQ : M.PlaceReducesTo₂ Q (X.w j)) : M.PlaceReducesTo₂ (HPlace.push s Q) (X.w (ImageDisc X he j)) := by
  obtain ⟨i, h, e⟩ := imageDisc_spec X he j
  rw [e]
  exact ov_push_discTransport M s he (X.w j) i h Q hQ

theorem centrePlace_over_disc (j : Fin (r + 1)) : M.PlaceReducesTo₂ (X.Q j 0) (X.w j) :=
  (((X.pt j 0 (by simp)).1 (X.Q j 0)).1 rfl).1

theorem disc_eq_of_place_over {j j' : Fin (r + 1)} (Q : HPlace Ω F) (h1 : M.PlaceReducesTo₂ Q (X.w j)) (h2 : M.PlaceReducesTo₂ Q (X.w j')) : j' = j :=
  X.pl.2.2.1 (eq_of_place_over_of_chart_eq (X.pl.2.2.2.2 j).1 h1 h2 (by rw [chart_discCentre_eq_inv, chart_discCentre_eq_inv]))

theorem imageDisc_inv_imageDisc (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (he' : PreservesIntegralConstants b M.t s.inv.σ)
    (j : Fin (r + 1)) : ImageDisc X he' (ImageDisc X he j) = j := by
  have h1 := push_place_over_imageDisc X s he j _ (centrePlace_over_disc X j)
  have h2 := push_place_over_imageDisc X s.inv he' _ _ h1
  rw [HPlace.inv_push] at h2
  exact disc_eq_of_place_over X _ (centrePlace_over_disc X j) h2

theorem imageDisc_imageDisc_inv (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (he' : PreservesIntegralConstants b M.t s.inv.σ)
    (j : Fin (r + 1)) : ImageDisc X he (ImageDisc X he' j) = j := by
  have h1 := push_place_over_imageDisc X s.inv he' j _ (centrePlace_over_disc X j)
  have h2 := push_place_over_imageDisc X s he _ _ h1
  rw [HPlace.push_inv] at h2
  exact disc_eq_of_place_over X _ (centrePlace_over_disc X j) h2

theorem map_mem_valuationRing_imageDisc {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (j : Fin (r + 1)) (a : F) (ha : a ∈ M.V (X.w j).1) :
    e a ∈ M.V (X.w (ImageDisc X he j)).1 := by
  obtain ⟨i, h, e'⟩ := imageDisc_spec X he j
  rw [e']
  exact (h _).2 (by simpa using ha)

theorem mem_valuationRing_of_map_mem_imageDisc {e : F ≃+* F} (he : PreservesIntegralConstants b M.t e) (j : Fin (r + 1)) (a : F)
    (ha : e a ∈ M.V (X.w (ImageDisc X he j)).1) : a ∈ M.V (X.w j).1 := by
  obtain ⟨i, h, e'⟩ := imageDisc_spec X he j
  rw [e'] at ha
  simpa using (h _).1 ha

theorem placeValue_reduction_imageDisc (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin (r + 1)) (a : F) (c : b.O)
    (hv : Val (X.w j).2 (M.red (X.w j).1 a) (b.r c)) :
    Val (X.w (ImageDisc X he j)).2 (M.red (X.w (ImageDisc X he j)).1 (s.σ a)) (b.r c) := by
  obtain ⟨i, h, e'⟩ := imageDisc_spec X he j
  rw [e']
  show Val (DiscTransport M he (X.w j) i h).2 (M.red i (s.σ a)) (b.r c)
  rw [red_map_eq_componentResidueFieldEquiv M s.σ (X.w j).1 i h a]
  exact PadicSections.G.LtL_Tr_val (ComponentResidueFieldEquiv M s.σ (X.w j).1 i h) (X.w j).2.1 _
    (fun z => PadicSections.G.placeTransport_mem _ (exists_componentResidueFieldEquiv_symm_algebraMap M he (X.w j).1 i h) (X.w j).2 z) _ (b.r c) (b.r c)
    (componentResidueFieldEquiv_algebraMap_r M s.σ (X.w j).1 i h c c (by simpa using hs c.1)) hv

theorem isUnif_reduction_imageDisc (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin (r + 1)) (a : F)
    (hu : IsUnif (X.w j).2 (M.red (X.w j).1 a)) :
    IsUnif (X.w (ImageDisc X he j)).2 (M.red (X.w (ImageDisc X he j)).1 (s.σ a)) := by
  obtain ⟨i, h, e'⟩ := imageDisc_spec X he j
  rw [e']
  show IsUnif (DiscTransport M he (X.w j) i h).2 (M.red i (s.σ a))
  rw [red_map_eq_componentResidueFieldEquiv M s.σ (X.w j).1 i h a]
  exact PadicSections.G.LtL_Tr_unif (ComponentResidueFieldEquiv M s.σ (X.w j).1 i h) (X.w j).2.1 _
    (fun z => PadicSections.G.placeTransport_mem _ (exists_componentResidueFieldEquiv_symm_algebraMap M he (X.w j).1 i h) (X.w j).2 z) _ hu

end O6A3
end PadicSections.G.LocalCurveModels
