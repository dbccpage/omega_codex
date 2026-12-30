import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem numberField_of_le₂ {E L : Fld} [NumberField L] (h : E ≤ L) : NumberField E :=
  { to_finiteDimensional := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective }
theorem weakBaseChange_cancel {k K E : Fld} [NumberField k] [NumberField K] [NumberField E] (h : k ≤ K) (h' : K ≤ E)
    {A : Isob k} {A' : Isob K} {A'' : Isob E} (a : WBC h A A') (b : WBC (h.trans h') A A'') : WBC h' A' A'' := by
  filter_upwards [b, BaseChangeAndInduction.eventually_placeUnder (h := h') a] with u e₁ e₂
  rw [e₁, e₂, Multiset.map_map, BaseChangeAndInduction.placeUnder_trans₂ h h', BaseChangeAndInduction.fd_trans h h']
  exact Multiset.map_congr rfl fun x _ => pow_mul x _ _
theorem nB (f0 : F0) (f1 : F1) (t : NRt) (ch : SubextensionChains) (n0 : DecompositionFieldRelation) : SystemGammaFactors := by
  intro k _ _ hb L _ _ gl hU K _ h A B A' B' w hKL sA sB uA' uB' wA wB
  obtain ⟨-, cm, -, -⟩ := f0 k hb L gl.1
  have : IsCMField K := cm K h hKL
  have bK : Base K := (f0 k hb K h).1
  have gK : GalOver K L := ⟨hKL, fun x hx y hy => gl.2 x (Gal_anti h hx) y hy⟩
  have uK : Unr K L := fun P hP => (inf_le_inf_left _ (Gal_anti h)).trans (hU P hP)
  obtain ⟨P, hP, rfl⟩ := (f1 K L gK).2.2.2.2.2.1 w
  obtain ⟨E, D, c⟩ := (f1 k L gl).2.2.2.2.2.2 P hP
  obtain ⟨E₂, D₂, -⟩ := (f1 K L gK).2.2.2.2.2.2 P hP
  have := numberField_of_le₂ D.2.1
  have := numberField_of_le₂ D₂.2.1
  have l : E ≤ E₂ := gal_le_gal_iff.1 (by
    rw [D.2.2, D₂.2.2]; exact sup_le_sup_right (inf_le_inf_left _ (Gal_anti h)) _)
  obtain ⟨A₁, u₁, a₁⟩ := sA.2 E D.1 D.2.1
  obtain ⟨B₁, v₁, b₁⟩ := sB.2 E D.1 D.2.1
  obtain ⟨A₂, u₂, a₂⟩ := sA.2 E₂ (h.trans D₂.1) D₂.2.1
  obtain ⟨B₂, v₂, b₂⟩ := sB.2 E₂ (h.trans D₂.1) D₂.2.1
  have sys : ∀ {X : Isob k} {X' : Isob K}, Sys L X → AutomorphicTensorProduct.Unit X' → WBC h X X' → Sys L X' := fun s u x =>
    ⟨u, fun F _ hF hFL => by
      obtain ⟨Y, uY, wY⟩ := s.2 F (h.trans hF) hFL
      exact ⟨Y, uY, weakBaseChange_cancel h hF x wY⟩⟩
  obtain ⟨d1, -, -⟩ := (f1 k L gl).2.2.2.1 E E₂ l P hP
  obtain ⟨d2, d3, -⟩ := (f1 k L gl).2.2.2.1 K E₂ D₂.1 P hP
  have N0 := n0 k hb L gl hU E P hP D A B A₁ B₁ sA sB u₁ v₁ a₁ b₁
  have N1 := ch k hb L gl hU E E₂ D.1 l A B A₁ B₁ A₂ B₂ (PolarisedDeformation.pt E₂ P hP).v D₂.2.1 (c (hU P hP) E₂ l D₂.2.1) sA sB u₁ v₁ u₂ v₂
    a₁ b₁ a₂ b₂
  have N2 := n0 K bK L gK uK E₂ P hP D₂ A' B' A₂ B₂ (sys sA uA' wA) (sys sB uB' wB) u₂ v₂
    (weakBaseChange_cancel h D₂.1 wA a₂) (weakBaseChange_cancel h D₂.1 wB b₂)
  have N3 : LocalBaseChangeRelation (D.1.trans l) A B A₂ B₂ (PolarisedDeformation.pt E₂ P hP).v :=
    ((t k E E₂ D.1 l A B A₁ B₁ A₂ B₂ (PolarisedDeformation.pt E₂ P hP).v).2.2 N1).1 (d1 ▸ N0)
  have N4 := ((t k K E₂ h D₂.1 A B A' B' A₂ B₂ (PolarisedDeformation.pt E₂ P hP).v).2.2 N2).2
    (d3 (by rw [D₂.2.2]; exact le_sup_left)) N3
  rwa [d2] at N4
end CMBaseChange
