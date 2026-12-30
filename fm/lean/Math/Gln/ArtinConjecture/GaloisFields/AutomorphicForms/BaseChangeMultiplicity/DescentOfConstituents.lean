import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.IndependentPieces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Main
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.MultiplicityBound
open UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.AdelicMatching UnitaryBaseChange.InertHeckeOperators
set_option maxHeartbeats 800000 in
theorem down3m (inp : LocalGlobalInputs₂) (up : AbstractAscent) {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
    {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
    (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (a : EmbeddingWeights E n) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅))
    (I : Module.End ℂ MH.Y) (a₀ : ℂ) (m : ℕ) (s : Matrix (Fin m) (Fin m) ℂ) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n)
    (ida : IdAll Z ∅ MG MH I a₀) (hp : UnitsSideCuspidalDecomposition Z a MH I m s) (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer)
    (descentField1 : ∀ w ∈ Z.SB, Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w))
    (hdim : ∀ w ∈ Z.SB, Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2)
    (Pi : Cusp E (Fin (2 * n + 1))) {r : ℕ} (N : Fin r → Submodule ℂ MG.Y) (hN : ∀ i, IsIrreducibleSubrepresentation MG (N i)) (ind : iSupIndep N)
    (ty : ∀ i, TyA Z MG (N i)) (sp : ∀ i, IsSphericalAtNonsplitPlaces Z MG (N i)) (R : ∀ i, IsBaseChangeOfConstituent Z a MG (N i) Pi) (l : s.trace ≠ 0) :
    ‖a₀‖ * r ≤ ‖s.trace‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have m0 : s.trace ≠ 0 → 0 < m := fun h => Nat.pos_of_ne_zero fun e => h (by subst e; simp [Matrix.trace])
  obtain ⟨W, cW⟩ := LocT.half_sup (∅ : Finset (Pl E)) fun w hw => by simp at hw
  obtain ⟨u, -⟩ := (LocT.W_inf W).nonempty
  have hG := (ida.2 W u cW).hG
  have hH := (ida.2 W u cW).hH
  have lo := loc inp.1 E n 𝔅 A Z hE hn
  have adm : ∀ {H : Type} [Group H] [TopologicalSpace H] {ρ ρ' : Rp H}, AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → SymplecticTransfer.Admis ρ'.π → SymplecticTransfer.Admis ρ.π :=
    fun h a => LocalHarmonicAnalysis.RestrictedProductFlath.admissible_of_rIso h a
  let i0 : Fin r := ⟨0, hr⟩
  have j : ∀ w ∈ Z.SB, ∃ ρ, IsSplitLocalComponent₂ MG (N i0) w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ (Pi.loc w) := fun w hw => by
    obtain ⟨ρ, σ, a, b⟩ := ty i0 w hw
    exact ⟨ρ, a, jacquetLanglandsSupercuspidal_iso_cusp_component b ((R i0).div w hw ρ σ a b)⟩
  obtain ⟨N₀, k, e, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hp.down Pi (R i0).coh (fun w h => (j w h).elim fun _ h => h.2.1) (m0 l)
  have : ∀ w, ∃ ρ, (cP w ≠ w → IsSplitLocalComponent₂ MG (N i0) w ρ) ∧ (∀ hw, ρ = Z.pull hw (Pi.loc w)) ∧
      (w ∈ Z.SB → IsJacquetLanglandsSupercuspidal (n := n) ρ (Pi.loc w)) ∧ ρ.Good ∧ SymplecticTransfer.Admis ρ.π := fun w => by
    by_cases hw : w ∈ Z.SB
    · refine (j w hw).imp fun ρ h => ⟨fun _ => h.1, fun h => (h hw).elim, fun _ => h.2, ⟨h.1.1, h.1.2.1⟩, ?_⟩
      obtain ⟨⟨ρ', a, b⟩, q⟩ := (lo.1 MG (N i0) hG (hN i0)).1 w (Z.Conj_ne_and_conj_mem w hw).1
      exact adm (q _ _ h.1 a) b
    · obtain ⟨⟨ρ', a, b⟩, q⟩ := lo.2 MH N₀ hH d1 w
      exact ⟨_, (R i0).split w hw, fun _ => rfl, fun h => (hw h).elim, ⟨(d2.1 w hw).1, (d2.1 w hw).2.1⟩,
        adm (q _ _ (d2.1 w hw) a) b⟩
  choose ρ r1 r2 r3 r4 using this
  have : ∀ v : NonsplitPlace E, ∃ σ z, (IsInertLocalComponent Z MG (N i0) v.2 σ ∧ AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧
      Module.finrank ℂ (gen σ (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig z))) = mz z) ∧
      Neg z ∧ AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v.1).1) (uEig z) := fun v => by
    obtain ⟨σ, a, b⟩ := sp i0 v.1 v.2
    obtain ⟨⟨σ', a', b'⟩, q⟩ := (lo.1 MG (N i0) hG (hN i0)).2 v.1 v.2
    obtain ⟨-, z, z1, -, z3, z4⟩ := (inp.2.2.2.2.1 E n v.1 hE v.2 hn σ a.1 a.2.1 (adm (q _ _ a a') b')).1 b
    obtain ⟨z', y1, y2⟩ := (R i0).unr v.1 v.2 σ a b
    exact ⟨σ, z, ⟨a, b, z3⟩, z1, y2 _ (z4 z' y1).symm⟩
  choose σ z h1 h2 using this
  have C : Cx Z ∅ a MG MH I a₀ s W Pi ρ z N₀ k e A := ⟨inp, up, UnitaryDescentAscent.core, UnitaryBaseChange.proj, UnitaryDescentAscent.iso', hE, hn, ida, hp, cW, (R i0).coh,
    fun w h => by simp at h, r2, r3, r4, h2, d1, d2, d4, d5, d6, d7, d8, d9, d3⟩
  obtain ⟨u, hu, L, S, T, U⟩ := C.setup
  obtain ⟨hkc, -, hkw⟩ := UnitaryBaseChange.IwahoriExponentSpaces.asm UnitaryBaseChange.mult UnitaryBaseChange.UnitaryIwahoriSubgroup.iwahoriOperatorEigenvalues_holds UnitaryBaseChange.UnitaryIwahoriSubgroup.iwahoriSemigroupProperties_holds UnitaryBaseChange.UnitaryIwahoriSubgroup.intertwinerFunctionals_thirdCondition_holds UnitaryBaseChange.SphericalIntertwinerFunctionals.c1' UnitaryBaseChange.SphericalIntertwinerFunctionals.c2' UnitaryBaseChange.NegativeChamberSatake.exists_satake_conjugate_negativeChamber
  have hρ : ∀ i w, cP w ≠ w → IsSplitLocalComponent₂ MG (N i) w (ρ w) := fun i w hc => by
    by_cases hw : w ∈ Z.SB
    · obtain ⟨ρ', σ', a, b⟩ := ty i w hw
      have b' := jacquetLanglandsSupercuspidal_iso_cusp_component b ((R i).div w hw ρ' σ' a b)
      have iso := UQ.jacquetLanglandsSupercuspidal_unique_left Z J hw (descentField1 w hw) (hdim w hw) a.1 a.2.1 (r4 w).1.1 (r4 w).1.2 b' (r3 w hw)
      exact (UnitaryBaseChange.harmonicCochain_statement_holds E n 𝔅 Z).1 MG (N i) w ρ' (ρ w) a iso
    · rw [r2 w hw]; exact (R i).split w hw hc
  have : ∀ i (v : NonsplitPlace E), ∃ σ', IsInertLocalComponent Z MG (N i) v.2 σ' ∧ AutomorphicRepresentationsGL.Fixes σ' (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧
      Module.finrank ℂ (gen σ' (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v)))) = mz (z v) := fun i v => by
    obtain ⟨σ', a, b⟩ := sp i v.1 v.2
    obtain ⟨⟨σ'', a', b'⟩, q⟩ := (lo.1 MG (N i) hG (hN i)).2 v.1 v.2
    have ad := adm (q _ _ a a') b'
    obtain ⟨z', y1, y2⟩ := (R i).unr v.1 v.2 σ' a b
    have e1 : AutomorphicRepresentationsGL.ms (uEig (z v)) = AutomorphicRepresentationsGL.ms (uEig z') := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (h2 v).2 (y2 _ rfl)
    have sq := (hkw E n v.1 hE v.2 hn σ' a.1 a.2.1 ad b z' (z v) y1).2 e1
    exact ⟨σ', a, b, hkc E n v.1 hE v.2 hn σ' a.1 a.2.1 ad b (z v) (h2 v).1 sq⟩
  choose σi hσi using this
  exact cl3m C U N hN ind hρ σi hσi
end ArtinGaloisProofs.MultiplicityBound
