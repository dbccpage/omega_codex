import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergFunctionalEquation₃
open ArtinGalois ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.AutomorphicParameterComparison
variable {F : Type} [Field F] [NumberField F]

theorem exFld (K : Type) [Field K] [NumberField K] :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (K ≃+* k) := by
  let φ : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional ℚ φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  exact ⟨φ.fieldRange, ⟨⟩, ⟨e.toRingEquiv⟩⟩

theorem herm (f : RamanujanSelberg.Form F) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) :
    a.map (fun z => star z) = a.map (fun z => z⁻¹) := by
  obtain ⟨L, _, ⟨e⟩⟩ := exFld F
  obtain ⟨y, hn, hs, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨⟨⟨N, P⟩, hN, hU⟩, r, -⟩ := CyclicBaseChange.FormCuspidalModel.rel e.symm y
  obtain ⟨p, q⟩ := hs v a h
  have h1 := (r.hsph v).2 p
  have h2 : AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a := (r.hsat v p).trans q
  have := BaseChangeAndInduction.UnitarityOfLifts.sat_conj BaseChangeAndInduction.Main.exponentBounds_holds P hN hU _ h1
  rw [h2] at this
  simpa using this

theorem ps_inv (f : RamanujanSelberg.Form F) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) (m : ℕ) :
    ps (a.map fun z => z⁻¹) m = star (ps a m) := by
  rw [← herm f h, ps, ps, Multiset.map_map, ← starRingEnd_apply, map_multiset_sum, Multiset.map_map]
  simp

theorem sat_uniq (hF : AutomorphicRepresentation.FormLink) {n : ℕ} {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) (hu : π.Unitary)
    {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ} (ha : π.HasSatakeParameters v a) (hb : π.HasSatakeParameters v b) : a = b := by
  obtain ⟨-, -, φ, -, hne, hs⟩ := (hF F).1 n π hc hu
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hne (hs v a ha) (hs v b hb)

theorem contra_ae (hF : AutomorphicRepresentation.FormLink) {f g : RamanujanSelberg.Form F} {π : AutomorphicRepresentation.Rep F f.n} {π' : AutomorphicRepresentation.Rep F g.n}
    (hf : RepOf f π) (hg : RepOf g π') {t : ℝ} (h : CompletedLFunctionResults.Contra π π' t) :
    EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => star (cuspFormDatum f v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I * m) := by
  obtain ⟨a, ha, hb⟩ := h
  obtain ⟨cf, uf, sf⟩ := hf
  obtain ⟨cg, ug, sg⟩ := hg
  filter_upwards [ha, hb, sf, sg] with v ha hb ⟨x, xf, xπ⟩ ⟨y, yg, yπ⟩ m hm
  have e1 := sat_uniq hF cf uf ha xπ
  have e2 := sat_uniq hF cg ug hb yπ
  subst e2
  simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f xf, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g yg, CompletedLFunctionResults.contra, e1]
  rw [← ps_inv f xf m, ps, ps, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply, div_eq_mul_inv, mul_pow]
  rw [mul_comm ((_ : ℂ) ^ m), ← Complex.cpow_nat_mul]
  ring_nf

theorem no_contra (hF : AutomorphicRepresentation.FormLink) {f g : RamanujanSelberg.Form F} {π : AutomorphicRepresentation.Rep F f.n} {π' : AutomorphicRepresentation.Rep F g.n}
    (hf : RepOf f π) (hg : RepOf g π')
    (h : ∀ t : ℝ, ¬ EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => star (cuspFormDatum f v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I * m)) :
    ∀ t, ¬ CompletedLFunctionResults.Contra π π' t := fun t c => h t (contra_ae hF hf hg c)

end ArtinGaloisProofs.RankinSelbergFunctionalEquation₃
