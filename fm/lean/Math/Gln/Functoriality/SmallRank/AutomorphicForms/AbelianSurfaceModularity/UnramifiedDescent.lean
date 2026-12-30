import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.SerreFlat
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob cf)
open EllipticTateModule (SplC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary

theorem down : Down := by
  intro l _ p F K E₀ _ _ ι R π π' tF tK gK imaginaryQuadratic₂ ru sp rep ir w₂ w' ⟨B, hπ⟩ ⟨B₁, hA⟩ sK P hP hp
  have := tF.2
  have := tK.2
  have fE := imaginaryQuadratic₂.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := TwoFieldGluing.galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW bcX (cuspCMOf chebotarevDegreeOne_holds) hFK (le_sup_left : K ≤ K ⊔ E₀) w' ι rep ir frF (B := B ∪ B₁)
    fun P hP o d => by
      obtain ⟨a, f⟩ := hA P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) (d.trans (Gal_anti le_sup_right))
      exact TwoFieldGluing.sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) a f (frF P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o))
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := bcX F (K ⊔ E₀) gL.1 π w₂
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine trEq' _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine Sl.sph_down LocalLanglandsCorrespondence.Top.theoremC adj gL w₂.1 W.1 wA hP
    (fun g hg => mem_Gal_sup.2 ⟨ru P hP hp hg, sp P hP hp (Ine_le_Dec P hg.1)⟩) fun Q hQ e => ?_
  have hpQ : (p : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q p).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P p).2 hp)
  exact (ex Q hQ (sK Q hQ hpQ) fun g hg => mem_Gal_sup.2 ⟨hg.2, sp Q hQ hpQ hg.1⟩).1

namespace SphericalDescentParameters
theorem inj {l : ℕ} [Fact l.Prime] : Function.Injective (algebraMap (Ol l) (Ql l)) :=
  FaithfulSMul.algebraMap_injective _ _
theorem charpoly_eq_of_iso₂ {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') {g : G} (hg : g ∈ H) :
    (r' g).val.charpoly = (r g).val.charpoly := by
  obtain ⟨Y, hY⟩ := h
  have e₂ : (r' g).val = Y.val * (r g).val * (Y⁻¹).val := congrArg Units.val (hY g hg)
  have e₃ : (Y⁻¹).val * (Y.val * (r g).val) = (r g).val := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [e₂, Matrix.charpoly_mul_comm, e₃]
theorem one_of_iso {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') {g : G} (hg : g ∈ H)
    (e : r' g = 1) : r g = 1 := by
  obtain ⟨Y, hY⟩ := h
  have e₁ := hY g hg
  rw [e] at e₁
  have : r g = Y⁻¹ * (Y * r g * Y⁻¹) * Y := by group
  rw [this, ← e₁]; group
end SphericalDescentParameters

theorem par : Par := by
  intro l _ F _ ι R π tF rep ir w ⟨B, hπ⟩ P hP hl hS
  have := tF.2
  have := tF.1
  obtain ⟨R', rep', ss', fr'⟩ := galGL F π l ι w
  have sq : ∀ P hP, (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R' (hp2 π P hP) := fun P hP hl ⟨_, s⟩ => fr' P hP hl s
  have f₁ : AutomorphicRepresentationsGL.HasFr F ι (gen R) (PrimeCyclicDescent.tf π) := ⟨B, fun P hP o => by
    have f := (hπ P hP o).2
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have f₂ : AutomorphicRepresentationsGL.HasFr F ι (gen R') (PrimeCyclicDescent.tf π) := ⟨insert l B, fun P hP o => by
    have f := sq P hP (o l (by simp) Fact.out) (hπ P hP (PotentialModularityFields₂.off_mono (Finset.subset_insert _ _) o)).1
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have Y := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) 2 l F ι (gen R) (gen R') (PrimeCyclicDescent.tf π) inferInstance
    (AutomorphicRepresentationsGL.isRep_genericFibre rep) (AutomorphicRepresentationsGL.isRep_genericFibre rep') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ir)) ss' f₁ f₂
  have f := sq P hP hl hS
  refine ⟨fun g hg => ?_, fun φ h => ?_⟩
  · have e₂ := SphericalDescentParameters.one_of_iso Y hg.2 (PrimeCyclicDescent.unr_gen f.1 g hg)
    have h₃ : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (R g) =
        Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) 1 := by rw [map_one]; exact e₂
    exact Units.ext (Matrix.ext fun i j => SphericalDescentParameters.inj (congrArg (fun x : GL (Fin 2) (Ql l) => x.val i j) h₃))
  · exact (congrArg (Polynomial.map ι.toRingHom) (SphericalDescentParameters.charpoly_eq_of_iso₂ Y (inv_mem h.1))).symm.trans (f.2 φ h)

end TotallyRealModularity.AbelianSurfaceAuxiliary
