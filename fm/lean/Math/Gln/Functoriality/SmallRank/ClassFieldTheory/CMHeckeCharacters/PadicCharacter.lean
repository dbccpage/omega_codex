import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CMHeckeCharacter
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
theorem frob_rc (ι : Ql l ≃+* ℂ) (θ : G → (Ol l)ˣ) {χ : Hecke K} (hc : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l)) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) :
    Unram K P (PolarisedDeformation.c1 θ) ∧ ∀ φ, IsFrob K P φ → (gen (PolarisedDeformation.c1 θ) φ⁻¹).val.charpoly.map ι.toRingHom =
      X - C (χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂ) := by
  refine ⟨fun g hg => PolarisedDeformation.quotientKrullDim.c1_one θ (Units.ext (Subtype.ext (by simpa using PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u hg))), fun φ hφ => ?_⟩
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi : ∀ x ∈ CharactersWithLocalConditions.Gal K, ∀ y ∈ CharactersWithLocalConditions.Gal K, ((θ (x * y) : Ol l) : Ql l) = ((θ x : Ol l) : Ql l) * ((θ y : Ol l) : Ql l) := hc.1.1
  have m1 : ((θ 1 : Ol l) : Ql l) = 1 := hc.1.2.1
  have q1 : ((θ φ⁻¹ : Ol l) : Ql l) = ((θ (WeilDeligneTheory.Phi K P) : Ol l) : Ql l) := by
    have a := PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u p2
    rw [mi _ hφ.1 _ p1] at a
    have b := mi _ (inv_mem hφ.1) _ hφ.1
    rw [inv_mul_cancel, m1] at b
    calc ((θ φ⁻¹ : Ol l) : Ql l) = ((θ φ⁻¹ : Ol l) : Ql l) * (((θ φ : Ol l) : Ql l) * ((θ (WeilDeligneTheory.Phi K P) : Ol l) : Ql l)) := by
          rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  rw [PolarisedDeformation.quotientKrullDim.charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, PolarisedDeformation.quotientKrullDim.c1_val, q1]
  congr 2
  exact PolarisedDeformation.quotientKrullDim.rc_phi hc hP hl u
theorem frob_w (ι : Ql l ≃+* ℂ) (θ : G → (Ol l)ˣ) {χ : Hecke K} (hc : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l)) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {w : AdelicSymplecticBasics.Pl K} (h : w.asIdeal = P.comap (algebraMap (𝓞 K) Zb)) (u : χ.Unr w) :
    Unram K P (PolarisedDeformation.c1 θ) ∧ ∀ φ, IsFrob K P φ → (gen (PolarisedDeformation.c1 θ) φ⁻¹).val.charpoly.map ι.toRingHom =
      X - C (χ.loc w (SymplecticTransfer.unif w) : ℂ) := by
  obtain rfl : w = (AutomorphicRepresentationsGL.ptk K P hP).v := IsDedekindDomain.HeightOneSpectrum.ext (h.trans (AutomorphicRepresentationsGL.ptk K P hP).ov.symm)
  exact frob_rc ι θ hc hP hl u
end UnitaryTraceFormula.CMHeckeCharacter
