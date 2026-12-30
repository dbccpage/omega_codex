import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Basic
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def U5c : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l)
  (ζ : S.K ≃+* S.K), OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → Iso σ → s.σ M.t = M.t → IsIsometricSubstitutionExtension₂ S X s σ ζ →
    S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom ∧ S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom

def U5s : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l)
  (ζ : S.K ≃+* S.K), OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → Iso σ → s.σ M.t = M.t → IsIsometricSubstitutionExtension₂ S X s σ ζ →
  S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom → S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom →
    ∃ s' : Module.End ℚ_[l] S.Z, (∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u)) ∧
      (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) ∧ S.C.toCe.IsRadiusContinuous S.C.toCe s'.toAddMonoidHom

def U5u : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
    [Algebra Ω F] [NormedField B] [Algebra κ B] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B)
    (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) g σ (m : ℕ) (gE : Module.End ℚ_[l] E.toSv.Z)
    (ζ : S.K ≃+* S.K) (s' : Module.End ℚ_[l] S.Z), OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → IsInverseFrobeniusPowerLift k σ m → s.σ M.t = M.t →
  E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ gE.toAddMonoidHom → IsIsometricSubstitutionExtension₂ S X s σ ζ →
  S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom → S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom →
  (∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u)) →
  (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → S.C.toCe.IsRadiusContinuous S.C.toCe s'.toAddMonoidHom →
    ∀ i u j, IsInducedByPoint X E i u j → ∃ i' u' j', IsInducedByPoint X E i' u' j' ∧ gE ∘ₗ j' = ((ε : ℤ) * l) ^ m • (j ∘ₗ s') ∧
      ∀ x ∈ M.V i, ∀ y ∈ M.V i, HasAffineCoordinates₂ u (M.red i x) (M.red i y) → HasAffineCoordinates₂ u' (M.red i' (s.σ.symm x) ^ l ^ m) (M.red i' (s.σ.symm y) ^ l ^ m) ∧ s.σ.symm x ∈ M.V i'

theorem U5_of_parts (hab : ExistsSemilinearSubstitution) (hc : U5c) (hs : U5s) (hu : U5u) : U5 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X s g σ m gE hg hgj hW ht hL
  obtain ⟨ζ, hz⟩ := hab l r f k ρ R Ω κ F P b M τ S X s g σ hg hgj hW.1 ht
  have hmo := hc l r f k ρ R Ω κ F P b M τ S X s g σ ζ hg hgj hW.1 ht hz
  obtain ⟨s', h1, h2, h3⟩ := hs l r f k ρ R Ω κ F P b M τ S X s g σ ζ hg hgj hW.1 ht hz hmo.1 hmo.2
  exact ⟨s', h2, h3, hu l f r k ρ R Ω κ F B P b a ε E Y M τ S X s g σ m gE ζ s' hg hgj hW ht hL hz hmo.1 hmo.2 h1 h2 h3⟩

end PadicSections.G.LocalCurveModels
