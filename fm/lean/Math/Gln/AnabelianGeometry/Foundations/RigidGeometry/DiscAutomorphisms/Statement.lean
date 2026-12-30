import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Statement
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6StD
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

def IsDiscSubstitution (S : Sv P r) (ζ : S.K →+* S.K) : Prop := ∃ (π : Equiv.Perm (Fin (r + 1))) (U : S.Kˣ),
  (∀ j i, i < 0 → S.C.co U j i = 0) ∧ (∀ j, ‖S.C.co U j 0‖ < 1 ∧ ‖S.C.co U j 1‖ = 1) ∧ (∀ j i, ‖S.C.co U j i‖ ≤ 1) ∧
    ∀ x j m, HasSum (fun n : ℤ => S.C.co x (π j) n * S.C.co ((U ^ n : S.Kˣ) : S.K) j m) (S.C.co (ζ x) j m)

def IsIsometricSubstitutionExtension (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (ζ : S.K ≃+* S.K) : Prop :=
  (∀ x, X.ex (s.σ x) = ζ (X.ex x)) ∧ (∀ x, ‖ζ x‖ ≤ ‖x‖ ∧ ‖ζ.symm x‖ ≤ ‖x‖) ∧ (∀ c, ζ (S.C.c c) = S.C.c c) ∧
    IsCoeffwiseContinuous S.C.toLr ζ ∧ IsCoeffwiseContinuous S.C.toLr ζ.symm ∧ IsDiscSubstitution S ζ.toRingHom ∧ IsDiscSubstitution S ζ.symm.toRingHom
end O6StD

def O6c : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (ζ : S.K ≃+* S.K),
  OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → IsIsometricSubstitutionExtension S X s ζ →
    S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom ∧ S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom

def O6d : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (ζ : S.K ≃+* S.K),
  OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → IsIsometricSubstitutionExtension S X s ζ → ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ x) ∧ S.CoverSeriesCondition (ζ.symm x)

def O6e : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (ζ : S.K ≃+* S.K),
  OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → IsIsometricSubstitutionExtension S X s ζ →
  S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom → S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom →
    ∃ s' : Module.End ℚ_[l] S.Z, (∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u)) ∧
      ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)

def O6f : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R)
  (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ
  (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (ζ : S.K ≃+* S.K) (s' : Module.End ℚ_[l] S.Z),
  OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → IsIsometricSubstitutionExtension S X s ζ →
  S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom → S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom → (∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ x) ∧ S.CoverSeriesCondition (ζ.symm x)) →
  (∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u)) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) →
  ∀ (T : Tm E S S') (W : DoubleSeries S S') α w J J', T.ComparesIdealsNearOne W α w → T.ComputesComposite J J' →
    ∃ (T' : Tm E S S') (α' w' : _), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (J ∘ₗ s') J' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)

def ExistsSubstitutionExtension : Prop := ∀ (l r f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F),
  OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → ∃ ζ : S.K ≃+* S.K, IsIsometricSubstitutionExtension S X s ζ

theorem disc_automorphisms_of_existsSubstitutionExtension (hab : ExistsSubstitutionExtension) (hc : O6c) (hd : O6d) (he : O6e) (hf : O6f) : O6 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X s hs ht hτ
  obtain ⟨ζ, hz⟩ := hab l r f k ρ R Ω κ F P b M τ S X s hs ht hτ
  have hmo := hc l r f k ρ R Ω κ F P b M τ S X s ζ hs ht hτ hz
  have hrk := hd l r f k ρ R Ω κ F P b M τ S X s ζ hs ht hτ hz
  obtain ⟨s', hs1, hs2⟩ := he l r f k ρ R Ω κ F P b M τ S X s ζ hs ht hτ hz hmo.1 hmo.2
  refine ⟨ζ, s', ⟨hmo.1, hmo.2, hz.2.2.1, fun x hx => (hrk x hx).1, hs1⟩, hz.1, hs2, ?_⟩
  intro T W α w J J' h1 h2
  exact hf l f r r' k ρ R Ω κ P b a ε E S S' F M τ X s ζ s' hs ht hτ hz hmo.1 hmo.2 hrk hs1 hs2 T W α w J J' h1 h2

end PadicSections.G.LocalCurveModels
