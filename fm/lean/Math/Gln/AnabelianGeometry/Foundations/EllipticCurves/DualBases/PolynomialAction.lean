import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.SumDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U4E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {B : Type} [NormedField B] [Algebra κ B]

theorem frobenius_eq_pow_smul (hC3 : C3) (hG4 : G4) (E : El P b a ε) (Y : TiltedEllipticCover E B) : ∀ x, E.V.π x = (((ε : ℤ) * l) ^ f) • x := by
  have wk := E.ok.2.2.2.2.2.1
  have hpow : (E.la : ℂ_[l]) ^ l ^ 2 = E.la := by
    have := congrArg Subtype.val E.ok.2.2.1
    simpa using this
  have hlam : (E.la : ℂ_[l]) ∈ k.1 := E.ok.2.2.2.1 _ hpow
  have hD : ∀ p i, (E.D.a p 0 i : ℂ_[l]) ∈ Subring.closure {(E.la : ℂ_[l])} := by
    intro p i
    have h1 : ((IntegerSubring₃ k).subtype (E.D.a p 0 i)) ∈ (Subring.closure {E.la}).map (IntegerSubring₃ k).subtype := ⟨_, wk.2.1 p i, rfl⟩
    rw [RingHom.map_closure, Set.image_singleton] at h1
    exact h1
  have hLf := (hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1
  exact (hC3 l f k ρ R E.toSv.K E.toSv.Z (Fin 0) P E.toSv.D E.toSv.C E.toSv.V (E.la : ℂ_[l]) ε Fin.elim0 wk.1 hlam hpow hD hLf
    (linearIndependent_empty_type)).1
end U4E


theorem map_aeval_of_commute {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (φ : A →+ A') (g : A →+ A) (h : A' →+ A')
    (hc : ∀ x, φ (g x) = h (φ x)) (c : Polynomial ℤ) :
    ∀ x, φ (Polynomial.aeval (g.toIntLinearMap : Module.End ℤ A) c x) = Polynomial.aeval (h.toIntLinearMap : Module.End ℤ A') c (φ x) := by
  induction c using Polynomial.induction_on with
  | C a =>
    intro x
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, map_zsmul]
  | add p q hp hq =>
    intro x
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a ih =>
    intro x
    have e : (Polynomial.C a * Polynomial.X ^ (m + 1) : Polynomial ℤ) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e]
    generalize Polynomial.C a * Polynomial.X ^ m = p at ih ⊢
    rw [map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih]
    congr 1
    exact hc x

section U4K
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem mu_add₃ (U : TiltedModelCover X Y) (z w : S.Z) (n : ℕ) : U.mu (z + w) n = U.mu z n + U.mu w n := by
  simp only [TiltedModelCover.mu, map_add, AddSubgroup.coe_add, Pi.add_apply]

def muAddMonoidHom (U : TiltedModelCover X Y) (n : ℕ) : S.Z →+ (∀ i, Pic B (U.L i)) :=
  AddMonoidHom.mk' (fun z => U.mu z n) (fun z w => mu_add₃ U z w n)

theorem muAddMonoidHom_apply (U : TiltedModelCover X Y) (n : ℕ) (z : S.Z) : muAddMonoidHom U n z = U.mu z n := rfl

theorem mu_aeval_eq_aeval_push (U : TiltedModelCover X Y) (i : Fin M.n) (s : ConstantPreservingAut₃ B (U.L i))
    (hπ : ∀ w n, U.mu (S.V.π w) n i = Pic.push s (U.mu w n i)) (c : Polynomial ℤ) (w : S.Z) (n : ℕ) :
    U.mu (Polynomial.aeval (S.V.π.toLinearMap.toAddMonoidHom.toIntLinearMap : Module.End ℤ S.Z) c w) n i =
      Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ _) c (U.mu w n i) :=
  map_aeval_of_commute ((Pi.evalAddMonoidHom (fun i => Pic B (U.L i)) i).comp (muAddMonoidHom U n)) S.V.π.toLinearMap.toAddMonoidHom
    (Pic.push s) (fun x => hπ x n) c w
end U4K
end PadicSections.G.LocalCurveModels
