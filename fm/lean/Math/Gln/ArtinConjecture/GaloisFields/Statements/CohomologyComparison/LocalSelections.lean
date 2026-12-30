import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountGenericTwist
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems

section loc
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) (w : RamanujanSelberg.Pl D.K)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (Uw : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))

def NebentypusEigenspace : Submodule ℂ (Fix σ Uw) :=
  ⨅ (u : FiniteAdelicGL₁₁ D) (_ : u ∈ LevelSubgroup D n cc) (_ : ∀ w', w' ≠ w → comp D u w' = 1)
    (g : GL (Fin D.N) (w.adicCompletion D.K)) (_ : comp D u w = g.val),
    LinearMap.ker ((σ.π g - inverseNebentypusValue f u • 1).comp (Fix σ Uw).subtype)

def gE {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (P : Set ℂ) : Submodule ℂ V :=
  ⨆ a ∈ P, T.maxGenEigenspace a
end loc

def OrdinaryLocalLineOrZero : Prop := ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → GenTw → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → TwistedLocalIntegrality → GelfandKazhdanDuality →
  ∀ (B : Base) (D : Datum B) (c : Coef B), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    HasWt (basic D) φ →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hp : (B.p : 𝓞 D.K) ∈ w.1.asIdeal)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w.1) D.N), ArtinGalois.Aut.Loc w.1 φ σ →
  ∀ Uw : Subgroup (GL (Fin D.N) (w.1.adicCompletion D.K)), (Uw : Set _) = UpLoc f cc w.1 →
  ∀ (t : GL (Fin D.N) (w.1.adicCompletion D.K)) (Tz : Fix σ Uw →ₗ[ℂ] Fix σ Uw),
    t.val = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) →
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw t Tz →
    ((∀ v : D.P, PlaceLiesAbove w.1 v.1 → Ord (lamOf χ) v.1 (χ.χ v) w.1 φ) →
      Module.finrank ℂ ↥(NebentypusEigenspace f cc w.1 σ Uw ⊓
        gE Tz {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)‖}) = 1) ∧
    (¬ (∀ v : D.P, PlaceLiesAbove w.1 v.1 → Ord (lamOf χ) v.1 (χ.χ v) w.1 φ) →
      NebentypusEigenspace f cc w.1 σ Uw ⊓ gE Tz {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)‖} = ⊥)

def TwoBlockLocalLineOrZero : Prop := ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → GenTw → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → GelfandKazhdanDuality →
  ∀ (B : Base) (D : Datum B) (c : Coef B), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : Fin D.r), n ≠ 0 → PlaceLiesAbove w.1 (D.q i n) →
  ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w.1) D.N, ArtinGalois.Aut.Loc w.1 φ σ →
  ∀ Uw : Subgroup (GL (Fin D.N) (w.1.adicCompletion D.K)), (Uw : Set _) = UpLoc f cc w.1 →
  ∀ emb : (D.q i n).adicCompletion D.F →+* w.1.adicCompletion D.K,
    (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) →
  ∀ (P M : ℕ → Fix σ Uw →ₗ[ℂ] Fix σ Uw) (tP tM : ℕ → GL (Fin D.N) (w.1.adicCompletion D.K)),
    (∀ k ≤ B.b + 1, (tP k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < k then
      (if Str D w.1 then emb (D.unif i n) else (emb (D.unif i n))⁻¹) else 1) ∧ ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw (tP k) (P k)) →
    (∀ k ≤ B.b, (tM k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < B.b + 1 + k then
      (if Str D w.1 then emb (D.unif i n) else (emb (D.unif i n))⁻¹) else 1) ∧ ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw (tM k) (M k)) →
    let X : Submodule ℂ (Fix σ Uw) := NebentypusEigenspace f cc w.1 σ Uw ⊓ gE (P (B.b + 1)) {a | ‖B.iC.symm a‖ = 1} ⊓
      (⨅ j : Fin (B.b + 2), gE (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • P j.val -
        B.iC ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) {a | ‖B.iC.symm a‖ < 1}) ⊓
      (⨅ j : Fin (B.b + 1), gE (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • M j.val -
        B.iC (Nat.choose B.b j.val : Ql B.p) • P (B.b + 1)) {a | ‖B.iC.symm a‖ < 1})
    (Blk χ i n w.1 φ → Module.finrank ℂ ↥X = 1) ∧ (¬ Blk χ i n w.1 φ → X = ⊥)

def CountOpsN4 : Prop := OrdinaryLocalLineOrZero → TwoBlockLocalLineOrZero → CountOpsN3
end ArtinGalois.Fam
