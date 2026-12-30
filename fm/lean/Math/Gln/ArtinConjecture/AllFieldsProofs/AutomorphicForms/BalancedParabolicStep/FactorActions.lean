import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.OccurrenceLemmas
open scoped Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL)
open AutomorphicCohomology (TS principalLevel₂ IsSph)
open AutomorphicCohomology.ProductLevelAction AutomorphicCohomology.ParabolicPrincipalLevel

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem setup (S : Finset (Pl E)) (m : Pl E → ℕ) (hm : ∀ v ∉ S, m v = 0) (a b : ℕ) :
    ∃ (aA : (principalLevel₂ (E := E) a m).Act (TS S a)) (aB : (principalLevel₂ (E := E) b m).Act (TS S b))
      (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act
        (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)),
      IsSph aA ∧ IsSph aB ∧
      (∀ s, B.op (MvPolynomial.rename (Prod.map id Sum.inl) s) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
        (aA.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) ∧
      (∀ s, B.op (MvPolynomial.rename (Prod.map id Sum.inr) s) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
        (aB.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) ∧
      (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
        (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈
          (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) ∧
      (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
        (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈
          (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) := by
  obtain ⟨aA, hAs⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act (principalLevel₂ a m) S (ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S hm a)
  obtain ⟨aB, hBs⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act (principalLevel₂ b m) S (ArtinGaloisProofs.t5_step.principalLevel_isLevel_all_ranks m S hm b)
  obtain ⟨B, hB1, hB2⟩ := exists_act (K := (principalLevel₂ (E := E) a m).K) (K' := (principalLevel₂ (E := E) b m).K)
    (V := {v : Pl E // v ∉ S}) (α := Fin a) (β := Fin b) aA aB
  refine ⟨aA, aB, B, hAs, hBs, hB1, hB2, fun v i => ?_, fun v i => ?_⟩
  · have h := hB1 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inl_ideal (K' := (principalLevel₂ (E := E) b m).K) (hAs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inl (GLa E a) (GLa E b)) (aA.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInl _ _ (aA.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this
  · have h := hB2 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inr_ideal (K := (principalLevel₂ (E := E) a m).K) (hBs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) (GLa E b)) (aB.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInr _ _ (aB.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this

def wHom {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) : GLq E N →* Matrix l.δ l.δ ℂ :=
  (ArtinAllFieldsProofs.P3_11.lR l).comp (MonoidHom.mk' (fun γ τ => Matrix.GeneralLinearGroup.map τ γ)
    fun γ γ' => funext fun τ => map_mul _ γ γ')

theorem wHom_ent {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) (γ : GLq E N) :
    wHom l γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := rfl

def kronHom {Γ Γ' δ δ' : Type} [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
    (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ) : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ where
  toFun g := W₁ g.1 ⊗ₖ W₂ g.2
  map_one' := by rw [Prod.fst_one, Prod.snd_one, map_one, map_one, Matrix.one_kronecker_one]
  map_mul' g h := by rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, Matrix.mul_kronecker_mul]

theorem kronHom_apply {Γ Γ' δ δ' : Type} [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
    (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ) (g : Γ × Γ') :
    kronHom W₁ W₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2) := rfl

end ArtinAllFieldsLemmas.OccurrenceLemmas
