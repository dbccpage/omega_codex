import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.FrameCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
theorem alt_sum_apply {M N α : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {k : ℕ}
    (s : Finset α) (f : α → M [⋀^Fin k]→ₗ[ℂ] N) (X : Fin k → M) : (∑ P ∈ s, f P) X = ∑ P ∈ s, f P X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

section
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP) (hP : PoincareSymmetricSpaceChartStarShaped)
  (hSm : SmoothP) (hLA : LinAlgP) (hCE : ChevalleyEilenbergMinorFormula) {n : ℕ} (ω : Alt D ℂ (n + 1)) (hω : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1))
  (hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0)

def chosenFramePrimitive (f : FiniteAdelicGL₁₁ D) : LocallySymmetricDeRham.Frm (xPT D j → GL (Fin D.N) ℂ) Unit (xIx D j) :=
  Classical.choose (prim D j hC hP hSm hLA hCE ω hω hcl f)

theorem form_bF (f : FiniteAdelicGL₁₁ D) : LocallySymmetricDeRham.Form (chartSymmetricPair D j) ⊥ (ArithmeticGroupCohomology.Level.triv ℂ ⊤) (chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f) :=
  (Classical.choose_spec (prim D j hC hP hSm hLA hCE ω hω hcl f)).1

theorem dExt_bF_eq_cF (f : FiniteAdelicGL₁₁ D) : LocallySymmetricDeRham.dExt (chartSymmetricPair D j) (chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f) = cF D j hC (n + 1) ω f :=
  (Classical.choose_spec (prim D j hC hP hSm hLA hCE ω hω hcl f)).2

def MinorAlternatingMap₂ (P : {P : Finset (xIx D j) // P.card = n}) : ComplexLieAlgebraCoordinates D [⋀^Fin n]→ₗ[ℂ] ℂ :=
  Classical.choose ((hLA D j n).2.1 P.1 P.2)

theorem Am_apply (P : {P : Finset (xIx D j) // P.card = n}) (X : Fin n → ComplexLieAlgebraCoordinates D) :
    MinorAlternatingMap₂ D j hLA P X = xDet D j P.1 P.2 X :=
  Classical.choose_spec ((hLA D j n).2.1 P.1 P.2) X

def βF : Alt D ℂ n := ∑ P : {P : Finset (xIx D j) // P.card = n},
  (MinorAlternatingMap₂ D j hLA P).smulRight (fun x : RamanujanSelberg.G D.K D.N => chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) (inf D j x, ()) P.1)

theorem βF_apply (X : Fin n → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    βF D j hC hP hSm hLA hCE ω hω hcl X x = ∑ P : {P : Finset (xIx D j) // P.card = n},
      xDet D j P.1 P.2 X * chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) (inf D j x, ()) P.1 := by
  unfold βF
  rw [alt_sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [AlternatingMap.smulRight_apply, Pi.smul_apply, Am_apply, smul_eq_mul]
end
end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
section
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP) (hP : PoincareSymmetricSpaceChartStarShaped)
  (hSm : SmoothP) (hLA : LinAlgP) (hCE : ChevalleyEilenbergMinorFormula) {n : ℕ} (ω : Alt D ℂ (n + 1)) (hω : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1))
  (hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0)

theorem smooth_bF (f : FiniteAdelicGL₁₁ D) (P : Finset (xIx D j)) :
    UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG (fun g => chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f (g, ()) P) :=
  smooth_chartSymmetricPair_apply D j _ ((form_bF D j hC hP hSm hLA hCE ω hω hcl f).2 ()) P

theorem βF_mem : βF D j hC hP hSm hLA hCE ω hω hcl ∈ Om D j (triv D ℂ) ⊥ n := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hκ h hh X x => ?_⟩
  · funext x
    rw [βF_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [(hLA D j n).2.2.1 P.1 P.2 X hX, zero_mul]
  · have hl : ∀ z : ℂ, ℓ z = ℓ 1 * z := fun z => by
      rw [mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    have e : (fun Y : RealLieAlgebraCoordinates D j => ℓ (βF D j hC hP hSm hLA hCE ω hω hcl X (x * ex D j Y))) = fun Y => ℓ 1 *
        ∑ P : {P : Finset (xIx D j) // P.card = n}, xDet D j P.1 P.2 X *
          chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) (inf D j x * xExp D j Y, ()) P.1 := by
      funext Y; rw [hl, βF_apply, map_mul, map_mul, ex_fin D j hC, inf_ex D j hC, mul_one]
    rw [e]
    exact contDiff_const.mul (ContDiff.sum fun P _ => contDiff_const.mul
      (((hSm D j _).1.1 (smooth_bF D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) P.1)) (inf D j x)))
  · rw [Subgroup.mem_bot] at hu
    subst hu
    have h1 : h = 1 := by
      apply Units.ext; ext a b
      refine Prod.ext ?_ ?_
      · rw [(hh a b).1]; by_cases hab : a = b <;> simp [hab, Matrix.one_apply] <;> rfl
      · rw [(hh a b).2]; by_cases hab : a = b <;> simp [hab, Matrix.one_apply] <;> rfl
    rw [h1, mul_one]
  · have hk := ((hLA D j n).2.2.2.2.1 κ hκ).1
    have hfin : adelicFinitePart D h = 1 := (finP_eq_one_iff D).2 hh.1
    have hinf : inf D j h = fun a : xPT D j => κ a.e := funext fun a => hh.2 a.e
    rw [triv_apply, βF_apply, βF_apply, map_mul, map_mul, hfin, hinf, mul_one]
    have hb := (form_bF D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x)).1
    have e1 : ∀ Q : {Q : Finset (xIx D j) // Q.card = n},
        chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) (inf D j x * (fun a : xPT D j => κ a.e), ()) Q.1 =
        ∑ P : {P : Finset (xIx D j) // P.card = n}, ((UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp fun a => κ a.e) P.1 Q.1 : ℝ) : ℂ) *
          chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D x) (inf D j x, ()) P.1 :=
      fun Q => frm_K D j _ hb hk (inf D j x) Q.1 Q.2
    simp_rw [e1, ((hLA D j n).2.2.2.2.1 κ hκ).2 _ _ X, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    ring
end
end ArtinGaloisProofs.ClosedFormPrimitive₂
