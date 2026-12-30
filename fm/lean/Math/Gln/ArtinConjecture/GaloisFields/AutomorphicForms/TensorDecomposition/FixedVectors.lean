import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.FiniteTensorProducts
import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.p2
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem cast_gen {B : Base} (D : Datum B) (P : ∀ m : ℕ, (RamanujanSelberg.G D.K m → ℂ) → Prop) :
    ∀ (m : ℕ) (h : m = D.N) (φ : RamanujanSelberg.G D.K m → ℂ), P m φ → P D.N (h ▸ φ) := by
  intro m h φ hφ
  subst h
  exact hφ

theorem cusp_cast {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) : RamanujanSelberg.IsCuspForm (hn ▸ f.φ) :=
  cast_gen D (fun _ φ => RamanujanSelberg.IsCuspForm φ) f.n hn f.φ f.cusp

theorem sph_cast {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (h : Sph f.φ) : Sph (hn ▸ f.φ) :=
  cast_gen D (fun _ φ => Sph φ) f.n hn f.φ h

theorem loc_emb {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    ∃ t : FiniteAdelicGL₁₁ D, comp D t w = g.val ∧ ∀ w', w' ≠ w → comp D t w' = 1 := by
  refine ⟨ArithmeticGroupCohomology.localToAdelicGL w g, ?_, fun w' h => ?_⟩
  · funext a b
    show (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w g)).val a b = _
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc]
  · funext a b
    show (ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w g)).val a b = _
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h]
    rfl

theorem fix_fd (hIn : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hLev : Lev D U Uw S)
    (hSph : Sph f.φ) (hloc : ∀ w, Loc w (hn ▸ f.φ) (σw w)) (w : RamanujanSelberg.Pl D.K) :
    FiniteDimensional ℂ (Fix (σw w) (Uw w)) :=
  (hIn.2 D.K D.N (hn ▸ f.φ) Uw σw (cusp_cast D f hn) (sph_cast D f hn hSph) hloc
    (fun w => (hLev.2.2.2.1 w).1) hLev.1.2).2 w

end ArtinGaloisProofs.p2
