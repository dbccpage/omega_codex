import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.DoubleCosetProducts
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.Admissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeLocalProducts
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem cG_surj {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : Function.Surjective (cG h R) := by
  subst h
  intro g
  exact ⟨g, ArtinGaloisProofs.FlathFixedSpaces.cG_rfl R g⟩

theorem KO_map_cG {N n : ℕ} (h : N = n + 1) {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) :
    (RamanujanSelberg.KO w N).map (cG h (w.adicCompletion F)) = RamanujanSelberg.KO w (n + 1) := by
  subst h
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [ArtinGaloisProofs.FlathFixedSpaces.cG_rfl]
  · intro hx
    exact ⟨x, hx, ArtinGaloisProofs.FlathFixedSpaces.cG_rfl _ x⟩

theorem eventually_cmpGL_mem_KO {F : Type} [Field F] [NumberField F] {N : ℕ} (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∀ᶠ w : RamanujanSelberg.Pl F in cofinite, ArithmeticGroupCohomology.localComponentGL w g ∈ RamanujanSelberg.KO w N := by
  have : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ a b, (g.val a b) v ∈ v.adicCompletionIntegers F ∧
      ((g⁻¹).val a b) v ∈ v.adicCompletionIntegers F :=
    eventually_all.2 fun a => eventually_all.2 fun b => (g.val a b).2.and ((g⁻¹).val a b).2
  filter_upwards [this] with v hv
  refine (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun a b => ⟨(hv a b).1, ?_⟩
  rw [← map_inv]
  exact (hv a b).2

theorem cmp_prod {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (f : ∀ w : AdelicSymplecticBasics.Pl E, GL (Fin N) (AdelicSymplecticBasics.Fv E w))
    (u : AdelicSymplecticBasics.Pl E) : ∀ ws : List (AdelicSymplecticBasics.Pl E), ws.Nodup →
    ArithmeticGroupCohomology.localComponentGL u ((ws.map fun w => ArithmeticGroupCohomology.localToAdelicGL w (f w)).prod) = if u ∈ ws then f u else 1
  | [], _ => by simp
  | w :: ws, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons, map_mul, cmp_prod f u ws hn.2]
    by_cases h : u = w
    · subst h
      rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc, if_neg hn.1, mul_one, if_pos List.mem_cons_self]
    · rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h, one_mul]
      simp [h]

end ArtinGaloisProofs.HeckeLocalProducts
