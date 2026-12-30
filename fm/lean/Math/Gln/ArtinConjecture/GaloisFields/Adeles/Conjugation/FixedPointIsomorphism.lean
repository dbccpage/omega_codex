import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.AdeleClosedEmbedding
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.FixedPointsIso
open ArtinGaloisProofs.HeckeCharacterRestriction DworkFamily.St ArtinGalois.SliceCentralCharacter

theorem fixIso (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) :
    ∃ ι : RamanujanSelberg.G (maximalRealSubfield k) N →* RamanujanSelberg.G k N, Topology.IsClosedEmbedding ι ∧
      (∀ x, g.bar x = x ↔ x ∈ ι.range) ∧
      (∀ γ : GL (Fin N) (maximalRealSubfield k), ι (Matrix.GeneralLinearGroup.map (algebraMap _ _) γ) =
        Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (Matrix.GeneralLinearGroup.map (algebraMap _ k) γ)) ∧
      ∃ j : RamanujanSelberg.Ad (maximalRealSubfield k) →+* RamanujanSelberg.Ad k, Continuous j ∧
        ∀ x, ι x = Matrix.GeneralLinearGroup.map j x := by
  have : T2Space (RamanujanSelberg.Ad (maximalRealSubfield k)) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing (maximalRealSubfield k) ×
      FiniteAdeleRing (𝓞 (maximalRealSubfield k)) (maximalRealSubfield k)))
  let f : RamanujanSelberg.Ad (maximalRealSubfield k) →+* RamanujanSelberg.Ad k := adMap
  have inj : Function.Injective (f.mapMatrix : Matrix (Fin N) (Fin N) _ →+* Matrix (Fin N) (Fin N) _) :=
    fun M M' h => Matrix.ext fun i j => adMap_closedEmb.injective (congrFun (congrFun h i) j)
  refine ⟨Matrix.GeneralLinearGroup.map f, gl_closedEmb _ _ adMap_closedEmb, ?_, ?_, f, adMap_cont,
    fun _ => rfl⟩
  · intro x
    rw [MonoidHom.mem_range]
    constructor
    · intro hx
      have hval : ∀ i j, g.c (x.val i j) = x.val i j := fun i j =>
        congrArg (fun y : RamanujanSelberg.G k N => y.val i j) hx
      have h2 : g.bar x⁻¹ = x⁻¹ := by
        show Matrix.GeneralLinearGroup.map g.c.toRingHom x⁻¹ = x⁻¹
        rw [map_inv]
        exact congrArg _ hx
      have hinv : ∀ i j, g.c ((x⁻¹ : RamanujanSelberg.G k N).val i j) = (x⁻¹ : RamanujanSelberg.G k N).val i j := fun i j =>
        congrArg (fun y : RamanujanSelberg.G k N => y.val i j) h2
      choose a ha using fun i j => fixed_mem g.c g.hc _ (hval i j)
      choose b hb using fun i j => fixed_mem g.c g.hc _ (hinv i j)
      have hA : f.mapMatrix (Matrix.of a) = x.val := Matrix.ext fun i j => ha i j
      have hB : f.mapMatrix (Matrix.of b) = (x⁻¹ : RamanujanSelberg.G k N).val := Matrix.ext fun i j => hb i j
      refine ⟨⟨Matrix.of a, Matrix.of b, inj ?_, inj ?_⟩, Units.ext hA⟩
      · rw [map_mul, hA, hB, map_one]; exact Units.mul_inv x
      · rw [map_mul, hA, hB, map_one]; exact Units.inv_mul x
    · rintro ⟨u, rfl⟩
      exact Units.ext (Matrix.ext fun i j => c_adMap g.c g.hc _)
  · intro γ
    exact Units.ext (Matrix.ext fun i j => adMap_alg _)

end ArtinGaloisProofs.FixedPointsIso

theorem ArtinGalois.AutomorphicHeckeAnalysis.Wl.xFix_holds : ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixedGroupIsoOfStandardConjugation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixedGroupIsoOfStandardConjugation ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso
  intro _ k _ _ g N
  exact ArtinGaloisProofs.FixedPointsIso.fixIso k g N
