import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.ArchimedeanFiniteness
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AsaiFamilyMasses ArtinGalois.AdelicMeasuresSpectralDensities

theorem theta_kFinite (hC : ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC) : ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i,
      ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.IsArchimedeanKFinite (g.θ (S.Φ i 0)) := by
  intro hH
  obtain ⟨-, -, -, hCS, -, -, -, -, -, -, -, hIn, hSubgroupTreeOfCharts, hSat, -, -, -, hFC, -⟩ := hH
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h0⟩ := hC hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S i w => ?_⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := S.hk
  have hsumm := (h0 κ hκ Tw hN S t ⟨ht1, ht2, fun i => (ht3 i).1⟩ i).1
  obtain ⟨ι, _, kk, hlin⟩ := translationBySection_lin hCS g S.arch w
  obtain ⟨f, -, -, hP⟩ := S.pure i 0 (fun p hp => by simp at hp)
  obtain ⟨Φs, Φi, hprod, -⟩ := hP
  have hf : ∀ s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s' → ∀ u : GL (Fin (2 * n + 1)) ℂ,
      S.Φf i 0 (g.act s' (complexPlaceInclusion₂ w u)) = S.Φf i 0 s' := by
    intro s' hs' u
    have hs2 : g.InAdelicSymmetricSpace (g.act s' (complexPlaceInclusion₂ w u)) := ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ ArtinGaloisProofs.ThetaSpectralExpansion.inv g s' _ hs'
    refine (hprod _ hs2).trans (Eq.trans ?_ (hprod _ hs').symm)
    simp only [localComponent_act_archimedeanEmbedding hCS g w u s']
  have hθ : ∀ u : GL (Fin (2 * n + 1)) ℂ, (u : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ∈
      Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ → ∃ c : ι → ℂ,
      (fun x => g.θ (S.Φ i 0) (x * complexPlaceInclusion₂ w u)) = ∑ j, c j • fun x => g.θ (S.Φ i 0) (x * complexPlaceInclusion₂ w (kk j)) := by
    intro u hu
    obtain ⟨c, hc⟩ := hlin u hu
    refine ⟨c, funext fun x => ?_⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hF : ∀ j, Summable fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 (x * complexPlaceInclusion₂ w (kk j))) :=
      fun j => hsumm _
    unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.θ
    rw [Finset.sum_congr rfl fun j _ => ((hF j).tsum_mul_left (c j)).symm]
    rw [← Summable.tsum_finsetSum (fun j _ => (hF j).mul_left (c j))]
    refine tsum_congr fun s => ?_
    have hs' : g.InAdelicSymmetricSpace (g.act s.out.1.1 x) := ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ ArtinGaloisProofs.ThetaSpectralExpansion.inv g _ x s.out.2
    show S.Φa (g.act s.out.1.1 (x * complexPlaceInclusion₂ w u)) * S.Φf i 0 (g.act s.out.1.1 (x * complexPlaceInclusion₂ w u)) =
      ∑ j, c j * (S.Φa (g.act s.out.1.1 (x * complexPlaceInclusion₂ w (kk j))) * S.Φf i 0 (g.act s.out.1.1 (x * complexPlaceInclusion₂ w (kk j))))
    rw [← ArtinGaloisProofs.ThetaSpectralExpansion.act_act, hc _ hs', hf _ hs' u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ArtinGaloisProofs.ThetaSpectralExpansion.act_act, hf _ hs' (kk j)]
    ring
  have hle : Submodule.span ℂ {f' : RamanujanSelberg.G k (2 * n + 1) → ℂ | ∃ u : GL (Fin (2 * n + 1)) ℂ,
      (u : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ ∧
        f' = fun x => g.θ (S.Φ i 0) (x * complexPlaceInclusion₂ w u)} ≤
      Submodule.span ℂ (Set.range fun j => fun x => g.θ (S.Φ i 0) (x * complexPlaceInclusion₂ w (kk j))) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, hc⟩ := hθ u hu
    rw [hc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => fun x => g.θ (S.Φ i 0) (x * complexPlaceInclusion₂ w (kk j)))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le hle

end ArtinGaloisProofs.HeckeSpectralProjection
