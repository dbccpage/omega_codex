import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.SuperdiagonalCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
section G
variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ}

def fac (D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n) (u : (places k).V) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split u then D.Φs u h (cpt (g.Qs u h).w s).val else D.Φi u h (cpt (g.Qi u h).w s).val

theorem fac_congr (D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n) (u : (places k).V) {s s' : RamanujanSelberg.G k (2 * n + 1)}
    (hs : cpt u.1 s = cpt u.1 s') : fac D u s = fac D u s' := by
  unfold fac
  split_ifs with hu
  · have e : cpt (g.Qs u hu).w s = cpt (g.Qs u hu).w s' := by rw [(g.hs u hu).1]; exact hs
    rw [e]
  · have e : cpt (g.Qi u hu).w s = cpt (g.Qi u hu).w s' := by rw [(g.hi u hu).1]; exact hs
    rw [e]

theorem fac_At {D D' : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n} {u : (places k).V} (hD : D.AgreeAtPlace₂ D' u) (s : RamanujanSelberg.G k (2 * n + 1)) :
    fac D u s = fac D' u s := by
  unfold fac
  split_ifs with hu
  · rw [hD.1 hu]
  · rw [hD.2 hu]

theorem fac_fin (D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n) (hD : D.IsAdmissibleLocalData₂) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    (Function.mulSupport fun u => fac D u s).Finite := by
  have h1 : ∀ᶠ u : (places k).V in Filter.cofinite, cpt u.1 s ∈ RamanujanSelberg.KO u.1 _ :=
    Subtype.val_injective.tendsto_cofinite.eventually (ev_int s)
  have h2 := hD.1.and h1
  refine (Filter.eventually_cofinite.1 h2).subset fun u hu hc => ?_
  exact hu (hc.1 s hs hc.2)

theorem basePoint_mem_symmetricSpace₂ (g : GlobalChoices k) {N r : ℕ} (hr : 2 * r ≤ N) : g.InAdelicSymmetricSpace (S0 (k := k) N r) := by
  have hM := isUnit_map_blockSwapMatrix (k := k) hr
  have e : (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) * (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
    rw [← Matrix.map_mul, ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_mul_self hr, Matrix.map_one _ (map_zero _) (map_one _)]
  have hb : g.bar (S0 (k := k) N r) = S0 N r := by
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    unfold S0 GlobalChoices.un GlobalChoices.bar
    rw [dif_pos hM]
    show g.c (algebraMap k (RamanujanSelberg.Ad k) (blockSwapMatrix N r i j)) = algebraMap k (RamanujanSelberg.Ad k) (blockSwapMatrix N r i j)
    rw [g.hc.2]
    congr 1
    simp only [blockSwapMatrix, Matrix.of_apply]
    split_ifs <;> simp
  unfold GlobalChoices.InAdelicSymmetricSpace
  rw [hb]
  refine Units.ext ?_
  unfold S0 GlobalChoices.un
  rw [dif_pos hM]
  exact e

end G
end ArtinGaloisProofs.InertIntegrandFactorisation
