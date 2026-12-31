import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.LocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Is
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem val_unit_of_isUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h : IsUnit M) : (GlobalChoices.un M).val = M := by
  unfold GlobalChoices.un; rw [dif_pos h]; rfl

theorem isUnit_blk {N r : ℕ} (hr : r ≤ N) (a : RamanujanSelberg.G k r) : IsUnit (blk N r a.val) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blk hr]
  exact (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit

theorem isUnit_unitri {N : ℕ} (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h1 : ∀ i, U i i = 1) (h0 : ∀ i j, j < i → U i j = 0) :
    IsUnit U := by
  rw [Matrix.isUnit_iff_isUnit_det, det_unitri h1 h0]; exact isUnit_one

theorem H_eq_of {N r : ℕ} (hr : r ≤ N) {Φ Φ' : RamanujanSelberg.G k N → ℂ} (a : RamanujanSelberg.G k r)
    (h : ∀ U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k), (∀ i, U i i = 1) → (∀ i j, j < i → U i j = 0) →
      Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) (GlobalChoices.un (blk N r a.val) * GlobalChoices.un U)) =
      Φ' (g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) (GlobalChoices.un (blk N r a.val) * GlobalChoices.un U)))
    (ab : RamanujanSelberg.G k r → ℝ) : g.H N r Φ ab a = g.H N r Φ' ab a := by
  unfold GlobalChoices.H
  congr 1
  congr 1
  funext b
  dsimp only
  congr 1
  refine h _ (fun i => by simp) (fun i j hij => ?_)
  simp only [Matrix.of_apply]
  rw [if_neg (by intro e; subst e; exact lt_irrefl _ hij), dif_neg (by intro h'; exact absurd h'.1 (not_lt.2 hij.le))]

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem exceptionalSet_admissible (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) := by
  obtain ⟨-, E, hE⟩ := hX
  have hx : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S x := ⟨E, hE⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S = hx.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.E0; rw [dif_pos hx]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S = hx.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.T0; rw [dif_pos hx]
  rw [h1, h2]; exact hx.choose_spec

theorem dsW_std (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) := by
  have hex : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D :=
    (exceptionalSet_admissible g S hX).2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hex]
  exact hex.choose_spec

theorem slice_eq2 (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i i' : ArtinGalois.PW.Fam Tw)
    (μ μ' : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ) (hμ' : IsSupportedOffS T Tw n gc μ') (P : Finset (places k).V)
    (hE : ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S ⊆ P) (hsμ : ∀ p ∈ μ.support, pl p ∈ P) (hsμ' : ∀ p ∈ μ'.support, pl p ∈ P)
    (r : ℕ) (hrn : r ≤ n) (M : ℝ) (t : ValuationSlice k) (ht : ∀ v ∈ t.support, v ∈ P) :
    slice g _ r (S.Φa * (FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ) M t =
      slice g _ r (S.Φa * (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ').Φ) M t := by
  have hEO := exceptionalSet_admissible g S hX
  have hN : 2 * r < 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  funext a
  unfold slice
  split_ifs with hcond
  · congr 1
    rw [H_eq_of g hrN a (fun U h1 h0 => ?_)]
    set X := GlobalChoices.un (blk (2 * n + 1) r a.val) * GlobalChoices.un U with hXd
    have hXv : X.val = blk (2 * n + 1) r a.val * U := by
      rw [hXd, Units.val_mul, val_unit_of_isUnit _ (isUnit_blk hrN a), val_unit_of_isUnit _ (isUnit_unitri U h1 h0)]
    set s := g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X with hsd
    have hs : g.InAdelicSymmetricSpace s := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC (ArtinGaloisProofs.a12_l7n_exp7.basePoint_mem_symmetricSpace g _ r (by omega)) X
    simp only [Pi.mul_apply]
    congr 1
    apply mix_Φ_eq
    intro v hv
    have hvE : v ∉ ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S := fun h => hv (hE h)
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hEO.1 v h)
    have hT := hEO.2.2.2.2.1 v (Or.inl hvE)
    have hav : avF a v = 1 := by
      have := hcond v
      have h0 : t v = 0 := by
        by_contra hne; exact hv (ht v (Finsupp.mem_support_iff.2 hne))
      rw [this, h0]; simp
    exact fac_eq g hC S _ _ hEO.2.1 v hT.1 hT.2 i i' μ μ' _ _ (dsW_std g S hX i μ hμ) (dsW_std g S hX i' μ' hμ')
      hvS hvE (fun p hp e => hv (e ▸ hsμ p hp)) (fun p hp e => hv (e ▸ hsμ' p hp)) s hs
      (fun z hz k1 k2 => mem_KO_of_scalar_mul_mem_KO g hC hN a U h1 h0 X hXv v hav z hz k1 k2)
  · rfl
end Is
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
