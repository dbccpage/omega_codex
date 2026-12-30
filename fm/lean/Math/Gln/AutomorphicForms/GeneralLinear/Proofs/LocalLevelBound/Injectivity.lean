import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.IntegralFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Twists.CentralIdele

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelInjectivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cen [AdeleTopologyProperties k] (c : k) (F : G k n → ℂ) (t : G k n) (w : ℂ) (ht : ∀ x, t * x = x * t) (h : ∀ g, F (t * g) = w * F g) :
    ∀ j g, coF c F j (t * g) = w * coF c F j g := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g
    show avg _ = w * avg _
    unfold avg
    rw [← integral_const_mul]
    congr 1
    funext x
    show coF c F j (RankinSelbergDefinitions.col _ x * (t * g)) * _ = w * (coF c F j (RankinSelbergDefinitions.col _ x * g) * _)
    rw [← mul_assoc (RankinSelbergDefinitions.col _ x), ← ht, mul_assoc t, ih, mul_assoc]

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_mod → EisensteinSums.MirabolicCoefficientProperties → MirabolicExpansion.CoefficientColumnMeanZero → EigenvectorFromZeros.St_uniq → EigenvectorFromZeros.LocalIwasawaMirabolicDecomposition → St_inj := by
  intro B _ hcl hcau hmod hC h3 huq hwd k _ _ _ _ v m c h φ₀ h₀ φ hc hφ Θ hΘ h0
  by_contra hne
  have hclΘ := hcl k _ φ Θ {v} hφ hΘ hne
  obtain ⟨ω, -, hω⟩ := hcau k _ φ {v} hφ
  obtain ⟨⟨hcont, C, hbd⟩, hI, hz⟩ := hω Θ hΘ
  obtain ⟨hcf, -, M, -, hL⟩ := hclΘ
  obtain ⟨S, M', hS, hMd, hle, -⟩ := hmod k {v} M M
  have hv : v ∈ S := hS (Finset.mem_singleton_self v)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy.unif_ex v
  have hL' : Lev Set.univ M' Θ := fun y g hy =>
    hL y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hle u).1⟩⟩
  have hCu : IsCuspidalFunction₂ Θ := ((B.cusp k (m + 1) Θ).1 hcf)
  refine hne (huq k m S M' c Θ hc hMd hcont hI hL' ?_ ?_)
  · intro p hp hpm g _
    exact h3 k (m + 1) c (BoundedContinuousFunction.ofNormedAddCommGroup Θ hcont C hbd) hCu p g hp (Nat.lt_succ_of_le hpm)
  · intro g hg
    obtain ⟨y, -, hy1, z, b, n', κ, l, -, -, rfl⟩ := hwd k m S v ϖ hϖ hv g hg
    have e1 : y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n' * dg (fun i => ϖ ^ l i) * κ)) =
        finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z) * (finitePlaceEmbedding v (col m b) * (y * up m.le_succ (finitePlaceEmbedding v (n' * dg (fun i => ϖ ^ l i) * κ)))) := by
      have := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed B.cmp v (n' * dg (fun i => ϖ ^ l i) * κ)
      rw [GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 B.cmp hy1, map_mul, map_mul, mul_assoc, mul_assoc,
        ← GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 B.cmp hy1 (up m.le_succ _)]
      congr 3
      exact this.symm
    rw [e1, GeneralLinearForms.Proofs₂.ScalarLocalEmbedding.localEmbedding_scalar B.cmp]
    have hU : Uni (finitePlaceEmbedding v (col m b) : G k (m + 1)) :=
      GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.uni_jFin B.bas B.cmp v (GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.uni_col B.mat _ _)
    show coF c Θ _ _ = 0
    rw [cen c Θ _ _ (fun x => GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.scalarMatrix_commute_left _ x) (hz _)]
    have := (hC k (m + 1) c Θ (m + 1) hcont hI 0 (Nat.zero_le _)).2.2.1 _
      (y * up m.le_succ (finitePlaceEmbedding v (n' * dg (fun i => ϖ ^ l i) * κ))) ((((B.mat (Ad k) (m + 1)).z0 _).2.2.1).1 hU)
    rw [h0 y _ hy1, mul_zero] at this
    have t2 : coF c Θ (m + 1 - 1 - 0) (finitePlaceEmbedding v (col m b) * (y * up m.le_succ (finitePlaceEmbedding v (n' * dg (fun i => ϖ ^ l i) * κ)))) = 0 := this
    rw [t2, mul_zero]

end GeneralLinearForms.Proofs₂.LocalLevelInjectivity
