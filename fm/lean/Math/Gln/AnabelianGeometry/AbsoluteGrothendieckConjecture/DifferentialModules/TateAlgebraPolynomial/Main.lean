import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.ProjectorMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.IdempotentImageBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.IntegralBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PrincipalIdealDomain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

theorem edgePolynomialExists_of_polynomialExistsUnique (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hGr : GradedOrGrowthStatement CC μ0 r) (hLink : LinkStatement CC μ0 r)
    (hDec : WeightZeroOneDecomposition CC μ0 r) (hCP : PolynomialExistsApproxUnique CC μ0 r) : EdgePolynomialExists CC μ0 r := by
  intro y E Γ x l lam hlam hμ hl hsep hx hact
  obtain ⟨B, hB⟩ := E.gauge
  obtain ⟨M, hM1, hMG, hMi, hMc⟩ := idempotent_matrices_commute_modelRingConnection hDec y E B hB Γ lam hlam hμ hsep hact
  obtain ⟨hdom, hpid⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraOneVarPrincipalIdealDomain_thm E.K
  obtain ⟨m, n, L, hc⟩ := exists_crd_of_idempotent (R := T1 E.K) (M x) (hMi x hx)
  have hl0 : l ≠ 0 := norm_pos_iff.1 (hlam.trans hl)
  have hsp : ∀ (y' : Point CC μ0 r) (φ : T1 E.K →+* y'.Ψ) (B' : Matrix (Fin r) (Fin r) y'.Ψ),
      (∀ f, ‖φ f‖ ≤ ‖E.ι f‖) → (∀ c, φ (E.al c) = algebraMap CC y'.Ψ c) →
      (∀ f, φ (E.D f) = y'.D (φ f)) → y'.Gauge B' (E.A.map φ) →
      ∀ (n' : Fin m → Fin r → T1 E.K) (L' : Matrix (Fin m) (Fin r) (T1 E.K)), isImageBasisWithCoordinates (M x) n' L' →
      (Submodule.span y'.Ψ (Set.range (fun j => B' *ᵥ vectorMapRingHom φ (n' j))) : Set (Fin r → y'.Ψ)) =
        y'.GrowthSpace₂ x lam := fun y' φ B' h1 h2 h3 h4 n' L' h5 =>
    span_mulVec_vm_growth_space hGr hLink hDec y y' E.ι φ E.al E.D E.A B B' h1 E.embeddingAlgebraMap h2 E.ι_D h3 hB h4 Γ x lam hlam hμ
      hsep hx hact M hM1 hMG n' h5.1 (mulVec_mem_span_of_crd _ _ _ h5)
  obtain ⟨⟨P0, m0, b, U0, hbli, hbsp, hbU, hU0, -⟩, hCP2, -⟩ := hCP y x l lam hμ hl
  have hvv : Submodule.span y.Ψ (Set.range (fun j => B *ᵥ vectorMapRingHom E.ι (n j))) =
      Submodule.span y.Ψ (Set.range b) :=
    SetLike.coe_injective ((hsp y E.ι B (fun _ => le_rfl) E.embeddingAlgebraMap E.ι_D hB n L hc).trans hbsp.symm)
  obtain rfl : m0 = m := card_eq_of_span_range_eq _ b (linearIndependent_mulVec_vm_of_left_inverse E.ι n L hc.2.1 B hB.1) hbli hvv
  obtain ⟨g, hg, hbg⟩ := exists_det_ne_zero_of_span_range_eq _ b hbli hvv
  obtain ⟨e, he, hPn, hPd⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.Lat.tateLatticeLemma_thm E.K y.Ψ E.ι E.ι_norm E.dense m0 g hg
  have hc' := crd_change_basis (M x) n L hc e he
  generalize hn' : (fun j => ∑ k, e k j • n k) = n' at hc'
  generalize e⁻¹ * L = L' at hc'
  obtain ⟨U, hU⟩ := exists_matrix_modelRingConnection_sub_smul E.al E.D E.A (M x) n' L' hc' (hMc x hx) x l hl0
  have hgP : g * (g⁻¹ * e.map E.ι) = e.map E.ι := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), Matrix.one_mul]
  have hv : ∀ j, B *ᵥ vectorMapRingHom E.ι (n' j) = ∑ i, (g⁻¹ * e.map E.ι) i j • b i := by
    intro j
    simp_rw [hbg]
    rw [sum_smul_sum_smul_eq (fun i => (g⁻¹ * e.map E.ι) i j) g, ← hn']
    show B *ᵥ vectorMapRingHom E.ι (∑ k, e k j • n k) = _
    rw [mulVec_vm_sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_apply, hgP, Matrix.map_apply]
  have hUn : ∀ i j, ‖E.ι (U i j)‖ ≤ 1 :=
    norm_le_one_of_integral_change_basis y x l (hGr y).1 (hμ.trans_lt hl) b U0 (g⁻¹ * e.map E.ι) (U.map E.ι) hbU hU0 hPn hPd
      (fun j => B *ᵥ vectorMapRingHom E.ι (n' j)) hv (linearIndependent_mulVec_vm_of_left_inverse E.ι n' L' hc'.2.1 B hB.1)
      (sh_mulVec_vm_of_relation y E.ι E.al E.D E.A B E.embeddingAlgebraMap E.ι_D hB x l n' U hU)
  have hall : ∀ (y' : Point CC μ0 r) (φ : T1 E.K →+* y'.Ψ) (B' : Matrix (Fin r) (Fin r) y'.Ψ),
      (∀ f, ‖φ f‖ ≤ ‖E.ι f‖) → (∀ c, φ (E.al c) = algebraMap CC y'.Ψ c) →
      (∀ f, φ (E.D f) = y'.D (φ f)) → y'.Gauge B' (E.A.map φ) →
      y'.IsGrowthSpaceCharPoly x lam l (U.charpoly.map φ) := fun y' φ B' h1 h2 h3 h4 =>
    CP_charpoly_map_of_relation y' φ E.al E.D E.A B' h2 h3 h4 x l lam n' U hU (linearIndependent_mulVec_vm_of_left_inverse φ n' L' hc'.2.1 B' h4.1)
      (hsp y' φ B' h1 h2 h3 h4 n' L' hc') (fun i j => (h1 _).trans (hUn i j))
  have hy := hall y E.ι B (fun _ => le_rfl) E.embeddingAlgebraMap E.ι_D hB
  refine ⟨U.charpoly, U.charpoly_monic, fun k => ?_, hy, fun y' t => ?_⟩
  · rw [← Polynomial.coeff_map]
    exact (hCP2 _ hy).2.2.1 k
  · obtain ⟨B', hB'⟩ := t.gauge
    exact hall y' t.φ B' t.φ_le t.phi_algebraMap₂ t.φ_D hB'

end
end AbsoluteGrothendieck.DifferentialModuleFamily
