import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.IwasawaExponents
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerGauge
open SymplecticTransfer AdelicSymplecticBasics ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem exists_eq_diagonal_of_isDiag {t : GL (Fin N) (LocalCorrespondence.lf w).K} (ht : t.val.IsDiag) :
    ∃ d : Fin N → ((LocalCorrespondence.lf w).K)ˣ, t = dg d := by
  have h0 : ∀ i, t.val i i ≠ 0 := by
    intro i hi
    have hd := t.det_ne_zero
    rw [← ht.diagonal_diag, det_diagonal] at hd
    exact hd (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨fun i => Units.mk0 _ (h0 i), Units.ext ?_⟩
  rw [diagonalGL_val]
  exact ht.diagonal_diag.symm

theorem blockTriangular_and_diag_eq_one_of_unitriangular {u : GL (Fin N) (LocalCorrespondence.lf w).K} (hu : UniT u) :
    u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  refine ⟨fun i j hij => ?_, fun i => by simpa using hu i i le_rfl⟩
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  simpa [one_apply, hne] using hu i j hij.le

theorem mem_KO_of_mem_integralGL {h : (LocalCorrespondence.lf w).G N} (hh : h ∈ IntegralGLSubgroup w (Fin N)) : h ∈ RamanujanSelberg.KO w N := by
  show h ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w).v N
  rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]; exact hh

theorem diagonalGL_conj_diagonalGL (d c : Fin N → ((LocalCorrespondence.lf w).K)ˣ) : dg d * dg c * (dg d)⁻¹ = dg c := by
  rw [← diagonalGL_mul₂, mul_comm d c, diagonalGL_mul₂]; group

theorem red (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {ψ : AddChar (LocalCorrespondence.lf w).K Circle} {d : Fin N → ((LocalCorrespondence.lf w).K)ˣ}
    {e : Fin N → ℂ} {W : (LocalCorrespondence.lf w).G N → ℂ} (hS : IsTranslatedSphericalWhittaker w ψ (dg d) e W) (g : (LocalCorrespondence.lf w).G N) :
    ∃ (u : (LocalCorrespondence.lf w).G N) (b : Fin N → ℤ) (c : Fin N → ((LocalCorrespondence.lf w).K)ˣ), ∃ k' ∈ IntegralGLSubgroup w (Fin N),
      UniT u ∧ (∀ i, ‖(c i).val‖ = 1) ∧ g = u * tμ N w b * dg c * (dg d * k' * (dg d)⁻¹) ∧
      ‖W g‖ = ‖W (cocharacterDiagonal D b)‖ := by
  obtain ⟨u, b, c, k', hk', hu, hc, eg⟩ := iwasawa_decomposition_conj g d
  refine ⟨u, b, c, k', hk', hu, hc, eg, ?_⟩
  have inv : ∀ (y : (LocalCorrespondence.lf w).G N) (c' : Fin N → ((LocalCorrespondence.lf w).K)ˣ), (∀ i, ‖(c' i).val‖ = 1) →
      W (y * dg c') = W y := fun y c' hc' => by
    have := hS.2.1 y (dg c') (mem_KO_of_mem_integralGL (diagonal_mem_integralGL_iff.2 hc'))
    rwa [diagonalGL_conj_diagonalGL] at this
  have e2 : W (tμ N w b) = W (cocharacterDiagonal D b) := by
    obtain ⟨u0, hu0, e0⟩ := LocalCorrespondence.LocalFunctionalEquation.exists_unit_diagonal_uniformizer_pow D b
    have : cocharacterDiagonal D b = tμ N w b * dg u0 := Units.ext e0
    rw [this, inv _ _ hu0]
  rw [eg, hS.2.1 _ _ (mem_KO_of_mem_integralGL hk'), inv _ _ hc, hS.1 u _ (blockTriangular_and_diag_eq_one_of_unitriangular hu).1 (blockTriangular_and_diag_eq_one_of_unitriangular hu).2, norm_mul,
    Circle.norm_coe, one_mul, e2]

end ArtinGaloisProofs.UnramifiedWhittakerGauge
