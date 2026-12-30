import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralHeckeAction.Annulus
set_option autoImplicit false
open NumberField MeasureTheory Filter ComplexConjugate
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx

theorem eq_zero_of_orth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set H} {x : H}
    (hx : x ∈ (Submodule.span ℂ S).topologicalClosure) (h : ∀ z ∈ S, inner ℂ z x = 0) : x = 0 := by
  have hsub : (Submodule.span ℂ S).topologicalClosure ≤ (Submodule.span ℂ {x})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    intro z hz
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_eq_zero_symm.1 (h z hz)
  have := hsub hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact inner_self_eq_zero.1 this

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem mem_W {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) :
    hu.2.2.2.toLp u ∈ SphericalClosedSpan Z Sg :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)

theorem inner_toLp {Z : Fix k r} {u u' : RamanujanSelberg.G k r → ℂ} (hu : MemLp u 2 (Z.μ.restrict Z.D))
    (hu' : MemLp u' 2 (Z.μ.restrict Z.D)) :
    inner ℂ (hu'.toLp u') (hu.toLp u) = ∫ g in Z.D, u g * star (u' g) ∂Z.μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hu'.coeFn_toLp] with g h1 h2
  rw [h1, h2, RCLike.inner_apply]; rfl

variable [IsCMField k]

theorem hecke_functionalCalculus (hSp2 : BilinearSpectralMeasure) (hU : Unimod) (Z : Fix k r) (hr : 0 < r) {Sg : Finset (RamanujanSelberg.Pl k)}
    {Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} {Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} (hC : IsCalc Z Sg Φ Rop)
    (hW : ∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (y : GL (Fin r) (v.adicCompletion k)) {R : ℝ} (hR : RamanujanSelberg.q v ^ (r : ℝ) ≤ R) {u : RamanujanSelberg.G k r → ℂ}
    (hu : Z.L2 Sg u) :
    haveI := (hU k r Z).1
    Φ (TruncatedHeckeEigenvalue v y R) (hu.2.2.2.toLp u) = (sphericalL2_hecke Z hv y hu).2.2.2.toLp (RamanujanSelberg.hecke v y u) := by
  haveI := (hU k r Z).1
  have hR0 : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _) hR
  have hG := boundedMeasurable_truncatedHeckeEigenvalue v y hR0
  have hh := sphericalL2_hecke Z hv y hu
  rw [← sub_eq_zero]
  refine eq_zero_of_orth (Submodule.sub_mem _ (hW _ hG _ (mem_W hu)) (mem_W hh)) ?_
  rintro _ ⟨u', hu', rfl⟩
  rw [inner_sub_right, sub_eq_zero]
  obtain ⟨⟨ν, d, hsp, -⟩, -⟩ := hSp2 k r Z hr Sg u u' hu hu'
  rw [← hC.2.2.2.2 u u' ν d _ hu hu' hsp hG, inner_toLp hh.2.2.2 hu'.2.2.2]
  have hm := hsp.2.2.2.2 [⟨v, y⟩] [] (by simpa using hv)
  simp only [hkW, List.foldr_cons, List.foldr_nil] at hm
  rw [← hm]
  refine integral_congr_ae ?_
  filter_upwards [hsp.2.2.2.1] with x hx
  obtain ⟨t, ht, e⟩ := hx.2 v hv
  rw [truncatedHeckeEigenvalue_of_mem y (mem_annulusData_of_norm_bounds hR ht e)]
  simp [evW]

end ArtinGaloisProofs.FamilyHeckeAction
