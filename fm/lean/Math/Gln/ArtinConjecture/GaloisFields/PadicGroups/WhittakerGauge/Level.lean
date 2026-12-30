import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_wg1
open LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer AdelicSymplecticBasics

theorem level {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (a : σ.V) :
    ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ h : x.G n, h.val ∈ V → σ.π h a = a := by
  obtain ⟨O, hO, he⟩ := Units.isInducing_embedProduct.isOpen_iff.1 (σ.smooth a)
  have h1 : Units.embedProduct (Matrix (Fin n) (Fin n) x.K) (1 : x.G n) ∈ O := by
    show (1 : x.G n) ∈ Units.embedProduct _ ⁻¹' O
    rw [he]; simp
  have hc : ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => (M, MulOpposite.op M⁻¹)) 1 := by
    refine continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp ?_)
    refine continuousAt_matrix_inv _ ?_
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  refine ⟨_, hc (hO.mem_nhds (by simpa using h1)), fun h hh => ?_⟩
  have : h ∈ Units.embedProduct _ ⁻¹' O := by
    show ((h.val, MulOpposite.op (h⁻¹).val) : Matrix (Fin n) (Fin n) x.K × _) ∈ O
    rw [Matrix.coe_units_inv]
    exact hh
  rw [he] at this
  exact this

theorem gauge {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (hc : Continuous ψ)
    (h1 : ψ ≠ 1) {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : ArtinGalois.EllipticWhittakerLocal.GaugeW D (fun _ : Unit => W) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  obtain ⟨c, hψ⟩ := exists_conductor ψ hc h1
  have g := GenericIrreducibleCharacters.good σ
  have ha : Admis σ.rp.π := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.rp.π g.1 g.2
  obtain ⟨c', C, A, hA, h⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.gauge (π := σ.rp.π) (Λ := Λ) hψ ha (fun u hu y => by
      rw [GenericIrreducibleCharacters.superdiagonalSum_eq_sum_ite]
      exact hΛ u ((GenericIrreducibleCharacters.isUnitriangular_iff_blockTriangular u).1 hu).1 ((GenericIrreducibleCharacters.isUnitriangular_iff_blockTriangular u).1 hu).2 y) a
  refine ⟨c', C, A, hA, fun _ μ k => ?_⟩
  obtain ⟨u, hu, e⟩ := LocalFunctionalEquation.exists_unit_diagonal_uniformizer_pow D μ
  have hk : k.1 ∈ IntegralGLSubgroup x.v (Fin n) := (LocalFunctionalEquation.KO_eq_integralGL x n) ▸ k.2
  have := h μ (dg u * k.1) (mul_mem (diagonal_mem_integralGL_iff.2 hu) hk)
  rw [e, ← Units.val_mul, LocalFunctionalEquation.ev_val, mul_assoc]
  exact this

end ArtinGaloisProofs.a5x_wg1

theorem ArtinGalois.EllipticWhittakerLocal.whittakerGaugeClaim_holds : ArtinGalois.EllipticWhittakerLocal.WhittakerGaugeClaim := by
  intro x D n σ ψ hc h1 W hW
  refine ⟨ArtinGaloisProofs.a5x_wg1.gauge D σ ψ hc h1 hW, ?_⟩
  obtain ⟨Λ, a, _, rfl⟩ := hW
  obtain ⟨V, hV, h⟩ := ArtinGaloisProofs.a5x_wg1.level σ a
  refine ⟨V, hV, fun _ g k hk => ?_⟩
  show Λ (σ.π (g * k) a) = Λ (σ.π g a)
  rw [map_mul, Module.End.mul_apply, h k hk]
