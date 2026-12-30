import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.Defs
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

theorem tr_one {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {d : ℕ} (ρ : Fin d → X.Z) :
    tr X 1 ρ = ρ := by
  funext i
  have hu : ∀ y : Fin N → Fin N → ℝ, un (hm y) = y := by
    intro y; funext a b
    simp only [un, hm, Matrix.of_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  simp only [tr, Setup.vertexAction₂, map_one, one_smul]
  refine Prod.ext ?_ rfl
  funext σ
  show un (((1 : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).map σ.1 * hm ((ρ i).1 σ) *
    (((1 : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ) = (ρ i).1 σ
  simp only [Units.val_one, Matrix.map_one _ (map_zero σ.1) (map_one σ.1), Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, hu]

theorem join (hT : TriFine) (hF : FineSmall) : NeighbourhoodTriangulationExists := by
  unfold NeighbourhoodTriangulationExists
  intro hC K _ _ N X o hstd
  obtain ⟨ε, hε, hFS⟩ := hF K N X hstd
  refine ⟨1, one_pos, fun c hc _ => ?_⟩
  obtain ⟨R, ⟨h1, h2, h3, h5, h6, h7⟩, hfine⟩ := hT hC K N X o hstd (c / 2) (by positivity) ε hε
  refine ⟨c / 2, by positivity, by linarith, R, h1, h2, h3, fun ρ hρ => ?_, h5, h6, h7,
    fun σ hσ e k hk => (hFS c hc σ (hfine σ hσ)).2 e k hk⟩
  have hm : ρ ∈ orb X R := ⟨1, ρ, hρ, (tr_one X ρ).symm⟩
  exact (hFS c hc ρ (hfine ρ hm)).1

end ArtinGaloisProofs.FineTriangulationFan
