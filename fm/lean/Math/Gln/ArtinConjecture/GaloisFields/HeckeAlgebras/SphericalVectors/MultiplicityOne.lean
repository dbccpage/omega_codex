import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.DixmierArgument
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalMultiplicityOne₂
open UnitarySimilitudeShimura

theorem orbit_fin' {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K : Subgroup Γ}
    (hc : IsCompact (K : Set Γ)) (ho : IsOpen (K : Set Γ)) (t : Γ) :
    (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have hs : IsOpen ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) := by
    have e : ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) =
        (fun k : K => t⁻¹ * k.1 * t) ⁻¹' (K : Set Γ) := by
      ext k
      show (((k.1 * t : Γ) : Γ ⧸ K) = _) ↔ _
      rw [QuotientGroup.eq]
      simp only [_root_.mul_inv_rev, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
    rw [e]
    exact ho.preimage (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen _ hs
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K ((t : Γ) : Γ ⧸ K)).symm
  exact Set.toFinite _

theorem finite_orbit_integralGL_coset (x : LocalCorrespondence.LF) (n : ℕ) (g : x.G n) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (g : x.G n ⧸ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))).Finite :=
  orbit_fin' SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open g

theorem cnt_gl (x : LocalCorrespondence.LF) (n : ℕ) : Countable (x.G n ⧸ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) := by
  have sub : (Set.univ : Set (x.G n ⧸ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))) ⊆ ⋃ μ : Fin n → ℤ,
      MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) ((SymplecticTransfer.tμ n x.v μ : x.G n) : x.G n ⧸ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) := by
    intro δ _
    obtain ⟨k, hk, μ, k', hk', e⟩ := LocalHarmonicAnalysis.Sph.cartan_dom (F := x.F) (v := x.v) (n := n) δ.out
    refine Set.mem_iUnion.2 ⟨μ, ⟨⟨k, hk⟩, ?_⟩⟩
    rw [← QuotientGroup.out_eq' δ, e]
    show ((k * SymplecticTransfer.tμ n x.v μ : x.G n) : x.G n ⧸ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) = _
    rw [QuotientGroup.mk_mul_of_mem _ hk']
  exact Set.countable_univ_iff.1 ((Set.countable_iUnion fun μ => (finite_orbit_integralGL_coset x n _).countable).mono sub)

theorem comm_gl (x : LocalCorrespondence.LF) (n : ℕ) (φ ψ : x.G n → ℤ) (hφ : HFn (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) φ)
    (hψ : HFn (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) ψ) : conv (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) φ ψ = conv (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) ψ φ := by
  have := UnitarySimilitudeShimura.LocalHeckeLift.conv_comm (E := x.F) (w := x.v) (N := n) (φ := φ) (ψ := ψ)
    (by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact hφ) (by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact hψ)
  rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at this

theorem irr_span {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (y : σ.V) (hy : y ≠ 0) (z : σ.V) :
    z ∈ Submodule.span ℂ (Set.range fun g => σ.π g y) := by
  have hW : ∀ g, Submodule.span ℂ (Set.range fun g => σ.π g y) ≤
      (Submodule.span ℂ (Set.range fun g => σ.π g y)).comap (σ.π g) := fun g =>
    Submodule.span_le.2 (by
      rintro _ ⟨g', rfl⟩
      exact Submodule.subset_span ⟨g * g', show σ.π (g * g') y = σ.π g (σ.π g' y) by rw [map_mul, Module.End.mul_apply]⟩)
  let W : Subrepresentation σ.π := ⟨Submodule.span ℂ (Set.range fun g => σ.π g y), fun g _ hv => hW g hv⟩
  have hyW : y ∈ W.toSubmodule := Submodule.subset_span ⟨1, show σ.π 1 y = y by rw [map_one, Module.End.one_apply]⟩
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · rw [h] at hyW
    exact absurd ((Submodule.mem_bot ℂ).1 hyW) hy
  · have hz : z ∈ (⊤ : Subrepresentation σ.π).toSubmodule := Submodule.mem_top
    rw [← h] at hz
    exact hz

end ArtinGaloisProofs.SphericalMultiplicityOne₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.sphOne_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.SphOne := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.SphOne
  intro x n σ v w hv hw h0
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hv hw
  exact ArtinGaloisProofs.SphericalMultiplicityOne₂.core (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) σ.π (ArtinGaloisProofs.SphericalMultiplicityOne₂.finite_orbit_integralGL_coset x n)
    (ArtinGaloisProofs.SphericalMultiplicityOne₂.cnt_gl x n) (ArtinGaloisProofs.SphericalMultiplicityOne₂.comm_gl x n)
    (ArtinGaloisProofs.SphericalMultiplicityOne₂.irr_span σ) (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 hv) (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 hw) h0
