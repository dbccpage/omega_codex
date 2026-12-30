import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.FineChainCapProduct
import Gln.ArtinConjecture.GaloisFields.Topology.FundamentalChain.OrbitCombinatorics
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitCombinatoricsSupport
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGaloisProofs.z4comb

theorem orbitCombinatorics_support : ArtinGalois.FineFundamentalChainCap.CombinatorialChainWithSupport := by
  intro hOr K _ _ N X o c T R _ _ hT
  obtain ⟨hinv, hRT, hrep, huniq, hsupp, hor0, -, hfree, hfaceFree, hlf, hae, hface⟩ := hT
  let ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ :=
    Finsupp.onFinset R (fun σ => if σ ∈ R then X.orient o σ else 0) fun σ h => by
      by_contra h'
      exact h (if_neg h')
  have hch : ∀ ρ ∈ R, ch ρ = X.orient o ρ := fun ρ hρ => if_pos hρ
  have hsup : ch.support = R := by
    ext σ
    rw [Finsupp.mem_support_iff]
    refine ⟨fun h => ?_, fun h => by rw [hch σ h]; exact hor0 σ (hRT h)⟩
    by_contra h'
    exact h (if_neg h')
  refine ⟨ch, hsup.subset, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [hsup] at hσ
    exact hsupp σ (hRT hσ)
  · intro e t ht
    rw [hsup, Finset.sum_congr rfl fun ρ hρ => by rw [hch ρ hρ]]
    obtain ⟨hfin, hsum⟩ := hface e t ht
    rw [face_sum hinv hRT hrep huniq (fun g σ => hOr K N X o g σ) (fun k a => e ▸ k.succAbove a) t
      (fun σ hσ k g hk hg => by
        subst hk
        exact hfaceFree e σ hσ k g ht hg)
      hfin.toFinset (fun σ => Set.Finite.mem_toFinset hfin)]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
    exact hsum
  · intro σ hσ z hz
    rw [hsup] at hσ
    exact hits_fin hinv hRT hfree hσ (hlf z hz)
  · filter_upwards [hae] with z hz hzc hzs
    rw [hsup, Finset.sum_congr rfl fun ρ hρ => by rw [hch ρ hρ, orient_sq X o ρ (hor0 ρ (hRT hρ)), one_mul]]
    rw [← Nat.cast_sum, hits_count hinv hRT hrep huniq hfree (hlf z hzc), hz hzc hzs, Nat.cast_one]

end ArtinGaloisProofs.OrbitCombinatoricsSupport

theorem ArtinGalois.FineFundamentalChainCap.orbitCombinatorics_support_holds : ArtinGalois.FineFundamentalChainCap.CombinatorialChainWithSupport := ArtinGaloisProofs.OrbitCombinatoricsSupport.orbitCombinatorics_support
