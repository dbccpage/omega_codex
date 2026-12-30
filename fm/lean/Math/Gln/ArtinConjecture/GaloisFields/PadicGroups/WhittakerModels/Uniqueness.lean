import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.Admissibility
open NumberField IsDedekindDomain Matrix
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalUniqueness
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg ArtinGalois.EllipticWhittakerLocal

theorem superdiagonalSum_eq_double_sum {A : Type} [CommRing A] {n : ℕ} (u : Matrix (Fin n) (Fin n) A) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  unfold SymplecticTransfer.supA
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, if_pos (Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 h))]
  · rw [if_neg h, if_neg (fun h' => h (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 h')))]

theorem whittaker_condition_of_isWhittakerFunctional {x : LocalCorrespondence.LF} {ψ : AddChar x.K Circle} {n : ℕ} (σ : LocalCorrespondence.Irr x n) {Λ : σ.V →ₗ[ℂ] ℂ}
    (h : IsWhittakerFunctional ψ σ Λ) : IsWhittakerFunctionalGL (F := x.F) (v := x.v) σ.π ψ Λ := by
  intro u hu y
  have hb : u.val.BlockTriangular id := fun i j hij => by
    rw [hu i j hij.le, one_apply_ne (fun e => by rw [e] at hij; exact lt_irrefl _ hij)]
  have hd : ∀ i, u.val i i = 1 := fun i => by rw [hu i i le_rfl, one_apply_eq]
  rw [superdiagonalSum_eq_double_sum]
  exact h u hb hd y

end ArtinGaloisProofs.WhittakerFunctionalUniqueness

open ArtinGaloisProofs.WhittakerFunctionalUniqueness in
theorem ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds : ArtinGalois.EllipticWhittakerLocal.WhittakerFunctionalUnique := by
  unfold ArtinGalois.EllipticWhittakerLocal.WhittakerFunctionalUnique
  intro x ψ hc h1 n σ Λ₁ Λ₂ hΛ₁ hΛ₂ hne
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.whittaker_functional_unique (F := x.F) (v := x.v) hc h1 (ArtinGaloisProofs.JacquetAdmissibility.smooth' σ) (ArtinGaloisProofs.JacquetAdmissibility.irred' σ)
    (whittaker_condition_of_isWhittakerFunctional σ hΛ₁) (whittaker_condition_of_isWhittakerFunctional σ hΛ₂) hne
