import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeEigenDecomposition.Annihilation
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part15
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFiniteDecomposition
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)}

theorem heckeEigenvalue_eq_of_eq_off_finset {A : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ} {a : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ} (hA : InHeckeTranslationAlgebra Sg A a)
    (s s' : RamanujanSelberg.Pl k → Multiset ℂ) (h : ∀ w ∉ Sg, s w = s' w) : a s = a s' :=
  hA (fun _ a => ∀ s s' : RamanujanSelberg.Pl k → Multiset ℂ, (∀ w ∉ Sg, s w = s' w) → a s = a s') (fun _ _ _ => rfl)
    (fun w hw _ _ _ _ s s' h => by simp only [h w hw]) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ ha hb s s' h => by simp only [Pi.add_apply, ha s s' h, hb s s' h])
    (fun c _ _ ha s s' h => by simp only [Pi.smul_apply, ha s s' h])
    (fun _ _ _ _ ha hb s s' h => by simp only [Pi.mul_apply, ha s s' h, hb s s' h]) s s' h

theorem heckeSystemsFiniteOrthogonal_of (h1 : PairingFormFiniteness.PairFin) (h2 : HeckeAcrossPairing) : HeckeSystemsFiniteOrthogonal := by
  intro k _ _ N Sg F hN hAdm hF
  obtain ⟨Λ, hc, hΛ⟩ := h1 k N Sg F hN hAdm hF
  refine ⟨Λ, hc, fun A a hA ha => ?_⟩
  by_contra hne
  have hG : RamanujanSelberg.IsCuspForm (A F) := ArtinGaloisProofs.SatakeLocalReciprocity.cusp_span hF (heckeOperator_map_inSpan hA F (inSpan_self F)) hne
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  have hfun : (fun g => (fun x => A F (e.symm x)) (e g)) = A F := funext fun g => by simp
  have hcb : RamanujanSelberg.Cb (fun x => A F (e.symm x)) := RamanujanSelberg.isoC RamanujanSelberg.isoB k N e _ he (by rw [hfun]; exact hG)
  obtain ⟨π, μ, D, hPr, ψ, hψ, hne'⟩ := RamanujanSelberg.cuspFormPairsWithCuspidal_holds k N _ hN hcb
  obtain ⟨hPF, ha0⟩ := h2 k N Sg F A a π hN hAdm hF hA ⟨e, μ, D, he, hPr, ψ, hψ, hne'⟩
  obtain ⟨s, hs, hsw⟩ := hΛ π hPF
  exact ha0 ((heckeEigenvalue_eq_of_eq_off_finset hA _ s hsw).trans (ha s hs))

theorem spectralFiniteness_of_heckePairing (h1 : PairingFormFiniteness.PairFin) (h2 : HeckeAcrossPairing) : Sp.FinitenessOfBrumleyThornerZaman :=
  spectralFiniteness_of_heckeDecomposition fun _ _ _ _ _ _ _ _ => cuspFormHeckeDecomposition_of (heckeSystemsFiniteOrthogonal_of h1 h2)

theorem head_of (hH : HeckeAcrossPairing) : ArtinGalois.ConditionalImplications.SpectralFinitenessOfPairingFinite :=
  fun h1 _ _ _ _ => spectralFiniteness_of_heckePairing h1 hH

end ArtinGaloisProofs.HeckeFiniteDecomposition
