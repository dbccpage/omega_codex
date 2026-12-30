import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellPartition
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.Support
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF}

theorem dx_singleton_zero (D : Ms x) : D.dx {(0 : x.K)} = 0 := by
  have := D.haar
  exact measure_singleton 0

theorem sfin (D : Ms x) : SigmaFinite D.dx := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have : BorelSpace x.K := ⟨rfl⟩
  infer_instance

theorem elementaryIdentityOfEquivariant_of_shP (hSh : ArtinGalois.ShellSumWhittakerSupport.ShP) : ElementaryIdentityOfEquivariant := by
  unfold ElementaryIdentityOfEquivariant ElementaryDualZetaIdentity
  intro hg hb hGr hCh hUnf hSw
  unfold ForAllElementaryFunctions at *
  intro x n σ D W f m Φ hn hgen hW hEl hinv
  unfold EquivariantShellIdentity at hg
  unfold ElementaryIntegrable at hb
  obtain ⟨c, hc⟩ := hb hGr hCh x n σ D W f m Φ hn hgen hW hEl hinv
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨hI, hE⟩ := hc s hs
  have hT := hg hUnf hSw x n D W f m Φ hn hEl (ArtinGaloisProofs.ElementaryZetaIntegral.whittaker_unipotent_mul₈ hW) hinv s
  obtain ⟨hm, hd, hcov⟩ := hSh x n D hn
  have := sfin D
  set μ := D.dx.prod (Measure.pi fun _ : Fin (n - 1) => D.dx) with hμ
  let S : (Fin n → ℤ) → Set (x.K × (Fin (n - 1) → x.K)) := fun a => {z | InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)}
  have hS : ∀ a, (∫ z, (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) ∂μ) =
      ∫ z in S a, itg D W f s z ∂μ := fun a => by
    rw [← integral_indicator (hm a)]
    rfl
  have hdis : Pairwise (Function.onFun Disjoint S) := fun a b hab =>
    Set.disjoint_left.2 fun z h1 h2 => hab (hd a b _ h1 h2)
  have hsum := hasSum_integral_iUnion (fun a => hm a) hdis hI.integrableOn
  have hnull : μ (⋃ a, S a)ᶜ = 0 := by
    refine measure_mono_null (t := {(0 : x.K)} ×ˢ Set.univ) (fun z hz => ?_) ?_
    · refine ⟨?_, Set.mem_univ _⟩
      by_contra h0
      obtain ⟨a, ha⟩ := hcov z h0
      exact hz (Set.mem_iUnion.2 ⟨a, ha⟩)
    · rw [hμ, Measure.prod_prod, dx_singleton_zero, zero_mul]
  have hU : ∫ z in ⋃ a, S a, itg D W f s z ∂μ = ∫ z, itg D W f s z ∂μ := by
    rw [setIntegral_congr_set (ae_eq_univ.2 hnull), setIntegral_univ]
  rw [hU] at hsum
  have h2 : HasSum (fun a => TorusShellTerm D W Φ s a) (cst D n m * (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) *
      ∫ z, itg D W f s z ∂μ) := by
    have e : (fun a => TorusShellTerm D W Φ s a) = fun a => cst D n m * (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) *
        ∫ z in S a, itg D W f s z ∂μ := funext fun a => by rw [hT a, hS a]
    rw [e]
    exact hsum.mul_left _
  show (∑' a, TorusShellTerm D W Φ s a) = _
  rw [h2.tsum_eq, mul_assoc, hE]

end ArtinGaloisProofs.ShellIntegrals
