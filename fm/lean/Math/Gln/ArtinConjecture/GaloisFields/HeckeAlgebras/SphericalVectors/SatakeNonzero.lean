import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.WhittakerModel
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.ShintaniCauchy
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ShintaniFormula

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem rho_deg0 {r : LocalCorrespondence.WD x N} (hU : r.Unr) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) : r.ρ w = 1 := by
  have h : ∀ a : Fin N → ℂ, r.ρ w *ᵥ a = a := by
    intro a
    have ha : a ∈ r.inv := by rw [hU.2]; trivial
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at ha
    have := ha w hw
    simpa [sub_eq_zero] using this
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem deg_mul (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem rho_pow {r : LocalCorrespondence.WD x N} (hU : r.Unr) (Φ w : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (m : ℕ)
    (hw : LocalCorrespondence.LF.deg w = -(m : ℤ)) : r.ρ w = r.ρ Φ ^ m := by
  have e : w = Φ ^ m * ((Φ ^ m)⁻¹ * w) := by group
  have h0 : LocalCorrespondence.LF.deg ((Φ ^ m)⁻¹ * w) = 0 := by
    rw [deg_mul, show (Φ ^ m)⁻¹ = Φ ^ (-(m : ℤ)) by simp, deg_zpow, hΦ, hw]; ring
  rw [e, map_mul, rho_deg0 hU _ h0, mul_one, map_pow]

theorem sph_of (σ : LocalCorrespondence.Irr x N) (v₀ : σ.V) (hv : v₀ ≠ 0) (α : Multiset ℂ) (hS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α) :
    WeilDeligneDictionary.Spherical σ α := by
  refine ⟨hS.1, v₀, hv, hS.2.1, fun ϖ hϖ i hi => ?_⟩
  rw [hS.2.2 ϖ hϖ i hi]
  congr 1
  push_cast
  rfl

theorem unramifiedPowerSums_of_satakeParameter (σ : LocalCorrespondence.Irr x N) (v₀ : σ.V) (hv : v₀ ≠ 0) (α : Multiset ℂ) (hS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α)
    (β : Fin N → ℂ) (hβ : Finset.univ.val.map β = α) : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ (fun m => ∑ i, β i ^ m) := by
  intro a ε r hL
  obtain ⟨h1, -, h3⟩ := ((WeilDeligneDictionary.checksS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) a ε r hL).1 x N σ
  have hU := h1.1 ⟨v₀, hv, hS.2.1⟩
  refine ⟨hU, fun w m hw hm => ?_⟩
  obtain ⟨-, hSan, -, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have hroots := h3 α (sph_of σ v₀ hv α hS) Φ hΦ
  unfold LocalCorrespondence.WD.tr
  rw [rho_pow hU Φ w hΦ m hw, AutomorphicRepresentationsGL.tr_pow, hroots, ← hβ]
  exact ArtinGaloisProofs.CasselmanShalikaJacobiTrudi.sum_map_pow_multiset_eq_powerSum β m

theorem ne_zero (σ : LocalCorrespondence.Irr x N) (v₀ : σ.V) (hv : v₀ ≠ 0) (α : Multiset ℂ) (hS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α)
    (β : Fin N → ℂ) (hβ : Finset.univ.val.map β = α) (i : Fin N) : β i ≠ 0 := by
  obtain ⟨-, hSan, ⟨a, ε, r, hL⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨h1, -, h3⟩ := ((WeilDeligneDictionary.checksS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) a ε r hL).1 x N σ
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have hroots := h3 α (sph_of σ v₀ hv α hS) Φ hΦ
  have hdet : ((r x N σ).ρ Φ).det ≠ 0 := by
    have e : (r x N σ).ρ Φ * (r x N σ).ρ Φ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    intro h0
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [Matrix.det_eq_prod_roots_charpoly, hroots, ← hβ] at hdet
  intro h0
  apply hdet
  exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, h0⟩)

end ArtinGaloisProofs.ShintaniFormula
