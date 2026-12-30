import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.NormalizedCore
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.ClosureUnderIntegrals
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.DeltaVectors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertKernelAdjoint
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF}

theorem cpt_basis {n : ℕ} (O : Set (x.G n)) (hO : O ∈ 𝓝 (1 : x.G n)) :
    ∃ V : Subgroup (x.G n), IsOpen (V : Set (x.G n)) ∧ IsCompact (V : Set (x.G n)) ∧ (V : Set (x.G n)) ⊆ O := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (F := x.F) (v := x.v) (ι := Fin n) hO
  exact ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, SymplecticTransfer.principalCongruenceSubgroupGL_open m, SymplecticTransfer.principalCongruenceSubgroupGL_compact m, fun k hk => hm k hk⟩

theorem good_sub {n : ℕ} (P0 : Subgroup (x.G n)) (hP0 : IsCompact (P0 : Set (x.G n))) (O : Set (x.G n))
    (hO : O ∈ 𝓝 (1 : x.G n)) :
    ∃ U : Subgroup (x.G n), IsOpen (U : Set (x.G n)) ∧ IsCompact (U : Set (x.G n)) ∧ (U : Set (x.G n)) ⊆ O ∧
      ∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U := by
  obtain ⟨V, hVo, hVc, hVO⟩ := cpt_basis O hO
  exact ⟨conjCore P0 V, conjCore_open P0 V hP0 hVo, conjCore_compact P0 V hVo hVc,
    fun g hg => hVO (conjCore_le P0 V hg), conjCore_norm P0 V⟩

theorem lc_level {n : ℕ} (f : x.G n → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ V : Subgroup (x.G n), IsOpen (V : Set (x.G n)) ∧ ∀ y, ∀ u ∈ V, f (y * u) = f y :=
  level_of_lc (fun O hO => by
    obtain ⟨V, hV, -, hVO⟩ := cpt_basis O hO
    exact ⟨V, hV, hVO⟩) f hf hc

theorem eqv_zero (D : LocalCorrespondence.Ms x) {r' : ℕ} {V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)}
    {P0 : Subgroup (x.G (r' + 1))} {ψ0 : x.G (r' + 1) → ℂ} (hPc : IsCompactMirabolicDatum D.ψ V₀ P0 ψ0)
    (σ : LocalCorrespondence.Irr x (r' + 1)) (hgen : σ.Generic) (Wo : x.G (r' + 1) → ℂ) (hmem : Wo ∈ σ.Wh D.ψ⁻¹)
    (hright : ∀ g, ∀ p ∈ P0, Wo (g * p) = (ψ0 p)⁻¹ * Wo g) (h1 : Wo 1 = 0) : Wo = 0 := by
  obtain ⟨hcpt, hO, hV0, hdec, hψc, hmul, hn, hU, hκ, hsupp⟩ := hPc
  have hP : ∀ mm ∈ (MirabolicSet (r' + 1) : Set (x.G (r' + 1))), Wo mm = 0 := fun mm hm => by
    by_contra hne
    obtain ⟨u, hu, p, hp, e⟩ := hsupp Wo (left_eq D hmem) hright mm hm hne
    have h2 := hright 1 p hp
    rw [one_mul] at h2
    apply hne
    rw [e, left_eq D hmem u hu p, h2, h1, mul_zero, mul_zero]
  exact kirillov_injective_inv_character D σ hgen Wo hmem fun g => by rw [ev_d1_eq_apply_Mb]; exact hP _ (Mb_zero_mem_Pr g)

theorem psi_inv_cont (D : LocalCorrespondence.Ms x) : Continuous (⇑(D.ψ⁻¹) : x.K → Circle) := by
  have e : (⇑(D.ψ⁻¹) : x.K → Circle) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply _ _
  rw [e]; exact D.cont.comp continuous_neg

theorem uniq (D : LocalCorrespondence.Ms x) {r' : ℕ} {V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)}
    {P0 : Subgroup (x.G (r' + 1))} {ψ0 : x.G (r' + 1) → ℂ} (hPc : IsCompactMirabolicDatum D.ψ V₀ P0 ψ0)
    (σ : LocalCorrespondence.Irr x (r' + 1)) (hgen : σ.Generic) (F R : x.G (r' + 1) → ℂ) (hF : F ∈ σ.Wh D.ψ⁻¹)
    (hR : R ∈ σ.Wh D.ψ⁻¹) (hFr : ∀ g, ∀ p ∈ P0, F (g * p) = (ψ0 p)⁻¹ * F g)
    (hRr : ∀ g, ∀ p ∈ P0, R (g * p) = (ψ0 p)⁻¹ * R g) (hR1 : R 1 ≠ 0) : F = (F 1 / R 1) • R := by
  set c : ℂ := F 1 / R 1 with hc
  have hmem : (fun g => F g + (-c) * R g) ∈ σ.Wh D.ψ⁻¹ :=
    ArtinGaloisProofs.SplitMirabolicAverage.add_mem_whittaker (psi_inv_cont D) (inv_ne_one.2 D.ne) hF (ArtinGaloisProofs.SplitMirabolicAverage.const_mul_mem_whittaker hR (-c))
  have hz := eqv_zero D hPc σ hgen _ hmem (fun g p hp => by rw [hFr g p hp, hRr g p hp]; ring)
    (by rw [hc]; field_simp; ring)
  funext g
  have := congrFun hz g
  simp only [Pi.zero_apply] at this
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination this
end ArtinGaloisProofs.InertKernelAdjoint
