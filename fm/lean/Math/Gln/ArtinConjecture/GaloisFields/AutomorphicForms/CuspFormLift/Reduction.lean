import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.DeterminantTwist
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FixedVectorLift
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs

def InfCharacterSumImaginary : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → π.Unitary →
  (∑ τ : k →+* ℂ, (π.inf τ).sum).re = 0

def TwistConductorExponentBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.LevCond → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  ∀ hN : 0 < N, ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ B : RamanujanSelberg.Pl k → ℕ, ∀ π, PairsW F π →
    ∀ (t : ℝ) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (ψ : RamanujanSelberg.GK k N → ℂ) (hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g)), RamanujanSelberg.IsAdelicModelComparison e →
      ψ ∈ (π.twAbs ((t : ℂ) * Complex.I)).fin → ArtinGalois.Aut.Sph (fun g => ψ (e g)) →
        ∀ v ∈ Sg, ArtinGalois.AutomorphicAnalyticInputs.aExp (⟨N, hN, fun g => ψ (e g), hC⟩ : RamanujanSelberg.Form k) v ≤ B v

theorem cuspFormLiftOfConductorCompat_of (hRe : InfCharacterSumImaginary) (hCo : TwistConductorExponentBound) : ArtinGalois.AutomorphicHeckeAnalysis.CuspFormLiftCompatibility.CuspFormLiftOfConductorCompat := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CuspFormLiftCompatibility.CuspFormLiftOfConductorCompat
  intro hLev hCD hComp k _ _ N Sg F hN hA hF
  obtain ⟨B, hB⟩ := hCo hLev hCD hComp k N Sg F hN hA hF
  choose l hl using hA.2.2.2
  have hq1 : ∀ v : RamanujanSelberg.Pl k, 1 ≤ RamanujanSelberg.q v := fun v => by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  have hcard : 0 < Fintype.card (k →+* ℂ) := by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos
  set S : ℂ := ∑ τ, (l τ).sum with hSdef
  set t : ℝ := -S.im / ((N : ℝ) * Fintype.card (k →+* ℂ)) with htdef
  refine ⟨(∏ v ∈ Sg, RamanujanSelberg.q v ^ B v) * ∏ τ, (((l τ).map (· + (t : ℂ) * Complex.I)).map fun z => 1 + ‖z‖).prod,
    fun w => ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I)), fun w h => ?_, fun π hP => ?_⟩
  · have hq : ((RamanujanSelberg.q w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le one_pos (hq1 w)).ne'
    exact hq ((Complex.cpow_eq_zero_iff _ _).1 h).1
  obtain ⟨e, ψ, hC, hE, hψ, hSat, hInf⟩ := tw_form Sg F hN hA hF π hP t
  have hlπ : ∀ τ, l τ = π.inf τ := by
    obtain ⟨e0, μ, D, hE0, hPr, ψ0, hψ0, hne0⟩ := hP
    exact fun τ => inf_eq F hN hF π e0 μ D hE0 hPr ψ0 hψ0 hne0 τ (l τ) (hl τ)
  have hU : π.Unitary := by
    obtain ⟨_e, _μ, _D, _hE, hPr, _⟩ := hP
    obtain ⟨-, -, -, s, hs, hc, -⟩ := hPr
    exact ⟨s, hs, hc⟩
  have hSph : ArtinGalois.Aut.Sph (fun g => ψ (e g)) := by
    refine Filter.eventually_cofinite.2 (Sg.finite_toSet.subset fun v hv => ?_)
    by_contra h
    exact hv ⟨_, hSat v h⟩
  let f : RamanujanSelberg.Form k := ⟨N, hN, fun g => ψ (e g), hC⟩
  have hmem : f.φ ∈ ArtinGalois.Aut.SatakeSpan f.φ :=
    Submodule.subset_span ⟨hSph, hC, Filter.Eventually.of_forall fun u a h => h⟩
  have hinfC : ∀ τ, ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = (l τ).map (· + (t : ℂ) * Complex.I) := by
    intro τ
    have hS : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ ((l τ).map (· + (t : ℂ) * Complex.I)) := ⟨f.φ, hmem, hC.ne, hInf τ (l τ) (hl τ)⟩
    have hu := (hCD _ f hSph).2.1 τ
    have hex : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l := ⟨_, hS⟩
    unfold ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter
    rw [dif_pos hex]
    exact hu.unique hex.choose_spec hS
  have hsum : ∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum = 0 := by
    simp only [hinfC]
    have h1 : ∀ τ, ((l τ).map (· + (t : ℂ) * Complex.I)).sum = (l τ).sum + N * ((t : ℂ) * Complex.I) := by
      intro τ
      rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, hlπ τ, card_inf]
      simp [nsmul_eq_mul]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hre : S.re = 0 := by
      rw [hSdef]; simp only [hlπ]; exact hRe k N π hN hU
    rw [← hSdef]
    have hNc : ((N : ℝ) * Fintype.card (k →+* ℂ)) ≠ 0 := by positivity
    apply Complex.ext
    · simp [hre]
    · simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      rw [htdef]; field_simp; ring
  have hcond : ArtinGalois.AutomorphicAnalyticInputs.cond f ≤ (∏ v ∈ Sg, RamanujanSelberg.q v ^ B v) *
      ∏ τ, (((l τ).map (· + (t : ℂ) * Complex.I)).map fun z => 1 + ‖z‖).prod := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.cond
    simp only [hinfC]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun τ _ => Multiset.prod_nonneg fun x hx => ?_)
    · rw [finprod_eq_prod_of_mulSupport_subset _ (s := Sg) ?_]
      · exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (le_trans zero_le_one (hq1 v)) _)
          fun v hv => pow_le_pow_right₀ (hq1 v) (hB π hP t e ψ hC hE hψ hSph v hv)
      · intro v hv
        by_contra h
        apply hv
        have : ArtinGalois.AutomorphicAnalyticInputs.aExp f v = 0 := ((hCD _ f hSph).1 v).2 ⟨hSph, f.φ, hmem, hC.ne, _, hSat v h⟩
        simp [this]
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; positivity
  exact ⟨f, ⟨hSph, hsum⟩, rfl, hcond, fun w hw => hSat w hw⟩
end ArtinGaloisProofs.FixedVectorLift
