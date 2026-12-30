import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
namespace FlathPullbackForm
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem flath_j (π : Cusp K (Fin n)) (v : Pl K) : ∃ (ρ : Rp (GLv (Fin n) v)) (j : ρ.Y →ₗ[ℂ] (GK K n → ℂ)), ρ.Good ∧
    SymplecticTransfer.Admis ρ.π ∧ (∀ y, j y ∈ π.fin) ∧ (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ Function.Injective j := by
  obtain ⟨ρ, hg, ha, hsp⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  obtain ⟨ψ, hψ, hne⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  obtain ⟨j, hjf, hji, hj0⟩ : ∃ j : ρ.Y →ₗ[ℂ] (GK K n → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => x = 0) ?_ rfl
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hψ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    rw [hc j h1 h2]; rfl
  refine ⟨ρ, j, hg, ha, hjf, hji, LinearMap.ker_eq_bot.1 ?_⟩
  refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 (LinearMap.ker_eq_top.1 h)
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hji, hx]; funext g; rfl
def PullbackSesquilinearForm {Y : Type} [AddCommGroup Y] [Module ℂ Y] (B : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ)
    (j : Y →ₗ[ℂ] (GK K n → ℂ)) : Y →ₗ[ℂ] Y →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => B (j a) (j b))
    (fun a a' b => by simp) (fun c a b => by simp) (fun a b b' => by simp) (fun c a b => by simp)
theorem Bj_apply_eq_form_map {Y : Type} [AddCommGroup Y] [Module ℂ Y] (B : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ)
    (j : Y →ₗ[ℂ] (GK K n → ℂ)) (a b : Y) : PullbackSesquilinearForm B j a b = B (j a) (j b) := rfl
theorem exists_peterssonProductProperties_eq_inner {φ : GK K n → ℂ} {π μ D} (c : Cb φ) (p : PairsWithCuspidal φ π μ D) :
    ∃ B, PeterssonProductProperties φ π B ∧ ∀ a ∈ TranslateSpanSup φ π, ∀ b ∈ TranslateSpanSup φ π, B a b = ipK μ D a b := by
  obtain ⟨s, h⟩ := SquareIntegrableTranslateSpan.exists_isSquareIntegrableAutomorphicSpace_translateSpanSup c p
  obtain ⟨hμ, hD, -⟩ := p
  obtain ⟨τ, hτ⟩ := h.ex_tau
  obtain ⟨C, hC⟩ := c.bdd
  have m : ∀ x, rt x φ ∈ TranslateSpanSup φ π := fun x => Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  have l : π.1 ≤ TranslateSpanSup φ π := le_sup_right
  refine ⟨SquareIntegrableTranslateSpan.PullbackSesquilinearForm₂ τ, ⟨fun x a ha b hb => ?_, fun a ha b hb => ?_, fun b hb b0 => ?_, fun a ha b hb => ?_, ?_, ?_⟩,
    fun a ha b hb => ?_⟩
  · exact h.iv hD hτ x (l hb) ha
  · exact (inner_conj_symm (τ b) (τ a)).symm
  · exact h.pos hD hτ (l hb) b0
  · exact continuous_const.inner (h.cont_tau hD hτ ha)
  · intro 𝕜 _ j P T cj hP hT f hf X a ha
    exact h.hasDerivAt_inner_rightTranslate_exp hD hτ cj hP l hT hf X ha
  · intro Z _ _ _ _ ν _ α j hα hj h0 b hb
    exact h.fubini_integral_mul_inner_translate_eq_zero hD hτ m c.cont hC ν hα hj h0 (l hb)
  · have := hτ.inner ha hb
    rw [SquareIntegrableTranslateSpan.int_nu] at this
    exact this
end FlathPullbackForm
open FlathPullbackForm
theorem l2G : L2G := by
  intro hF hS K _ _ n φ π B v hB hJ
  obtain ⟨ρ, J, hg, ha, hjf, hji, hinj⟩ := flath_j π v
  have hne : ∀ y, y ≠ 0 → J y ≠ 0 := fun y hy h => hy (hinj (by simpa using h))
  obtain ⟨y, hy⟩ := @exists_ne _ hg.2.1 0
  have hloc : π.IsLoc v ρ := ⟨hg, J, fun h => hne y hy (by simp [h]), fun y => (hjf y).1, hji⟩
  have hJ' : CasselmanExponentBound₂ ρ := CompletionIsometryTransport.casselmanExponentBound_of_iso (AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalHarmonicAnalysis.locAll.1 K n π v).2.2.1 ρ hloc)) hJ
  have m : ∀ y, J y ∈ π.1 := fun y => (hjf y).1
  have m' : ∀ y, J y ∈ TranslateSpanSup φ π := fun y => Submodule.mem_sup_right (m y)
  refine ⟨J y, hjf y, hne y hy, ?_⟩
  have := hF K n v ρ (PullbackSesquilinearForm B J) ha hJ' (fun g a b => ?_) (fun a b => hB.herm _ (m a) _ (m b))
    (fun a a0 => hB.pos _ (m a) (hne a a0)) y y
  · simpa only [Bj_apply_eq_form_map, hji] using this
  · simp only [Bj_apply_eq_form_map, hji]
    exact hB.inv _ _ (m' a) _ (m b)
theorem temperedAtOfKFiniteVector_holds : TemperedAtOfKFiniteVector := by
  intro iA iB sD iD bd s2 hL sU uH cM K _ _ n φ π e hn hU hE hsat k _ _ j hj
  obtain ⟨-, μ₁, D, hμ, hD, hc⟩ := π.2
  obtain ⟨ψ₀, h₀, h₀'⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have c₀ := bd K n π hn hU ψ₀ h₀ h₀'
  obtain ⟨s, s0, hs⟩ := hU
  have p₀ : PairsWithCuspidal ψ₀ π μ₁ D := ⟨hμ, hD, hc, s, s0, hs, fun a ha t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs ψ₀ h₀.1 t g, mul_left_comm]⟩
  obtain ⟨B, hB, hi⟩ := exists_peterssonProductProperties_eq_inner c₀ p₀
  obtain ⟨ψ, hψ, h0, hl⟩ := hj ψ₀ B hB
  have cψ := bd K n π hn ⟨s, s0, hs⟩ ψ hψ h0
  obtain ⟨-, hjF, -⟩ := iB K n e hE
  obtain ⟨μ, κ, κ0, pm, im, hf⟩ := cM iB K n e μ₁ D hn hE hμ hD
  have mV : ψ ∈ TranslateSpanSup ψ₀ π := Submodule.mem_sup_right hψ.1
  have mR : ∀ x, rt x ψ ∈ TranslateSpanSup ψ₀ π := fun x => Submodule.mem_sup_right (π.rinv x ψ hψ.1)
  refine ⟨fun g => ψ (e g), iD iB sD K n e ψ hE cψ, ?_, μ, pm, im, fun ν hν p hp => ?_⟩
  · filter_upwards [FiniteVectorLocalAveraging.ev_fix π hψ] with v hv a ha
    obtain ⟨hsp, hsa⟩ := hsat v a ha
    obtain ⟨hK, -, -, -⟩ := hL K n v
    obtain ⟨-, -, hsph, hsat'⟩ := sU K n π v
    obtain ⟨α, hα⟩ := hsph.1 hsp
    refine ⟨ha.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show ψ (e (g * finitePlaceEmbedding v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hv k (hK ▸ hk)) (e g)
    · have h := uH hL sU K n π v α hα ψ hψ hv ϖ hϖ i hi (e g)
      rw [← hsa, hsat' α hα]
      simp only [hecke, map_mul, hjF]
      exact h
  · have key : (fun h : (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker =>
        ∫ y, ψ (e (y.out⁻¹ * j h.1)) * star (ψ (e y.out⁻¹)) ∂μ) = fun h => κ * B (rt (e (j h.1)) ψ) ψ := by
      funext h
      have t := hf ψ cψ (j h.1) 1
      have r1 : rt (e 1) ψ = ψ := by ext g; simp [rt]
      simp only [mul_one] at t
      rw [t, r1, hi _ (mR _) _ mV]
    rw [key]
    exact (hl ν hν p hp).const_mul κ
end RamanujanSelberg
