import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.NormBounds
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Main
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lF
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R K K' : Type} [NormedCommRing R] [NormedCommRing K]
  [NormedCommRing K'] {D : PolarGapData r (IntegerSubring₃ k)}

theorem heightTwoPeriodRing_norm_bounds (P : HeightTwoPeriodRing k ρ f R) : 0 < ρ ∧ ρ < 1 ∧ ‖(l : ℂ_[l])‖ ≤ ρ ∧ ‖(l : ℂ_[l])‖ < 1 ∧ ‖(l : R)‖ < 1 ∧ ‖(1 : R)‖ ≤ 1 := by
  obtain ⟨hul, -, hlρ, hρ1, -⟩ := P.ul
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlC : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := padicComplex_norm_prime₈
  have hlC1 : ‖(l : ℂ_[l])‖ < 1 := by rw [hlC]; exact inv_lt_one_of_one_lt₀ hl1
  refine ⟨lt_of_lt_of_le (by positivity) hlρ, hρ1, hlC ▸ hlρ, hlC1, ?_, hul.2.2⟩
  have e : (l : R) = P.al (l : k.1) := (map_natCast P.al l).symm
  rw [e]
  refine (norm_al_le₂ P _).trans_lt ?_
  have : (((l : k.1)) : ℂ_[l]) = (l : ℂ_[l]) := by push_cast; rfl
  rw [this]; exact hlC1

theorem lift_unique_of_lf {K2 : Type} [NormedCommRing K2] (P : HeightTwoPeriodRing k ρ f R) {S2 : Type} [NormedCommRing S2] (C : PolarGapLaurentChart D ℂ_[l] K)
    (C2 : PolarGapLaurentChart D S2 K2) (hl2 : ‖(l : S2)‖ < 1) (s : ℂ_[l] → S2) (hs : IsApproximateHom s ρ)
    (hc : ∀ c, ‖c‖ ≤ 1 → ‖s (C.ι c) - C2.ι c‖ ≤ ρ) {ψ1 ψ2 : C.toCe.Z l →+ C2.toCe.Z l}
    (h1 : C.LiftsCoefficientMap C2 s ρ ψ1) (h2 : C.LiftsCoefficientMap C2 s ρ ψ2) : ψ1 = ψ2 := by
  obtain ⟨hρ0, hρ1, -, hlC, -⟩ := heightTwoPeriodRing_norm_bounds P
  exact (LtL_W2_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds l r (IntegerSubring₃ k) ℂ_[l] K S2 K2 D C C2 s ρ (Fact.out) hlC hl2 hρ0 hρ1
    hs hc).unique h1 h2

variable (P : HeightTwoPeriodRing k ρ f R) (C : PolarGapLaurentChart D ℂ_[l] K) (C' : PolarGapLaurentChart D R K') (hCι : C.ι = (IntegerSubring₃ k).subtype)
  (hC'ι : ∀ c (h : c.1 ∈ k.1), C'.ι c = P.al ⟨c, h⟩)
include hCι hC'ι

theorem theta_acts_on_cover (ψ : C.toCe.Z l →+ C'.toCe.Z l) (hψ : C.LiftsCoefficientMap C' P.s ρ ψ) :
    ∃ (Ψ : K' →+* K) (τ : C'.toCe.Z l →+ C.toCe.Z l), C'.Up C.toLr P.θ Ψ ∧ (∀ x, ‖Ψ x‖ ≤ ‖x‖) ∧
      (∀ ρ', 0 ≤ ρ' → ρ' < 1 → C'.LiftsCoefficientMap C P.θ ρ' τ) ∧ (∀ x, τ (ψ x) = x) ∧
      (C'.toCe.IsScaledPrimeInvertible l → C.toCe.IsScaledPrimeInvertible l → ∀ (L' : C'.toCe.Q → K') (L : C.toCe.Q → K), C'.toCe.Lo l L' → C.toCe.Lo l L →
        ∀ y, Ψ (L' (C'.toCe.at y 0)) = L (C.toCe.at (τ y) 0)) := by
  obtain ⟨hρ0, hρ1, -, hlC, hlR, -⟩ := heightTwoPeriodRing_norm_bounds P
  have := P.ul.1.1
  have hι : ∀ c, P.θ (C'.ι c) = C.ι c := by
    intro c; rw [hC'ι c (mem_and_norm_le_one_of_Ob k c).1, hCι]; exact (P.cs _).1
  obtain ⟨Ψ, τ, hup, hn, hLf, hL⟩ := contracting_ringHom_acts_on_cover C' C P.θ (fun x => (P.nm.1 x).1) hι (norm_natCast_lt_one_of_Lr C'.toLr hlR) (norm_natCast_lt_one_of_Lr C.toLr hlC)
  refine ⟨Ψ, τ, hup, hn, hLf, ?_, hL⟩
  have h1 : C.LiftsCoefficientMap C (P.θ ∘ P.s) ρ (τ.comp ψ) :=
    lifts_comp₂ oneUnitNormalForm_holds C C' C P.s P.θ hρ0 hρ1 P.ul.2.2.2.2.2.2.1 (nearHom_of_ringHom P.θ (fun x => (P.nm.1 x).1) hρ0.le)
      ψ τ hψ (hLf ρ hρ0.le hρ1)
  have h2 : C.LiftsCoefficientMap C id ρ (τ.comp ψ) :=
    lifts_congr_of_close C C _ _ (fun c hc => by simp [(P.li c hc).1, hρ0.le]) _ h1
  have h3 := lifts_id_id (l := l) oneUnitNormalForm_holds C hρ0.le hρ1
  have e := lift_unique_of_lf P C C hlC id (isApproximateHom_id hρ0.le) (fun c _ => by simp [hρ0.le]) h2 h3
  exact fun x => DFunLike.congr_fun e x


theorem phi_acts_on_cover (ψ : C.toCe.Z l →+ C'.toCe.Z l) (hψ : C.LiftsCoefficientMap C' P.s ρ ψ) (π : C.toCe.Z l →+ C.toCe.Z l)
    (hπ : C.LiftsCoefficientMap C (· ^ l ^ (2 * f)) ρ π) :
    ∃ (Ψ : K' →+* K') (τ : C'.toCe.Z l →+ C'.toCe.Z l), C'.Up C'.toLr P.Φ Ψ ∧ (∀ x, ‖Ψ x‖ ≤ ‖x‖) ∧
      (∀ ρ', 0 ≤ ρ' → ρ' < 1 → C'.LiftsCoefficientMap C' P.Φ ρ' τ) ∧ (∀ x, τ (ψ x) = ψ (π x)) ∧
      (C'.toCe.IsScaledPrimeInvertible l → ∀ (L' : C'.toCe.Q → K'), C'.toCe.Lo l L' →
        ∀ y, Ψ (L' (C'.toCe.at y 0)) = L' (C'.toCe.at (τ y) 0)) := by
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, h1R⟩ := heightTwoPeriodRing_norm_bounds P
  have := P.ul.1.1
  have hNh := P.ul.2.2.2.2.2.2.1
  have hι : ∀ c, P.Φ (C'.ι c) = C'.ι c := by
    intro c; rw [hC'ι c (mem_and_norm_le_one_of_Ob k c).1]; exact (P.cs _).2.1
  have hΦn : ∀ x, ‖P.Φ x‖ ≤ ‖x‖ := fun x => (P.nm.1 x).2.1
  have hlK' := norm_natCast_lt_one_of_Lr C'.toLr hlR
  obtain ⟨Ψ, τ, hup, hn, hLf, hL⟩ := contracting_ringHom_acts_on_cover C' C' P.Φ hΦn hι hlK' hlK'
  refine ⟨Ψ, τ, hup, hn, hLf, ?_, fun hq L' hL' => hL hq hq L' L' hL' hL'⟩
  have hpow : IsApproximateHom (fun x : ℂ_[l] => x ^ l ^ (2 * f)) ρ := isApproximateHom_pow_prime_pow₂ (Fact.out) hρ0.le hlρ
  have hΦN := nearHom_of_ringHom P.Φ hΦn hρ0.le
  have h1 : C.LiftsCoefficientMap C' (P.s ∘ fun x : ℂ_[l] => x ^ l ^ (2 * f)) ρ (ψ.comp π) :=
    lifts_comp₂ oneUnitNormalForm_holds C C C' _ P.s hρ0 hρ1 hpow hNh π ψ hπ hψ
  have h2 : C.LiftsCoefficientMap C' (P.Φ ∘ P.s) ρ (τ.comp ψ) :=
    lifts_comp₂ oneUnitNormalForm_holds C C' C' P.s P.Φ hρ0 hρ1 hNh hΦN ψ τ hψ (hLf ρ hρ0.le hρ1)
  have h1' : C.LiftsCoefficientMap C' (P.Φ ∘ P.s) ρ (ψ.comp π) := by
    refine lifts_congr_of_close C C' _ _ (fun c hc => ?_) _ h1
    simp only [Function.comp, frobenius_section_eq_pow P hc]
    exact approximateHom_norm_map_pow_sub_le hNh hρ1.le hc (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc) _
  have hc : ∀ c, ‖c‖ ≤ 1 → ‖(P.Φ ∘ P.s) (C.ι c) - C'.ι c‖ ≤ ρ := by
    intro c hc
    have hob := (mem_and_norm_le_one_of_Ob k c).1
    rw [hCι, hC'ι c hob]
    simp only [Function.comp, Subring.coe_subtype]
    rw [← (P.cs ⟨c, hob⟩).2.1, ← map_sub]
    exact (hΦn _).trans ((P.cs ⟨c, hob⟩).2.2.2.2.1 hc).2.1
  have e := lift_unique_of_lf P C C' hlR _ (nearHom_comp h1R hρ1.le hNh hΦN) hc h2 h1'
  exact fun x => DFunLike.congr_fun e x

theorem galois_acts_on_cover (ψ : C.toCe.Z l →+ C'.toCe.Z l) (hψ : C.LiftsCoefficientMap C' P.s ρ ψ) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (g : C.toCe.Z l →+ C.toCe.Z l) (hg : C.LiftsCoefficientMap C σ ρ g) :
    ∃ (Ψ : K' →+* K') (τ : C'.toCe.Z l →+ C'.toCe.Z l), C'.Up C'.toLr (P.ac σ) Ψ ∧ (∀ x, ‖Ψ x‖ ≤ ‖x‖) ∧
      (∀ ρ', 0 ≤ ρ' → ρ' < 1 → C'.LiftsCoefficientMap C' (P.ac σ) ρ' τ) ∧ (∀ x, τ (ψ x) = ψ (g x)) ∧
      (C'.toCe.IsScaledPrimeInvertible l → ∀ (L' : C'.toCe.Q → K'), C'.toCe.Lo l L' →
        ∀ y, Ψ (L' (C'.toCe.at y 0)) = L' (C'.toCe.at (τ y) 0)) := by
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, h1R⟩ := heightTwoPeriodRing_norm_bounds P
  have := P.ul.1.1
  have hNh := P.ul.2.2.2.2.2.2.1
  have hga := P.ga σ hσ
  have hι : ∀ c, P.ac σ (C'.ι c) = C'.ι c := by
    intro c; rw [hC'ι c (mem_and_norm_le_one_of_Ob k c).1]; exact hga.2.2.1 _
  have hAn : ∀ x, ‖P.ac σ x‖ ≤ ‖x‖ := fun x => (hga.2.2.2.2 x).2.1
  have hlK' := norm_natCast_lt_one_of_Lr C'.toLr hlR
  obtain ⟨Ψ, τ, hup, hn, hLf, hL⟩ := contracting_ringHom_acts_on_cover C' C' (P.ac σ) hAn hι hlK' hlK'
  refine ⟨Ψ, τ, hup, hn, hLf, ?_, fun hq L' hL' => hL hq hq L' L' hL' hL'⟩
  have hσN : IsApproximateHom (σ : ℂ_[l] → ℂ_[l]) ρ := nearHom_of_ringHom (σ : ℂ_[l] →+* ℂ_[l]) (fun z => (hσ.1 z).le) hρ0.le
  have hAN := nearHom_of_ringHom (P.ac σ) hAn hρ0.le
  have h1 : C.LiftsCoefficientMap C' (P.s ∘ (σ : ℂ_[l] → ℂ_[l])) ρ (ψ.comp g) :=
    lifts_comp₂ oneUnitNormalForm_holds C C C' _ P.s hρ0 hρ1 hσN hNh g ψ hg hψ
  have h2 : C.LiftsCoefficientMap C' (P.ac σ ∘ P.s) ρ (τ.comp ψ) :=
    lifts_comp₂ oneUnitNormalForm_holds C C' C' P.s (P.ac σ) hρ0 hρ1 hNh hAN ψ τ hψ (hLf ρ hρ0.le hρ1)
  have h1' : C.LiftsCoefficientMap C' (P.ac σ ∘ P.s) ρ (ψ.comp g) := by
    refine lifts_congr_of_close C C' _ _ (fun c hc => ?_) _ h1
    simp only [Function.comp]
    rw [norm_sub_rev]; exact hga.2.2.2.1 c hc
  have hc : ∀ c, ‖c‖ ≤ 1 → ‖(P.ac σ ∘ P.s) (C.ι c) - C'.ι c‖ ≤ ρ := by
    intro c hc
    have hob := (mem_and_norm_le_one_of_Ob k c).1
    rw [hCι, hC'ι c hob]
    simp only [Function.comp, Subring.coe_subtype]
    rw [← hga.2.2.1 ⟨c, hob⟩, ← map_sub]
    exact (hAn _).trans ((P.cs ⟨c, hob⟩).2.2.2.2.1 hc).2.1
  have e := lift_unique_of_lf P C C' hlR _ (nearHom_comp h1R hρ1.le hNh hAN) hc h2 h1'
  exact fun x => DFunLike.congr_fun e x

end C1lF
end PadicSections.G.LocalCurveModels
