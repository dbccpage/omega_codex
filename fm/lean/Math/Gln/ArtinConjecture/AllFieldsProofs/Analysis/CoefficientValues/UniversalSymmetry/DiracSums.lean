import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.ValueDiracSums
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.ValueCoefficientRings
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.ValueDomination
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.TwistedDiracSums
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DominatedProducts
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracIntegralValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem dirac (hS : S.IsUniv) (hι : IsPointWithWeightVariable K ι) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, ∀ α β γ, ∃ (T : ℕ → Finset (GL (Fin N) K × (NormalClosureIntegers K)[X]))
      (c : ℕ → GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p]),
      (∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ →
        Tendsto (fun n => ∑ t ∈ T n, c n t • ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) t.2 * φ t.1) y.2) atTop
          (𝓝 (E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
              mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 * tn F P.s (fun x => ev ι (P.hiIn (Iwasawa Λ G) x) y.2) y.1 γ -
            E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
              mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (Iwasawa Λ G)) γ) y.2 * tn F P.s (fun x => ev ι (φ x) y.2) y.1 α))) ∧
      (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ b, IsForm K b → ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
        ‖∑ t ∈ T n, b (c n t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1) - ∑ t ∈ T m, b (c m t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε) ∧
      (∀ (w : ℕ) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ω.w = w → ∀ x ∈ iwahoriSubgroup₈ K N, ω.y = mats x.val →
        ∀ φ ψ : GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ φ = P.coef f ω → algebraMap _ ℂ_[p] ∘ ψ = P.hi w →
        Tendsto (fun n => ∑ t ∈ T n, c n t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)) atTop
          (𝓝 (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu F (!P.s) S (NormalClosureIntegers K) (algebraMap _ _ ∘ (nearCen N F h).indicator ψ) β *
                mu F P.s S (NormalClosureIntegers K) (algebraMap _ _ ∘ φ) α) y.2 * tn F P.s (P.hi w) y.1 γ -
              E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (mu F (!P.s) S (NormalClosureIntegers K) (algebraMap _ _ ∘ (nearCen N F h).indicator ψ) β *
                mu F P.s S (NormalClosureIntegers K) (algebraMap _ _ ∘ ψ) γ) y.2 * tn F P.s (P.coef f ω) y.1 α))) := by
  obtain ⟨cU, hcU, hU⟩ := val_under (P := P) H
  obtain ⟨M, hM⟩ := ev_bdd (G := G) hι.toIsPt.point
  filter_upwards [val_dirac hS H, val_rings (S := S) hι H, twistedSum_dirac hS hι H] with y hvy hry hty
  intro α β γ
  obtain ⟨d₁, hd₁, C₁, hC₁⟩ := hvy α β
  obtain ⟨d₂, hd₂, C₂, hC₂⟩ := hvy γ β
  obtain ⟨e₁, 𝔡₁, c₁, he₁Λ, he₁C, he₁L, hc₁, he₁U, he₁Cau, B₁, hB₁⟩ := hty γ
  obtain ⟨e₂, 𝔡₂, c₂, he₂Λ, he₂C, he₂L, hc₂, he₂U, he₂Cau, B₂, hB₂⟩ := hty α
  have hex : ∀ n : ℕ, ∃ e : ℕ, (((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * (|‖(1 : A)‖ * M| + 3)) * (p : ℝ)⁻¹ ^ e ≤
      1 / ((n : ℝ) + 1) := fun n => exists_prec _ (by positivity)
  choose prec hprec using hex
  have hS0 : ∀ n, 0 ≤ (∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖ := fun n =>
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hx0 : ∀ n, (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ prec n := fun n => by positivity
  have hp1 : ∀ n, ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * ((p : ℝ)⁻¹ ^ prec n * ‖(1 : A)‖ * M) ≤
      1 / ((n : ℝ) + 1) := fun n => by
    refine le_trans ?_ (hprec n)
    have hl : (p : ℝ)⁻¹ ^ prec n * ‖(1 : A)‖ * M ≤ (|‖(1 : A)‖ * M| + 3) * (p : ℝ)⁻¹ ^ prec n := by
      have := le_abs_self (‖(1 : A)‖ * M)
      nlinarith [hx0 n]
    calc _ ≤ _ * ((|‖(1 : A)‖ * M| + 3) * (p : ℝ)⁻¹ ^ prec n) := mul_le_mul_of_nonneg_left hl (hS0 n)
      _ = _ := by ring
  have hp3 : ∀ n, ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * (3 * (p : ℝ)⁻¹ ^ prec n) ≤
      1 / ((n : ℝ) + 1) := fun n => by
    refine le_trans ?_ (hprec n)
    have hl : 3 * (p : ℝ)⁻¹ ^ prec n ≤ (|‖(1 : A)‖ * M| + 3) * (p : ℝ)⁻¹ ^ prec n := by
      nlinarith [abs_nonneg (‖(1 : A)‖ * M), hx0 n]
    calc _ ≤ _ * ((|‖(1 : A)‖ * M| + 3) * (p : ℝ)⁻¹ ^ prec n) := mul_le_mul_of_nonneg_left hl (hS0 n)
      _ = _ := by ring
  refine ⟨fun n => diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
    fun n => diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n), ?_, ?_, ?_⟩
  · intro φ hφ
    have h1 := hry α β d₁ hd₁ _ (hφ.holder H)
    rw [mu₂_coef hφ h α β] at h1
    have h3 := hry γ β d₂ hd₂ _ ((Par.isCoef_hi (R := Iwasawa Λ G) (P := P)).holder H)
    rw [mu₂_coef (Par.isCoef_hi (R := Iwasawa Λ G) (P := P)) h γ β] at h3
    exact dirac_one hι.toIsPt.point y.2 (fun x => hM x y.2) P F h φ d₁ d₂ e₁ e₂ prec hp1 h1
      (he₁Λ _ Par.isCoef_hi) h3 (he₂Λ φ hφ)
  · have hHolderFunctions : ∀ g ∈ HolderFunctions (N := N) F h a, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K := by
      rintro g ⟨Ω, -, rfl⟩ k
      exact CritCl.algebraMap_normalClosureIntegers_mem _
    have cauchy_d : ∀ (d : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]))
        (V : (GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) → ℂ_[p]),
        (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, IsHolder F h a Ω →
          ‖((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) - V Ω‖ ≤ ε) →
        ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ g ∈ HolderFunctions (N := N) F h a,
          ‖((d n).sum fun k z => z * g k) - (d m).sum fun k z => z * g k‖ ≤ ε := by
      intro d V hd ε hε
      obtain ⟨n₀, hn⟩ := hd (ε / 2) (by positivity)
      refine ⟨n₀, fun n hn' m hm g hg => ?_⟩
      obtain ⟨Ω, hΩ, rfl⟩ := hg
      have a1 := hn n hn' Ω hΩ
      have a2 := hn m hm Ω hΩ
      have e : ((d n).sum fun k z => z * (algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ Ω) k) -
          ((d m).sum fun k z => z * (algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ Ω) k) =
          (((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) - V Ω) -
            (((d m).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) - V Ω) := by
        simp only [Function.comp_apply]
        ring
      rw [e]
      calc _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add a1 a2)
        _ = ε := by ring
    have hU₁ : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under {g | ∃ g₁ ∈ HolderFunctions (N := N) F h a, ∃ g₂ ∈ 𝔡₁,
        g = fun k : (GL (Fin N) K × GL (Fin N) K) × GL (Fin N) K => g₁ k.1 * g₂ k.2} (cU * c₁)
        fun q => (P.coef f ω q.1.1 * (nearCen N F h).indicator (P.hi ω.w) q.1.2) * P.hi ω.w q.2 := fun f ω => by
      have := under_prod hcU hc₁ (hU f ω).1 (he₁U _ (hi_mem_coefs P ω))
      simpa only [valueSideFunction] using this
    have hU₂ : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under {g | ∃ g₁ ∈ HolderFunctions (N := N) F h a, ∃ g₂ ∈ 𝔡₂,
        g = fun k : (GL (Fin N) K × GL (Fin N) K) × GL (Fin N) K => g₁ k.1 * g₂ k.2} (cU * c₂)
        fun q => (P.hi ω.w q.1.1 * (nearCen N F h).indicator (P.hi ω.w) q.1.2) * P.coef f ω q.2 := fun f ω => by
      have := under_prod hcU hc₂ (hU f ω).2 (he₂U _ ⟨f, ω, rfl⟩)
      simpa only [valueSideFunction] using this
    refine dirac_two P F h d₁ d₂ e₁ e₂ prec hp3 hHolderFunctions he₁L he₂L (mul_nonneg hcU hc₁) (mul_nonneg hcU hc₂) hU₁ hU₂ ?_ ?_
    · exact cauchy_mul _ _ _ _ (cauchy_d d₁ _ hd₁) ⟨C₁, by rintro n g ⟨Ω, hΩ, rfl⟩; exact hC₁ n Ω hΩ⟩ he₁Cau ⟨B₁, hB₁⟩
    · exact cauchy_mul _ _ _ _ (cauchy_d d₂ _ hd₂) ⟨C₂, by rintro n g ⟨Ω, hΩ, rfl⟩; exact hC₂ n Ω hΩ⟩ he₂Cau ⟨B₂, hB₂⟩
  · intro w f ω hw x _ _ φ ψ hφ hψ
    have hψ' : algebraMap _ ℂ_[p] ∘ ψ = P.hi ω.w := by rw [hψ, hw]
    have hψ₀ : algebraMap _ ℂ_[p] ∘ ψ =
        P.coef (BoundaryVector.tp K P) ⟨ω.w, 1, ω.le, (BoundaryVector.om (K := K) (N := N) 0).mem⟩ := hψ'.trans (hi_eq_coef P ω)
    have lim_of : ∀ (d : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p])) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K)
        (V : ℂ_[p]), (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ‖((d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) - V‖ ≤ ε) →
        Tendsto (fun n => (d n).sum fun k z => z * algebraMap _ ℂ_[p] (Ω k)) atTop (𝓝 V) := by
      intro d Ω V hd
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn⟩ := hd (ε / 2) (by positivity)
      exact ⟨n₀, fun n hn' => by rw [dist_eq_norm]; linarith [hn n hn']⟩
    have HΩ₁ := holds_holder P F H f ω hφ hψ'
    have HΩ₃ := holds_holder P F H (BoundaryVector.tp K P) ⟨ω.w, 1, ω.le, (BoundaryVector.om (K := K) (N := N) 0).mem⟩ hψ₀ hψ'
    have h1 := lim_of d₁ _ _ fun ε hε => (hd₁ ε hε).imp fun n₀ hn n hn' => hn n hn' _ HΩ₁
    rw [mu_integral_lift_eq_mul P F h hφ hψ' α β] at h1
    have h3 := lim_of d₂ _ _ fun ε hε => (hd₂ ε hε).imp fun n₀ hn n hn' => hn n hn' _ HΩ₃
    rw [mu_integral_lift_eq_mul P F h hψ₀ hψ' γ β] at h3
    have alg : ∀ (φ' : GL (Fin N) K → NormalClosureIntegers K) (v : GL (Fin N) K → ℂ_[p]), algebraMap _ ℂ_[p] ∘ φ' = v →
        ∀ k : GL (Fin N) K × GL (Fin N) K, algebraMap (NormalClosureIntegers K) ℂ_[p] (φ' k.1 * (nearCen N F h).indicator ψ k.2) =
          v k.1 * (nearCen N F h).indicator (P.hi ω.w) k.2 := by
      intro φ' v hv k
      rw [map_mul]
      congr 1
      · exact congrFun hv k.1
      · by_cases hk : k.2 ∈ nearCen N F h
        · simp only [Set.indicator, hk, if_true]
          exact congrFun hψ' k.2
        · simp [Set.indicator, hk]
    have h1' : Tendsto (fun n => (d₁ n).sum fun k z => z * (P.coef f ω k.1 * (nearCen N F h).indicator (P.hi ω.w) k.2))
        atTop _ := h1.congr fun n => by simp only [alg φ _ hφ]
    have h3' : Tendsto (fun n => (d₂ n).sum fun k z => z * (P.hi ω.w k.1 * (nearCen N F h).indicator (P.hi ω.w) k.2))
        atTop _ := h3.congr fun n => by simp only [alg ψ _ hψ']
    have r := dirac_three P F h ω.le (P.coef f ω) (fun _ => Overconvergence.norm_coef f ω) d₁ d₂ e₁ e₂ prec hp3 h1'
      (he₁C _ (hi_mem_coefs P ω)) h3' (he₂C _ ⟨f, ω, rfl⟩)
    rw [show P.hi ω.w = P.hi (w : ℂ_[p]) by rw [hw]] at r
    exact r

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
