import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.CommonDenominators

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PB p h)

theorem le_of_forall_le_add_eps_mul {x y K : ℝ} (hK : 0 ≤ K) (H : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hK1 : 0 < K + 1 := by linarith
  have hε : 0 < min 1 (δ / (K + 1)) := lt_min one_pos (div_pos hδ hK1)
  have h := H _ hε (min_le_left _ _)
  have h2 : min 1 (δ / (K + 1)) ≤ δ / (K + 1) := min_le_right _ _
  have : min 1 (δ / (K + 1)) * K ≤ δ := by
    calc min 1 (δ / (K + 1)) * K ≤ (δ / (K + 1)) * K := mul_le_mul_of_nonneg_right h2 hK
      _ ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ hK1]; nlinarith
  linarith

theorem levelConvergent_add {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (hg : T2 (D.r n) (D.ρ n) g) :
    T2 (D.r n) (D.ρ n) (f + g) := by
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  exact (hS _).1 (S.add_mem ((hS _).2 hf) ((hS _).2 hg))

theorem ga_add_le_max {n : ℕ} {x y : IteratedPowerSeries D.K} (hx : T2 (D.r n) (D.ρ n) x) (hy : T2 (D.r n) (D.ρ n) y) :
    D.ga n (x + y) ≤ max (D.ga n x) (D.ga n y) := by
  have := D.componentNorm_add_le_max (mem_levelRing_of_convergent D hx) (mem_levelRing_of_convergent D hy)
  rwa [(D.componentNorm_eq_and_mul (levelConvergent_add D hx hy) (mem_levelRing_of_convergent D hx)).1, (D.componentNorm_eq_and_mul hx (mem_levelRing_of_convergent D hx)).1,
    (D.componentNorm_eq_and_mul hy (mem_levelRing_of_convergent D hx)).1] at this

theorem A_of_Rn {n : ℕ} {F' : Subfield D.K} {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hfg : D.IsLevelDecomposition₂ n F' f T g) : D.A n F' f := ⟨T, g, hfg⟩

theorem levelGaussNorm_component_le_of_dense {n : ℕ} {S : Subring (IteratedPowerSeries D.K)} {P : IteratedPowerSeries D.K → Prop} {C : ℝ} (hC : 1 ≤ C)
    (hSA : ∀ f ∈ S, D.A n ⊤ f) (hlo : ∀ f ∈ S, D.gn n f ≤ C * D.sp n f)
    (hPS : ∀ g, P g → g ∈ S) (hP : ∀ g, P g → T2 (D.r n) (D.ρ n) g) (hP1 : P 1)
    (hPmul : ∀ g g', P g → P g' → P (g * g'))
    (hden : ∀ g, D.IsConvergentOverSubfield n g → ∀ ε : ℝ, 0 < ε → ∃ Q g', P Q ∧ Q ≠ 0 ∧ P g' ∧ D.ga n (Q * g - g') ≤ ε * D.ga n Q)
    (hbr : ∀ a, D.br a ∈ S) :
    ∀ f T g, D.IsLevelDecomposition₂ n D.F f T g → IsSeparatedModRadius p D.β (D.r n) T → ∀ a ∈ T, D.ga n (g a) ≤ C * D.sp n f := by
  intro f T g hfg hT a ha
  have hfA : D.A n ⊤ f := D.levelRing_mono_subfield n le_top (A_of_Rn D hfg)
  obtain ⟨SA, hSAi⟩ := D.A_ring n (F' := ⊤) le_top
  refine le_of_forall_le_add_eps_mul (K := C + 1) (by linarith) fun ε hε hε1 => ?_
  obtain ⟨Q, g', hQ, hQ0, hf'S, hf'R, hcomp, hgn⟩ := exists_approx_levelRing_common_denominator D hPS hP hP1 hPmul hden hbr hfg ε hε
  have tQ := hP _ hQ
  have hq := ga_pos_of_ne_zero D tQ hQ0
  have hga := (hfg.2 a ha).1
  have h1 : D.ga n (g' a) ≤ D.gn n (∑ a ∈ T, D.br a * g' a) := (D.componentNorm_isLUB_of_decomposition hT hf'R).1 a ha
  have h2 := hlo _ hf'S
  have hQf : D.A n ⊤ (Q * f) := (hSAi _).1 (SA.mul_mem ((hSAi _).2 (mem_levelRing_of_convergent D tQ)) ((hSAi _).2 hfA))
  have h3 : D.sp n (∑ a ∈ T, D.br a * g' a) ≤ D.ga n Q * D.sp n f + ε * D.ga n Q := by
    have := lipschitz_abs_spectralNorm_sub_le_gn_sub D hQf (hSA _ hf'S)
    rw [(D.spectralNorm_eq_and_mul tQ hfA).2] at this
    linarith [(abs_sub_le_iff.1 this).2]
  have h4 : D.ga n (Q * g a) ≤ max (D.ga n (g' a)) (D.ga n (Q * g a - g' a)) := by
    have := ga_add_le_max D (hf'R.2 a ha).1 (T2_sub D (levelConvergent_mul D tQ hga) (hf'R.2 a ha).1)
    rwa [add_sub_cancel] at this
  rw [ga_mul_eq D tQ hga] at h4
  have hsp0 := (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2
  have key : D.ga n Q * D.ga n (g a) ≤ D.ga n Q * (C * D.sp n f + ε * (C + 1)) := by
    refine h4.trans (max_le ?_ ?_)
    · have hqe : 0 ≤ D.ga n Q * ε := by positivity
      calc D.ga n (g' a) ≤ C * D.sp n (∑ a ∈ T, D.br a * g' a) := h1.trans h2
        _ ≤ C * (D.ga n Q * D.sp n f + ε * D.ga n Q) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ ≤ _ := by nlinarith
    · have hqe : 0 ≤ D.ga n Q * ε := by positivity
      have hqs : 0 ≤ D.ga n Q * (C * D.sp n f) := by positivity
      refine (hcomp a ha).trans ?_
      nlinarith
  exact le_of_mul_le_mul_left key hq

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
