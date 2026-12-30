import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.HolomorphicMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.RightTranslateSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def cont_act inv_act)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

structure VerticalLineProperties (S : Finset (Pl k)) (a b : Sys k) (ρ : ℝ) (M' : (Ad k)ˣ) (r l : ℕ) (ω ω' : (Ad k)ˣ → ℂ) (Gl : ℂ → G k n → ℂ) : Prop where
  mg : ∃ C : ℝ, ∀ z : ℂ, z.re = ρ → ∀ g, ‖Gl z g‖ ≤ C * hh g ^ r
  eqc : ∀ g₀, ∀ ε > 0, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z : ℂ, z.re = ρ → ‖Gl z g - Gl z g₀‖ ≤ ε
  inv : ∀ z : ℂ, z.re = ρ → IsInvariantRationalUnipotentFromRow n (Gl z)
  lev : ∀ z : ℂ, z.re = ρ → Lev Set.univ M' (Gl z)
  sat : ∀ z : ℂ, z.re = ρ → ∀ u ∉ S, Sat u (Gl z) (aZ a b z u)
  cen : ∀ z : ℂ, z.re = ρ → ∀ t g, Gl z (blockScalarDiagonal n t * g) = ω t * ω' t * exp (-z * l * ln t) * Gl z g

theorem line [AdeleTopologyProperties k] (hc : St_cmp) (hcos : St_cos) (ht : AdelicHeightRules k n) (hcv : ArchimedeanKernelConvolution) (hn : 0 < n) {c : k} {S : Finset (Pl k)} {a b : Sys k} {l : ℕ}
    {ω ω' : (Ad k)ˣ → ℂ} {M M' : (Ad k)ˣ} {ε₀ : ℝ} {Wf : ℂ → GL (Fin n) (EE k) → ℂ} {ρ C : ℝ} {r : ℕ} {E : ℂ → G k n → ℂ} {cc : ℂ → ℂ}
    (L : VerticalLineFamilyData c S a b l ω ω' M ε₀ Wf ρ C r E cc) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] {κ : GL (Fin n) (EE k) → ℂ}
    (kd : KDf r ν κ) {l₀ l₁ : ℕ} {μ : G k n →₀ ℂ} {U : Set (G k n)} (D : UnipotentCutoffData c S M l₀ l₁ μ M' U) (s : ℂ → ℂ) (B : ℝ)
    (hs : ∀ z : ℂ, z.re = ρ → ‖s z‖ ≤ B) : VerticalLineProperties S a b ρ M' r l ω ω' fun z g => act μ (cvE ν κ (E z)) g * s z := by
  obtain ⟨K₀, K₁, H⟩ := hcv k n r ν κ hn kd
  have H' := fun (z : ℂ) (hz : z.re = ρ) => H (E z) C (L.cont z hz) (L.le z hz)
  have lv : ∀ z : ℂ, z.re = ρ → Lev Set.univ M' (act μ (cvE ν κ (E z))) := fun z hz =>
    lev_act (hc k n) D (H' z hz).1 ((H' z hz).2.2.2.2.1 M (L.lev z hz))
  have p : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (ht.one x).1
  refine ⟨⟨|K₀ * C| * (∑ η ∈ μ.support, ‖μ η‖ * hh η ^ r) * B, fun z hz g => ?_⟩, fun g₀ ε hε => ?_, fun z hz γ g hγ => ?_,
    fun z hz y g hy => ?_, fun z hz u hu => ?_, fun z hz t g => ?_⟩
  · rw [norm_mul]
    have h1 := norm_act_le_height_pow ht μ (H' z hz).2.1 g
    calc _ ≤ |K₀ * C| * (∑ η ∈ μ.support, ‖μ η‖ * hh η ^ r) * hh g ^ r * B :=
          mul_le_mul h1 (hs z hz) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by ring
  · set T : ℝ := |K₁ * C| * (∑ η ∈ μ.support, ‖μ η‖ * hh (g₀ * η) ^ r) with hT
    have T0 : 0 ≤ T := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun η _ => mul_nonneg (norm_nonneg _) (pow_nonneg (p _) r))
    have q0 : 0 < T * |B| + 1 := by have := mul_nonneg T0 (abs_nonneg B); linarith
    set δ : ℝ := min (1 / 2) (ε / (T * |B| + 1)) with hδ
    have δ0 : 0 < δ := lt_min (by norm_num) (div_pos hε q0)
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' {y | Near Set.univ δ M' y}, ?_, fun g hg z hz => ?_⟩
    · refine (continuous_const_mul g₀⁻¹).continuousAt.preimage_mem_nhds ?_
      rw [inv_mul_cancel]
      exact (hc k n).opn δ M' δ0
    · have h1 := norm_act_mul_sub_le_of_near (hc k n) ht μ (fun y hy => (D.supp y hy).1.1) (lv z hz) (H' z hz).2.2.1 g₀ (g₀⁻¹ * g) (min_le_left _ _) hg
      rw [mul_inv_cancel_left] at h1
      rw [← sub_mul, norm_mul]
      have h2 : ‖s z‖ ≤ |B| := (hs z hz).trans (le_abs_self B)
      have h3 : T * δ * |B| ≤ ε := by
        have : δ ≤ ε / (T * |B| + 1) := min_le_right _ _
        have h4 : T * |B| * δ ≤ T * |B| * (ε / (T * |B| + 1)) := mul_le_mul_of_nonneg_left this (mul_nonneg T0 (abs_nonneg B))
        have h5 : T * |B| * (ε / (T * |B| + 1)) ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ q0]
          nlinarith [mul_nonneg T0 (abs_nonneg B)]
        nlinarith
      exact (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg T0 δ0.le)).trans h3
  · show act μ _ _ * _ = act μ _ _ * _
    rw [inv_act μ ((H' z hz).2.2.2.1 n (L.inv z hz)) γ g hγ]
  · show act μ _ _ * _ = act μ _ _ * _
    rw [lv z hz y g hy]
  · exact sat_mul hc hcos μ (fun y hy => (D.supp y hy).1.2 u (by simpa using hu)) ((H' z hz).2.2.2.2.2.1 u _ (L.sat z hz u hu)) (s z)
  · show act μ _ _ * _ = _ * (act μ _ _ * _)
    rw [cen_act μ ((H' z hz).2.2.2.2.2.2.1 t _ (L.cen z hz t)) g]; ring

def Ser (c : k) (S : Finset (Pl k)) (ak : GL (Fin m) (EE k) → ℂ) (U : Set (G k (m + 1))) (Sh : ℂ → G k (m + 1) → ℂ) (x : G k (m + 1)) (z : ℂ) : ℂ :=
  ∑' γ : RationalUnipotentCosets k m, eA c S ak U (rat γ.out) * Sh z (up m.le_succ (cO S (rat γ.out)) * x)

theorem vals [AdeleTopologyProperties k] (h4 : CutoffVectorFiniteExpansion₂) {c : k} {S : Finset (Pl k)} {a b : Sys k} {l : ℕ}
    {ω ω' : (Ad k)ˣ → ℂ} {M M' : (Ad k)ˣ} {ε ε₀ : ℝ} {Wf : ℂ → GL (Fin (m + 1)) (EE k) → ℂ} {ρ C : ℝ} {r : ℕ} {E : ℂ → G k (m + 1) → ℂ} {cc : ℂ → ℂ}
    (L : VerticalLineFamilyData c S a b l ω ω' M ε₀ Wf ρ C r E cc) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] {β κ ak}
    (c0 : c ≠ 0) (e2 : ε ≤ 1 / 2) (e0 : ε ≤ ε₀) (KD : ArchimedeanKernelData c r ε ν β κ ak) {μ : G k (m + 1) →₀ ℂ} {U : Set (G k (m + 1))}
    (CD : UnipotentCutoffData c S M 0 m μ M' U) {Sh : ℂ → G k (m + 1) → ℂ} (sh1 : ∀ z, Sh z 1 = 1) (shD : ∀ z x, IsTrivialAtInfinityAndOn S x → Sh z x ≠ 0 → Dom x)
    (shF : ∀ (z : ℂ) (Φ : G k (m + 1) → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → (∀ u ∉ S, Sat u Φ (aZ a b z u)) → ∀ y x, (∀ u ∉ S, gv u y = 1) →
      IsTrivialAtInfinityAndOn S x → co c 0 Φ (y * x) = co c 0 Φ y * Sh z x) (z : ℂ) (hz : z.re = ρ) :
    co c 0 (act μ (cvE ν κ (E z))) 1 = cc z * wI ν β Wf z ∧
      ∀ x, IsTrivialAtInfinityAndOn S x → act μ (cvE ν κ (E z)) x = cc z * wI ν β Wf z * Ser c S ak U Sh x z := by
  have F : IsFactoredAutomorphicOfLevel c S M r C (Sh z) (E z) :=
    ⟨L.cont z hz, L.le z hz, L.inv z hz, L.lev z hz, shF z (E z) (L.cont z hz) (L.inv z hz) (L.sat z hz)⟩
  have := h4 k m c S r ε ν β κ ak M μ M' U C (Sh z) (E z) c0 e2 KD CD F (sh1 z) (shD z)
  have ei : ∫ t, co c 0 (E z) (jE t) * β t ∂ν = cc z * wI ν β Wf z := by
    unfold wI
    rw [← integral_const_mul]
    congr 1; funext t
    by_cases h : β t = 0
    · simp [h]
    · rw [L.wh z hz t ((KD.sup t h).trans e0)]; ring
  rw [ei] at this
  exact this

theorem ser_fin {c : k} {S : Finset (Pl k)} {ak : GL (Fin m) (EE k) → ℂ} {U : Set (G k (m + 1))} {Sh : ℂ → G k (m + 1) → ℂ} {x : G k (m + 1)}
    (hT : {γ : RationalUnipotentCosets k m | eA c S ak U (rat γ.out) ≠ 0 ∧ Dom (up m.le_succ (cO S (rat γ.out)) * x)}.Finite)
    (shD : ∀ z x, IsTrivialAtInfinityAndOn S x → Sh z x ≠ 0 → Dom x) (hx : IsTrivialAtInfinityAndOn S x) :
    Ser c S ak U Sh x = fun z => ∑ γ ∈ hT.toFinset, eA c S ak U (rat γ.out) * Sh z (up m.le_succ (cO S (rat γ.out)) * x) := by
  funext z
  refine tsum_eq_sum fun γ hγ => ?_
  rw [Set.Finite.mem_toFinset] at hγ
  by_contra h
  exact hγ ⟨left_ne_zero_of_mul h, shD z _ (off_up S _ hx) (right_ne_zero_of_mul h)⟩

theorem ser_ent {c : k} {S : Finset (Pl k)} {ak : GL (Fin m) (EE k) → ℂ} {U : Set (G k (m + 1))} {Sh : ℂ → G k (m + 1) → ℂ} {x : G k (m + 1)}
    (hT : {γ : RationalUnipotentCosets k m | eA c S ak U (rat γ.out) ≠ 0 ∧ Dom (up m.le_succ (cO S (rat γ.out)) * x)}.Finite)
    (shD : ∀ z x, IsTrivialAtInfinityAndOn S x → Sh z x ≠ 0 → Dom x) (hx : IsTrivialAtInfinityAndOn S x)
    (shE : ∀ x, Differentiable ℂ (fun z => Sh z x) ∧ ∀ R : ℝ, ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖Sh z x‖ ≤ B) :
    Differentiable ℂ (Ser c S ak U Sh x) ∧ ∀ R : ℝ, ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖Ser c S ak U Sh x z‖ ≤ B := by
  rw [ser_fin hT shD hx]
  refine ⟨Differentiable.fun_sum fun γ _ => (shE _).1.const_mul _, fun R => ?_⟩
  choose Bf hB using fun y => (shE y).2 R
  refine ⟨∑ γ ∈ hT.toFinset, ‖eA c S ak U (rat γ.out)‖ * Bf (up m.le_succ (cO S (rat γ.out)) * x), fun z hz => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ z hz) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
