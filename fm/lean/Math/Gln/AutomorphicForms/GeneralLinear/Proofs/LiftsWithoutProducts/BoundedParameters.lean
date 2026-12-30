import Gln.AutomorphicForms.GeneralLinear.LiftsWithoutProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Shift
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.PowersOfResidueCardinality.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Pair
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a

variable {k : Type} [Field k] [NumberField k]

def Bd (S : Finset (Pl k)) (a : Sys k) : Prop := ∃ (n : ℕ) (c : ℝ), ∀ u ∉ S, (a u).card ≤ n ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ c ∧ ‖z⁻¹‖ ≤ q u ^ c

theorem Bd.left {S : Finset (Pl k)} {a b : Sys k} (h : Bd S (a + b)) : Bd S a := by
  obtain ⟨n, c, h⟩ := h
  refine ⟨n, c, fun u hu => ⟨?_, fun z hz => (h u hu).2 z (Multiset.mem_add.mpr (Or.inl hz))⟩⟩
  have := (h u hu).1
  rw [Pi.add_apply, Multiset.card_add] at this
  omega

theorem Bd.right {S : Finset (Pl k)} {a b : Sys k} (h : Bd S (a + b)) : Bd S b := by
  rw [add_comm] at h; exact h.left

theorem Bd.mono {S S' : Finset (Pl k)} {a : Sys k} (h : Bd S a) (hS : S ⊆ S') : Bd S' a := by
  obtain ⟨n, c, h⟩ := h
  exact ⟨n, c, fun u hu => h u fun h' => hu (hS h')⟩

theorem Bd.ex (hB : ArchimedeanModels.TwistedEulerProductConvergence) {S : Finset (Pl k)} {a : Sys k} (h : Bd S a) {e : Pl k → ℂ} (he : ∀ u ∉ S, ‖e u‖ = 1) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → (∃ L, LR S a e s L) ∧ ∃ L, LR S (iv a) (fun u => (e u)⁻¹) s L := by
  obtain ⟨n, c, h⟩ := h
  refine ⟨c + 1, fun s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hB k S a e n c s.re (fun u hu => ⟨(h u hu).1, he u hu, fun z hz => ((h u hu).2 z hz).1⟩) hs
    obtain ⟨L, hL, -⟩ := hC s rfl
    exact ⟨L, hL⟩
  · obtain ⟨C, hC⟩ := hB k S (iv a) (fun u => (e u)⁻¹) n c s.re (fun u hu => ⟨by simpa [iv] using (h u hu).1, by simp [he u hu], fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      exact ((h u hu).2 w hw).2⟩) hs
    obtain ⟨L, hL, -⟩ := hC s rfl
    exact ⟨L, hL⟩

theorem LR_add {S : Finset (Pl k)} {a b : Sys k} {e : Pl k → ℂ} {s L₁ L₂ L : ℂ} (h1 : LR S a e s L₁) (h2 : LR S b e s L₂) (h : LR S (a + b) e s L) : L = L₁ * L₂ := by
  refine HasProd.unique h ?_
  convert HasProd.mul h1 h2 using 2 with u
  simp [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add, mul_comm]

theorem inverseSystem_add (a b : Sys k) : iv (a + b) = iv a + iv b := by
  funext u; simp [iv]

theorem LR_zero {S : Finset (Pl k)} {e : Pl k → ℂ} {s L : ℂ} (h : LR S 0 e s L) : L = 1 := by
  refine HasProd.unique h ?_
  simp [eulerFactorPolynomial]

theorem Ev_zero (v : Pl k) (S : Finset (Pl k)) (e : Pl k → ℂ) (ζ : ℂ) : EntireGlobalIntegrals v S 0 e ζ 1 1 1 1 1 1 1 1 1 1 0 := by
  refine ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _, one_ne_zero,
    1, 1, 1, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, fun s _ L L' h h' => ?_⟩
  have e0 : iv (0 : Sys k) = 0 := by funext u; simp [iv]
  rw [e0] at h'
  rw [LR_zero h, LR_zero h']
  simp

theorem Ev_add (hB : ArchimedeanModels.TwistedEulerProductConvergence) {v : Pl k} {S : Finset (Pl k)} {a b : Sys k} {e : Pl k → ℂ} {ζ : ℂ} {Γ Γ' bR bL E₁ E₂ E₃ op j j' Δ Δ' cR cL F₁ F₂ F₃ oq i i' : ℂ → ℂ} {σ τ : ℝ}
    (hb : Bd S (a + b)) (he : ∀ u ∉ S, ‖e u‖ = 1) (h1 : EntireGlobalIntegrals v S a e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ) (h2 : EntireGlobalIntegrals v S b e ζ Δ Δ' cR cL F₁ F₂ F₃ oq i i' τ) :
    ∃ σ', EntireGlobalIntegrals v S (a + b) e ζ (Γ * Δ) (Γ' * Δ') (bR * cR) (bL * cL) (E₁ * F₁) (E₂ * F₂) (E₃ * F₃) (op * oq) (j * i) (j' * i') σ' := by
  obtain ⟨σa, ha⟩ := hb.left.ex hB he
  obtain ⟨σb, hb'⟩ := hb.right.ex hB he
  obtain ⟨d1, d2, d3, d4, d5, d6, n0, C₁, C₂, C₃, C₄, C₅, C₆, n1, n2, n3, n4, n5, n6, h1⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, m0, D₁, D₂, D₃, D₄, D₅, D₆, m1, m2, m3, m4, m5, m6, h2⟩ := h2
  refine ⟨max (max σ τ) (max σa σb), d1.mul f1, d2.mul f2, d3.mul f3, d4.mul f4, d5.mul f5, d6.mul f6, GodementJacquetShift.mul_ne d4 f4 n0 m0,
    C₁ * D₁, C₂ * D₂, C₃ * D₃, C₄ * D₄, C₅ * D₅, C₆ * D₆, mul_ne_zero n1 m1, mul_ne_zero n2 m2, mul_ne_zero n3 m3, mul_ne_zero n4 m4, mul_ne_zero n5 m5, mul_ne_zero n6 m6,
    fun s hs L L' hL hL' => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨⟨L₁, p1⟩, L₁', p1'⟩ := ha s hs.2.1
  obtain ⟨⟨L₂, p2⟩, L₂', p2'⟩ := hb' s hs.2.2
  rw [inverseSystem_add] at hL'
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 s hs.1.1 _ _ p1 p1'
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2 s hs.1.2 _ _ p2 p2'
  rw [LR_add p1 p2 hL, LR_add p1' p2' hL']
  simp only [Pi.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a1, b1]; ring
  · rw [a2, b2]; ring
  · rw [a3, b3]; ring
  · rw [a4, b4]; ring
  · rw [a5, b5]; ring
  · rw [a6, b6]; ring

theorem norm_twistValue_eq_one {v : Pl k} {S T : Finset (Pl k)} {N : ℕ} {χ : (Ad k)ˣ →* ℂ} {e : Pl k → ℂ} {ζ : ℂ} (h : IsTwistingIdeleClassCharacter v S T N χ e ζ) : ∀ u ∉ S ∪ T, ‖e u‖ = 1 := by
  intro u hu
  obtain ⟨ϖ, hϖ⟩ := GammaFactorMultiplicativity.unif u
  have := h.un u hu ϖ 1 hϖ
  rw [zpow_one] at this
  rw [← this]; exact h.ch.abs _

theorem Bd_of_isobaric_Sat (hz : ArchimedeanConverse.SatakeParameterCrudeBound) {S : Finset (Pl k)} {a : Sys k} {Y : RealIsobaricSum k} (h : ∀ u ∉ S, Y.HasIsobaricSatakeParameters u (a u)) : Bd S a := by
  choose c hc using hz
  refine ⟨∑ i, (Y.f i).n, ∑ i, (|c (Y.f i).n| + |Y.x i|), fun u hu => ?_⟩
  obtain ⟨b, hb, e⟩ := h u hu
  have hq := GammaFactorMultiplicativity.q_gt u
  have hq0 : 0 < q u := by linarith
  rw [e]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Multiset.card_sum]
    exact Finset.sum_le_sum fun i _ => by rw [Multiset.card_map, (hb i).1]
  · obtain ⟨i, -, hz⟩ := Multiset.mem_sum.mp hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨h1, h2⟩ := hc _ k (Y.f i) u (b i) rfl (hb i) w hw
    have hle : |c (Y.f i).n| + |Y.x i| ≤ ∑ i, (|c (Y.f i).n| + |Y.x i|) :=
      Finset.single_le_sum (f := fun i => |c (Y.f i).n| + |Y.x i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have a1 := le_abs_self (c (Y.f i).n)
    have a2 := le_abs_self (Y.x i)
    have a3 := neg_le_abs (Y.x i)
    have hn : ‖((q u ^ (-Y.x i) : ℝ) : ℂ)‖ = q u ^ (-Y.x i) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 _).le]
    constructor
    · rw [norm_mul, hn]
      calc _ ≤ q u ^ c (Y.f i).n * q u ^ (-Y.x i) := by gcongr
        _ = q u ^ (c (Y.f i).n + -Y.x i) := (Real.rpow_add hq0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    · rw [mul_inv, norm_mul, norm_inv ((q u ^ (-Y.x i) : ℝ) : ℂ), hn, Real.rpow_neg hq0.le, inv_inv]
      calc _ ≤ q u ^ c (Y.f i).n * q u ^ (Y.x i) := by gcongr
        _ = q u ^ (c (Y.f i).n + Y.x i) := (Real.rpow_add hq0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a
