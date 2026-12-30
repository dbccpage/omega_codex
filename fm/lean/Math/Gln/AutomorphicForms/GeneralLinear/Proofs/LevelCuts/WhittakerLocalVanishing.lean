import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.CompactModuloUnipotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerLocalVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cv act_convolution whittakerType_act lev_le cS_spec)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem localY (B : St_base) (hf : ConverseTheoremPreliminaries.St_f1) (hiw : SymmetricFunctions.LocalIwasawaDecomposition₃) (hjq : WhittakerDiagonalLocalInvariance) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M M₁ : (Ad k)ˣ}
    {X : Subgroup (G k m)} {χ : G k m → ℂ} (mx : LevelCuts.CompactMultiplicativeCharacter S M X χ M₁) (μ : G k (m + 1) →₀ ℂ) {Λ : G k (m + 1) → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (hL : Lev S M Λ)
    (hΦ : ∀ x ∈ X, ∀ g, act μ Λ (g * uh x) = χ x * act μ Λ g) :
    ∃ C : Set (GL (Fin m) (u.adicCompletion k)), IsCompact C ∧ ∀ h : G k m, act μ Λ (TT h) ≠ 0 → ∃ y j, Uni y ∧ j ∈ C ∧ gv u h = y * j := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserExistence.unif_ex u
  obtain ⟨r0, r1⟩ := unif_norm (B.bas k) u ϖ hϖ
  choose x c hx using fun (i : ℕ) (h : 0 < i ∧ i ≤ m) => mx.par u hu i h.1 h.2
  have hpM : 0 < ‖pv u M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv u)).ne_zero
  obtain ⟨f, hfd⟩ : ∃ f : ℕ → ℝ, f = fun j => if h : 0 < j ∧ j ≤ m then ‖(x j h).val - 1‖ else min ‖ϖ.val‖ ‖pv u M.val‖ := ⟨_, rfl⟩
  have f1 : ∀ j, f j < 1 ∧ f j ≤ ‖pv u M.val‖ := by
    intro j
    rw [hfd]
    by_cases h : 0 < j ∧ j ≤ m
    · simp only [dif_pos h]; exact ⟨(hx j h).2.2.1, (hx j h).2.1⟩
    · simp only [dif_neg h]; exact ⟨lt_of_le_of_lt (min_le_left _ _) r1, min_le_right _ _⟩
  have f0 : 0 < f 0 := by rw [hfd]; simp only [dif_neg (show ¬ (0 < 0 ∧ 0 ≤ m) by omega)]; exact lt_min r0 hpM
  have ne0 : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = (Finset.range (m + 1)).sup' ne0 f := ⟨_, rfl⟩
  have e0 : 0 < ε₀ := by rw [hε₀]; exact lt_of_lt_of_le f0 (Finset.le_sup' f (by simp))
  have e1 : ε₀ < 1 := by rw [hε₀, Finset.sup'_lt_iff]; exact fun j _ => (f1 j).1
  have e2 : ε₀ ≤ ‖pv u M.val‖ := by rw [hε₀]; exact Finset.sup'_le _ _ fun j _ => (f1 j).2
  have e3 : ∀ j (h : 0 < j ∧ j ≤ m), ‖(x j h).val - 1‖ ≤ ε₀ := by
    intro j h
    have : f j = ‖(x j h).val - 1‖ := by rw [hfd]; simp only [dif_pos h]
    rw [← this, hε₀]
    exact Finset.le_sup' f (Finset.mem_range.2 (by omega))
  obtain ⟨C, hC1, hC2⟩ := cptC hf u μ
  obtain ⟨ε, p0, hJ⟩ := hjq k u (m + 1) 1 ε₀ C e0 e1 hC1
  obtain ⟨R, R0, hR⟩ := keyB B hf hu ε₀ e0 e1 e2 μ
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max 1 (max R ε⁻¹) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact le_max_left _ _
  have E2 : R ≤ E := by rw [hE]; exact (le_max_left _ _).trans (le_max_right _ _)
  have E3 : ε⁻¹ ≤ E := by rw [hE]; exact (le_max_right _ _).trans (le_max_right _ _)
  have D0 : 0 < E ^ m := pow_pos (by linarith) m
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 D0) r1
  obtain ⟨Cu, c1, c2⟩ := exists_isCompact_diagonal_zpow_mul (m := m) hf u ϖ N
  refine ⟨Cu, c1, fun h ne => ?_⟩
  obtain ⟨l, y, κ, hy, hκ, hh⟩ := (hiw k u m ϖ hϖ (gv u h)).exists
  refine ⟨y, dg (fun j => ϖ ^ l j) * κ, hy, c2 l ?_ κ hκ, by rw [hh, mul_assoc]⟩
  have pos : ∀ a, 0 < ‖(tp (fun j => ϖ ^ l j) a).val‖ := fun a => norm_pos_iff.2 (Units.ne_zero _)
  have ch := chain (fun a => ‖(tp (fun j => ϖ ^ l j) a).val‖) E E1 (by show ‖(tp (fun j => ϖ ^ l j) 0).val‖ = 1; rw [tp0 _ rfl]; simp) (by
    intro a ha
    constructor
    · have h1 := hR Λ hT hL h y _ κ hy hκ hh ne a ha
      unfold rt at h1
      rw [dif_pos ha, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (pos _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right E2 (pos _).le)
    · by_contra hcon
      push Not at hcon
      have hj : 0 < m - a.val ∧ m - a.val ≤ m := by omega
      refine ne (keyA B hu hT hL ε₀ e2 e1 μ C hC2 ε hJ X χ hΦ (a.val + 1) (m - a.val) (by omega) hj.1 (by omega) (x _ hj) (c _ hj) (hx _ hj).1 (e3 _ hj) (hx _ hj).2.2.2
        h y _ κ hy hκ hh ?_)
      intro a' b' ha' hb'
      have q1 : a' = a := Fin.ext (by omega)
      have q2 : b' = ⟨a.val + 1, ha⟩ := Fin.ext hb'
      rw [q1, q2]
      have q3 : ε⁻¹ * ‖(tp (fun j => ϖ ^ l j) a).val‖ ≤ E * ‖(tp (fun j => ϖ ^ l j) a).val‖ := mul_le_mul_of_nonneg_right E3 (pos _).le
      have q4 := lt_of_le_of_lt q3 hcon
      rw [inv_mul_lt_iff₀ p0] at q4
      exact q4.le)
  intro j
  have hj := j.isLt
  have ha : (⟨m - j.val, by omega⟩ : Fin (m + 1)).val ≠ 0 := by show m - j.val ≠ 0; omega
  have cj := ch ⟨m - j.val, by omega⟩
  have ej : ‖(tp (fun j => ϖ ^ l j) ⟨m - j.val, by omega⟩).val‖ = (‖ϖ.val‖ ^ l j)⁻¹ := by
    rw [tp1 _ ha]
    have : (⟨m - (⟨m - j.val, by omega⟩ : Fin (m + 1)).val, by omega⟩ : Fin m) = j := Fin.ext (by show m - (m - j.val) = j.val; omega)
    rw [this, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow]
  simp only [ej] at cj
  exact neg_le_and_le_of_zpow_inv_bounds _ _ r0 r1 N hN D0 (l j) cj.1 cj.2

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → WhittakerDiagonalLocalInvariance → LevelCuts.St_muW := by
  intro B hf hiw hjq k _ _ _ _ m S M X χ M₁ μc M' U μX hu mx cut mean Λ hT hL
  have hc := B.cmp k m
  have hΦ : ∀ x ∈ X, ∀ g, act (cv μX μc) Λ (g * uh x) = χ x * act (cv μX μc) Λ g := by
    rw [act_convolution]
    exact mean.2.2 _ (cut.2.2.2.2 Λ (lev_le mx.md.2 hL)).1
  have PT : IsPartialWhittakerType 1 S 0 (act (cv μX μc) Λ) := whittakerType_act hT _
  have e : (fun h => act μX (act μc Λ) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) = fun h => act (cv μX μc) Λ (TT (EisensteinSums.cS S h)) := by rw [act_convolution]; rfl
  rw [e]
  refine ⟨fun g h hgh => by rw [cS_eq hc S hgh], fun y g hy hS => ?_, ⟨M₁, mx.md.1, fun y g hy => ?_⟩, ?_⟩
  · show act (cv μX μc) Λ (TT (EisensteinSums.cS S (y * g))) = _ * act (cv μX μc) Λ (TT (EisensteinSums.cS S g))
    rw [cS_l hc S hS, TT_l, PT _ _ (((B.mat (Ad k) (m + 1)).z0 _).2.1.1 (rho_uni B.mat y hy).1) (on_rho B.mat hS), (rho_uni B.mat y hy).2]
    congr 2
    simp
  · show act (cv μX μc) Λ (TT (EisensteinSums.cS S (g * y))) = act (cv μX μc) Λ (TT (EisensteinSums.cS S g))
    rw [cS_r hc S ⟨infinite_component_eq_one_of_near_zero hy, hy.2.1⟩, TT_mul, hΦ _ (mx.lev _ (near_transposeInverse B hy)).1, (mx.lev _ (near_transposeInverse B hy)).2, one_mul]
  · have loc : ∀ v : Pl k, ∃ C : Set (GL (Fin m) (v.adicCompletion k)), v ∈ S → IsCompact C ∧ ∀ h : G k m, act (cv μX μc) Λ (TT h) ≠ 0 → ∃ y j, Uni y ∧ j ∈ C ∧ gv v h = y * j := by
      intro v
      by_cases hv : v ∈ S
      · obtain ⟨C, h1, h2⟩ := localY B hf hiw hjq hv mx (cv μX μc) hT hL hΦ
        exact ⟨C, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hv⟩
    choose Cv hCv using loc
    obtain ⟨C, c1, c2⟩ := asm B S Cv fun v hv => (hCv v hv).1
    refine ⟨C, c1, fun g hg => c2 g fun v hv => ?_⟩
    obtain ⟨y, j, a1, a2, a3⟩ := (hCv v hv).2 _ hg
    rw [(cS_spec hc S g).2, if_pos hv] at a3
    exact ⟨y, j, a1, a2, a3⟩

end GeneralLinearForms.Proofs₂.WhittakerLocalVanishing
