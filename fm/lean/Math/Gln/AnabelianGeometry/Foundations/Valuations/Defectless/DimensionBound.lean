import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.PoleBoundStatement
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {κ E : Type} [Field κ] [Field E] [Algebra κ E]

theorem mem_riemannRochSpace_smul_poleDivisor {s : E} {D : HDiv κ E} (hD : IsDivOf κ E s D) (k : ℕ) {h : E}
    (h1 : ∀ P : HPlace κ E, s ∈ P.1 → h ∈ P.1) (h2 : ∀ P : HPlace κ E, s ∉ P.1 → h / s ^ k ∈ P.1) :
    InL ((k : ℤ) • Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D) h := by
  intro V π hπ
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  have hsv := hD V π hπ
  by_cases hs : s ∈ V.1
  · have hle : V.1.valuation s ≤ 1 := (V.1.valuation_le_one_iff _).2 hs
    rw [hsv, ← zpow_zero (V.1.valuation π), valuation_zpow_le_zpow_iff_of_isUnif₂ hπ] at hle
    rw [max_eq_right (by omega), mul_zero, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (h1 V hs)
  · have hgt : 1 < V.1.valuation s :=
      lt_of_not_ge (fun h' => hs ((V.1.valuation_le_one_iff _).1 h'))
    have hDV : D V < 0 := by
      by_contra hc
      push Not at hc
      have : V.1.valuation π ^ D V ≤ V.1.valuation π ^ (0 : ℤ) := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).2 hc
      rw [zpow_zero, ← hsv] at this
      exact absurd hgt (not_lt.2 this)
    rw [max_eq_left (by omega)]
    have h3 := (V.1.valuation_le_one_iff _).2 (h2 V hs)
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (lt_trans zero_lt_one hgt) _)] at h3
    have : V.1.valuation π ^ (-((k : ℤ) * -D V)) = V.1.valuation s ^ k := by
      rw [hsv, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [this]; exact h3

theorem deg_smul_poleDivisor (hdeg1 : ∀ V : HPlace κ E, V.deg = 1) (D : HDiv κ E) (k : ℕ) :
    HDiv.deg ((k : ℤ) • Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D) =
      k * D.support.sum (fun V => max (-(D V)) 0) := by
  unfold HDiv.deg
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum, Finset.mul_sum, hdeg1]

end

theorem residueRiemannRochBound_holds : ResidueRiemannRochBound := by
  intro l _ Ω κ F _ _ _ _ b M i
  have hk : IsAlgClosed κ := b.ok.1.2.1
  have hF := (M.rd i).1
  have htr := transcendental_reduction_coordinate₂ M i
  have hs0 : M.red i M.t ≠ 0 := by intro h; apply htr; rw [h]; exact isAlgebraic_zero
  obtain ⟨⟨g, hg⟩, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hF
  obtain ⟨D, hD⟩ := hdiv _ hs0
  have hdp := PadicSections.G.degreeEqPoleDivisorDegree_holds κ (M.Fb i) hF _ D htr hD
  refine ⟨2 * g, fun k hk2 => ?_⟩
  set E := ((k : ℤ) • Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D : HDiv κ (M.Fb i))
    with hE
  have hsub : Submodule.span κ {h | MemResiduePoleSpace M i k h} ≤ LSp E :=
    Submodule.span_mono (fun h hh => mem_riemannRochSpace_smul_poleDivisor hD k hh.1 hh.2)
  obtain ⟨hfd, -⟩ := hg.1 E
  have hfdS : FiniteDimensional κ (Submodule.span κ {h | MemResiduePoleSpace M i k h}) :=
    Submodule.finiteDimensional_of_le hsub
  refine ⟨hfdS, ?_⟩
  have hdegE : HDiv.deg E = k * (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) : ℤ) := by
    rw [hE, deg_smul_poleDivisor hdeg1, ← hdp]
  have hf1 := one_le_residueDegree M i
  have hkz : (2 * g : ℤ) ≤ k := by exact_mod_cast hk2
  have hf1z : (1 : ℤ) ≤ Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) := by exact_mod_cast hf1
  have hRR := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) hF g hg E (by rw [hdegE]; nlinarith)
  have hmono := Submodule.finrank_mono hsub
  have hmz : (Module.finrank κ (Submodule.span κ {h | MemResiduePoleSpace M i k h}) : ℤ) ≤
      Module.finrank κ (LSp E) := by exact_mod_cast hmono
  have : (Module.finrank κ (Submodule.span κ {h | MemResiduePoleSpace M i k h}) : ℤ) ≤
      k * Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + 1 := by
    rw [hRR, hdegE] at hmz; linarith
  exact_mod_cast this

end PadicSections.G.LocalCurveModels
