import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Biadditivity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem one_mem_lengthFiltration_of_fam {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  unfold TowerWithFamilies.LenK
  refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
  funext g
  simp [mono]

theorem affine_diff {m m' : ℕ} (s : Fin m' → ℂ) (σ : ℝ) (e : Fin m ≃ Fin m') :
    Differentiable ℂ (fun l : ℂ => ((fun b => s b - σ + l), Fin.append (-(fun b => s b - σ + l))
      ((fun b => s b - σ + l) ∘ e))) := by
  refine Differentiable.prodMk (by fun_prop) ?_
  rw [differentiable_pi]
  intro j
  refine Fin.addCases (fun b => ?_) (fun a => ?_) j
  · simp only [Fin.append_left, Pi.neg_apply]
    fun_prop
  · simp only [Fin.append_right, Function.comp]
    fun_prop


theorem sum_append1 {α M : Type} [AddCommMonoid M] {m' m : ℕ} (F : α → M) (u : Fin m' → α) (v : Fin m → α) :
    ∑ j, F (Fin.append u v j) = ∑ b, F (u b) + ∑ a, F (v a) := by
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem sum_append2 {α β M : Type} [AddCommMonoid M] {m' m : ℕ} (F : α → β → M) (u : Fin m' → α) (v : Fin m → α)
    (x : Fin m' → β) (y : Fin m → β) :
    ∑ j, F (Fin.append u v j) (Fin.append x y j) = ∑ b, F (u b) (x b) + ∑ a, F (v a) (y a) := by
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem matchedMeanEqOne_holds : MatchedMeanEqOne := by
  intro A hMO
  have hL6 := A.l6
  have hB41 := A.b41
  unfold L6 ForallTwistData at hL6
  unfold SatakeBoundAndDual ForallTwistData at hB41
  unfold ArtinGalois.BaseChangeLemmaOfInputs.MeanOne ForallTwistData at hMO
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hSet T gc hb R
  have hstar := (hB41 k k' L K hSet T gc hb).2
  obtain ⟨n₁, hn₁⟩ := hL6 k k' L K hSet T gc hb R
  obtain ⟨n₂, hn₂⟩ := hMO k k' L K hSet T gc hb R
  refine ⟨max n₁ n₂, 1, fun n hn Tw hTw i m m' π π' e he hR s σ hσ hbox => ?_⟩
  have he' : ∀ a, π' (e a) = π a := by
    have h := he
    unfold FormMatchings at h; rw [Finset.mem_filter] at h; exact h.2
  have hth : 0 < th R := by unfold th; positivity
  have hrs : ∑ b, (base T).rank (conjugateDualForm (π' b)) = ∑ b, (base T).rank (π' b) :=
    Finset.sum_congr rfl fun b _ => (hstar (π' b)).2.1
  have hrπ : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b) := sum_rank_eq_of_mem_matchings π π' e he
  have hrρ : ∑ j, (base T).rank (@Fin.append m' m (Form k) (fun b => conjugateDualForm (π' b)) π j) ≤ 2 * R := by
    rw [sum_append1 (fun ρ : Form k => (base T).rank ρ) (fun b => conjugateDualForm (π' b)) π]
    rw [hrs, hrπ]; omega
  obtain ⟨O, hO⟩ := hn₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨K₁, hK₁⟩ := hO Tw hTw 0
  have hmem : (1 : (W0 T Tw n gc).K → ℂ) ∈ (W0 T Tw n gc).LenK i (1 : ℝ) := one_mem_lengthFiltration_of_fam (W0 T Tw n gc) i
  obtain ⟨g, hg, -⟩ := hK₁ i (1 : ℝ) le_rfl (1 : (W0 T Tw n gc).K → ℂ) hmem m' (m' + m) π'
    (@Fin.append m' m (Form k) (fun b => conjugateDualForm (π' b)) π) hR hrρ
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i 1 π' (@Fin.append m' m (Form k) (fun b => conjugateDualForm (π' b)) π) G := ⟨g, hg⟩
  have hG := hex.choose_spec
  unfold ContinuedDifferenceMean
  rw [dif_pos hex]
  set ψ : ℂ → ℂ := fun l => hex.choose ((fun b => s b - σ + l), Fin.append (-(fun b => s b - σ + l))
      ((fun b => s b - σ + l) ∘ e)) with hψ
  have hval : hex.choose (s, Fin.append (-s) (s ∘ e)) = ψ σ := by
    have h1 : (fun b => s b - (σ : ℂ) + (σ : ℂ)) = s := by funext b; ring
    simp only [hψ]
    rw [h1]
  rw [hval]
  set U : Set ℂ := {l | 0 < l.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hψd : DifferentiableOn ℂ ψ U := by
    refine hG.1.comp (affine_diff s σ e).differentiableOn ?_
    intro l hl
    refine ⟨l.re, le_of_lt hl, fun a => ?_, fun j => ?_⟩
    · have := abs_le.1 (hbox a)
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      rw [abs_lt]; constructor <;> linarith
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · have := abs_le.1 (hbox b)
        simp only [Fin.append_left, Pi.neg_apply, Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        linarith
      · have := abs_le.1 (hbox (e a))
        simp only [Fin.append_right, Function.comp, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        have : 0 < l.re := hl
        linarith
  set δ : ℝ := th R / 8 - th R / 100 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hone : ∀ l : ℂ, 0 < l.re → l.re < δ → ψ l = 1 := by
    intro l hl0 hlδ
    simp only [hψ]
    rw [hG.2 _ ⟨fun a => ?_, fun j => ?_⟩]
    · rw [sum_append2 (fun (ρ : Form k) (z : ℂ) => sh ((W0 T Tw n gc).dat ρ) z) (fun b => conjugateDualForm (π' b)) π]
      simp only [Function.comp, Pi.neg_apply]
      have hc : ∑ a, sh ((W0 T Tw n gc).dat (π a)) (s (e a) - σ + l) = ∑ b, sh ((W0 T Tw n gc).dat (π' b)) (s b - σ + l) := by
        rw [← Equiv.sum_comp e (fun b => sh ((W0 T Tw n gc).dat (π' b)) (s b - σ + l))]
        exact Finset.sum_congr rfl fun a _ => by rw [he']
      rw [hc, add_sub_cancel_right]
      refine hn₂ n (le_trans (le_max_right _ _) hn) Tw hTw i m' (fun b => conjugateDualForm (π' b)) (fun b => -(s b - σ + l))
        (by rw [hrs]; exact hR) (fun b => ?_)
      have := abs_le.1 (hbox b)
      simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      linarith
    · have := abs_le.1 (hbox a)
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      rw [abs_lt]; constructor <;> linarith
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · have := abs_le.1 (hbox b)
        simp only [Fin.append_left, Pi.neg_apply, Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        linarith
      · have := abs_le.1 (hbox (e a))
        simp only [Fin.append_right, Function.comp, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        linarith
  have hψa : AnalyticOnNhd ℂ ψ U := hψd.analyticOnNhd hUo
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hψa (analyticOnNhd_const (v := (1 : ℂ)))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := ((δ / 2 : ℝ) : ℂ)) (by
      show 0 < ((δ / 2 : ℝ) : ℂ).re
      simp only [Complex.ofReal_re]; linarith) (by
      have ho : IsOpen {l : ℂ | 0 < l.re ∧ l.re < δ} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
      filter_upwards [ho.mem_nhds (show ((δ / 2 : ℝ) : ℂ) ∈ {l : ℂ | 0 < l.re ∧ l.re < δ} by
        simp only [Set.mem_setOf_eq, Complex.ofReal_re]; constructor <;> linarith)] with l hl
      exact hone l hl.1 hl.2)
  exact hEq (show (σ : ℂ) ∈ U by simp only [hU, Set.mem_setOf_eq, Complex.ofReal_re]; linarith)

end ArtinGaloisProofs.ResidueExpansionBound
