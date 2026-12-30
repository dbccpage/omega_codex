import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaQuotients
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth

open Complex Matrix NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem analyticOnNhd_theta_zero_characteristic (h : Φ.Fam l) (z : Φ.T) (i : Φ.ι) :
    AnalyticOnNhd ℂ (fun x : Fl g => Φ.Ψ i x z 0) Set.univ := by
  intro x _
  exact AnalyticAt.comp (f := fun y : Fl g => ((z.1, y, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (x := x)
    (analyticOnNhd_theta_jointly h i _ ⟨z.2, trivial⟩) (AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_id analyticAt_const))

theorem analyticOnNhd_partialDeriv_theta_characteristic (h : Φ.Fam l) (z : Φ.T) (i : Φ.ι) (k : Fin g) :
    AnalyticOnNhd ℂ (fun x : Fl g => pd k (Φ.Ψ i x z) 0) Set.univ := by
  intro x _
  have han := analyticOnNhd_theta_jointly h i
  have hmem : ∀ y : Fl g, ((z.1, y, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)) ∈
      Φ.T ×ˢ (Set.univ : Set (Fl g × (Fin g → ℂ))) := fun _ => ⟨z.2, trivial⟩
  have hin : AnalyticAt ℂ (fun y : Fl g => ((z.1, y, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) x :=
    AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_id analyticAt_const)
  have hD := AnalyticAt.comp (f := fun y : Fl g => ((z.1, y, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
    (x := x) (AnalyticOnNhd.fderiv han _ (hmem x)) hin
  have hE := AnalyticAt.comp (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ
    (((0 : Fin n → ℂ), (0 : Fl g), (Pi.single k 1 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) _) hD
  refine AnalyticAt.congr hE (Filter.Eventually.of_forall fun y => ?_)
  have hG := AnalyticAt.differentiableAt (han _ (hmem y))
  have hc : HasFDerivAt (fun b : Fin g → ℂ => ((z.1, y, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
      ((0 : (Fin g → ℂ) →L[ℂ] (Fin n → ℂ)).prod
        ((0 : (Fin g → ℂ) →L[ℂ] Fl g).prod (ContinuousLinearMap.id ℂ _))) 0 :=
    HasFDerivAt.prodMk (hasFDerivAt_const _ _) (HasFDerivAt.prodMk (hasFDerivAt_const _ _) (hasFDerivAt_id _))
  have hcomp := HasFDerivAt.fderiv (HasFDerivAt.comp (0 : Fin g → ℂ) (DifferentiableAt.hasFDerivAt hG) hc)
  simp only [pd]
  rw [show Φ.Ψ i y z.1 = (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) ∘
    (fun b : Fin g → ℂ => ((z.1, y, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) from rfl, hcomp]
  simp

theorem analyticOnNhd_thetaForm_characteristic (h : Φ.Fam l) (z : Φ.T) (A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ) :
    AnalyticOnNhd ℂ (fun x : Fl g => form Φ A x z) Set.univ := by
  unfold form
  refine analyticOnNhd_aeval_int_mvPolynomial _ (fun j => ?_) A
  cases j with
  | inl i => exact analyticOnNhd_theta_zero_characteristic h z i
  | inr k => exact analyticOnNhd_partialDeriv_theta_characteristic h z Φ.o k

theorem eight_smul_torsionPoint_eq_rationalPoint (N : ℕ) (x : Fin (g + g) → ZMod N) :
    (8 : ℂ) • rc (pt N x) = rq N (8 • fun i => ((x i).val : ℤ)) := by
  funext i
  simp only [rc, pt, rq, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem few_torsion_zeros_of_analytic (F : Fl g → ℂ) (hF : AnalyticOnNhd ℂ F Set.univ) (h0 : ∃ x, F x ≠ 0) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (Set.ncard {x : Fin (g + g) → ZMod N |
      F (rq N (8 • fun i => ((x i).val : ℤ))) = 0} : ℝ) ≤ ε * N ^ (g + g) := by
  have hG : AnalyticOnNhd ℂ (fun x : Fin (g + g) → ℂ => F ((8 : ℂ) • x)) Set.univ := by
    intro x _
    have hs : AnalyticAt ℂ (fun v : Fin (g + g) → ℂ => (8 : ℂ) • v) x := by fun_prop
    exact (hF _ trivial).comp hs
  have hG0 : (fun x : Fin (g + g) → ℂ => F ((8 : ℂ) • x)) ≠ 0 := by
    obtain ⟨x, hx⟩ := h0
    intro hc
    apply hx
    have := congrFun hc ((8 : ℂ)⁻¹ • x)
    simpa [smul_smul] using this
  obtain ⟨η, hη, hN⟩ := mostTorsionFarFromZeros_holds (g + g) _ hG hG0 ε e
  filter_upwards [hN, Filter.eventually_ge_atTop 1] with N hN h1
  haveI : NeZero N := ⟨by omega⟩
  have hsub : {x : Fin (g + g) → ZMod N | F (rq N (8 • fun i => ((x i).val : ℤ))) = 0} ⊆
      {m : Fin (g + g) → ZMod N | ‖(fun x : Fin (g + g) → ℂ => F ((8 : ℂ) • x)) (rc (pt N m))‖ < η} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [eight_smul_torsionPoint_eq_rationalPoint, hx, norm_zero]
    exact hη
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact le_trans (by exact_mod_cast this) hN

theorem few_bad_torsion_points (h : Φ.Fam l) {Z : Set Φ.T} (G : Gens Φ K Z) {z : Φ.T} (hz : z ∈ Z) (ε : ℝ) (e : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    (Set.ncard {x : Fin (g + g) → ZMod N | Φ.Y N (fun i => (x i).val) Φ.o z = 0 ∨ ∃ s, G.fn s (rq N (8 • fun i => ((x i).val : ℤ))) z = 0} : ℝ) ≤ ε * N ^ (g + g) := by
  classical
  obtain ⟨χ, -, hs⟩ := h.signs
  let F : Option (Option (Fin G.κ)) → Fl g → ℂ := fun j => match j with
    | none => fun x => Φ.Ψ Φ.o x z 0
    | some k => fun x => form Φ (G.A k) x z
  have hF : ∀ j, AnalyticOnNhd ℂ (F j) Set.univ := by
    intro j
    cases j with
    | none => exact analyticOnNhd_theta_zero_characteristic h z Φ.o
    | some k => exact analyticOnNhd_thetaForm_characteristic h z (G.A k)
  have h0 : ∀ j, ∃ x, F j x ≠ 0 := by
    intro j
    cases j with
    | none => exact (hs z z.2).1
    | some k => exact G.ne k z hz
  have hc : (0 : ℝ) < ε / (G.κ + 2) := div_pos e (by positivity)
  have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ j, (Set.ncard {x : Fin (g + g) → ZMod N |
      F j (rq N (8 • fun i => ((x i).val : ℤ))) = 0} : ℝ) ≤ ε / (G.κ + 2) * N ^ (g + g) :=
    Filter.eventually_all.2 fun j => few_torsion_zeros_of_analytic (F j) (hF j) (h0 j) _ hc
  filter_upwards [hall, Filter.eventually_ge_atTop 1] with N hN h1
  haveI : NeZero N := ⟨by omega⟩
  have hsub : {x : Fin (g + g) → ZMod N | Φ.Y N (fun i => (x i).val) Φ.o z = 0 ∨
      ∃ s, G.fn s (rq N (8 • fun i => ((x i).val : ℤ))) z = 0} ⊆
      ⋃ j, {x : Fin (g + g) → ZMod N | F j (rq N (8 • fun i => ((x i).val : ℤ))) = 0} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_iUnion] at hx ⊢
    rcases hx with hx | ⟨s, hx⟩
    · exact ⟨none, hx⟩
    · rw [G.fn_eq, div_eq_zero_iff] at hx
      rcases hx with hx | hx
      · exact ⟨some (some s), hx⟩
      · exact ⟨some none, hx⟩
  have h2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
  have hk : (G.κ : ℝ) + 2 ≠ 0 := by positivity
  calc (Set.ncard _ : ℝ) ≤ ∑ j, (Set.ncard {x : Fin (g + g) → ZMod N |
        F j (rq N (8 • fun i => ((x i).val : ℤ))) = 0} : ℝ) := by exact_mod_cast h2
    _ ≤ ∑ _j : Option (Option (Fin G.κ)), ε / (G.κ + 2) * N ^ (g + g) := Finset.sum_le_sum fun j _ => hN j
    _ = ε * N ^ (g + g) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [show (G.κ : ℝ) + 1 + 1 = G.κ + 2 by ring]
      field_simp

end MumfordTateTateForms.LU
