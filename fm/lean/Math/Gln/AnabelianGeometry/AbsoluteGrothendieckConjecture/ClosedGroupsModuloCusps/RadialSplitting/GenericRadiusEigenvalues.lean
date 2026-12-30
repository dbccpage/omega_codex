import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.GluingToSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.TorsionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.DirectSumDecomposition

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Ch Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : (Fin h → ℤ_[p]) → CC}
  {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}

theorem e1_cl (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) :
    holomorphicClosureProperties β := by
  obtain ⟨hops, -⟩ := W71.Fn.fn_fun CC io h β hio hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  exact ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩

theorem e1_near (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) (ht : ∃ t : CC, ‖t‖ = r) (hg : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) {y : CC}
    {f : PowerSeries CC} (f0 : f ≠ 0) (h1 : IsHolomorphicOverRadius β r f) (h2 : IsHolomorphicOverRadius β r (es y * f)) :
    ∃ a, r * ‖y - β a‖ ≤ expConvergenceRadius p := by
  classical
  obtain ⟨-, -, hL, -⟩ := W71.Fn.fn_fun CC io h β hio hβ
  obtain ⟨Ξ, -, hΞ, hrep, -⟩ := (W71.Fn.fn_ind CC io h β hio hβ).2 r hr ht hg
  have hc := e1_cl hio hβ
  have om0 : 0 < expConvergenceRadius p := by
    obtain ⟨ξ, hξ, -⟩ := hΞ 0
    exact lt_of_le_of_lt (by positivity) hξ.2
  have hsub : ∀ a b, β (a - b) = β a - β b := fun a b => by rw [sub_eq_add_neg, hc.add, hc.neg, sub_eq_add_neg]
  by_contra hn
  push Not at hn
  obtain ⟨g1, e1, c1⟩ := hrep f h1
  obtain ⟨g2, e2, c2⟩ := hrep _ h2
  have sep : ∀ a b : Ξ, a ≠ b → expConvergenceRadius p < r * ‖β a - β b‖ := fun a b hab => by
    rw [← hsub]
    refine lt_of_le_of_ne (not_lt.mp fun hlt => hab (Subtype.ext ?_)) (hg _).symm
    exact (hΞ a).unique ⟨a.2, by simpa [hc.zero] using om0⟩ ⟨b.2, hlt⟩
  let Y : Ξ ⊕ Ξ → CC := Sum.elim (fun a => y + β a) fun a => β a
  let G : Ξ ⊕ Ξ → PowerSeries CC := Sum.elim (fun a => g1 a) fun a => -g2 a
  let e := (Fintype.equivFin (Ξ ⊕ Ξ)).symm
  have key := hL r _ (Y ∘ e) (G ∘ e) hr ht (fun i => by
      show Conv r (G (e i))
      rcases e i with a | a
      · exact c1 a a.2
      · simpa [G, Conv] using c2 a a.2)
    (fun i j hij => by
      have hne : e i ≠ e j := fun hh => hij (e.injective hh)
      show _ < r * ‖Y (e i) - Y (e j)‖
      revert hne
      rcases e i with a | a <;> rcases e j with b | b <;> intro hne
      · simpa [Y] using sep a b fun hh => hne (by rw [hh])
      · have := hn (b - a)
        rw [hsub] at this
        rwa [show Y (Sum.inl a) - Y (Sum.inr b) = y - (β b - β a) by simp only [Y, Sum.elim_inl, Sum.elim_inr]; ring]
      · have := hn (a - b)
        rw [hsub, ← norm_neg] at this
        rwa [show Y (Sum.inr a) - Y (Sum.inl b) = -(y - (β a - β b)) by
          simp only [Y, Sum.elim_inl, Sum.elim_inr]; ring]
      · simpa [Y] using sep a b fun hh => hne (by rw [hh]))
    (by
      show ∑ i, (fun z => es (Y z) * G z) (e i) = 0
      rw [e.sum_comp (fun z => es (Y z) * G z), Fintype.sum_sum_type]
      simp only [Y, G, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, expSeries_add₅, mul_assoc]
      rw [← Finset.mul_sum, Finset.sum_coe_sort Ξ fun a => es (β a) * g1 a,
        Finset.sum_coe_sort Ξ fun a => es (β a) * g2 a, ← e1, ← e2, add_neg_cancel])
  refine f0 (e1.trans (Finset.sum_eq_zero fun a ha => ?_))
  have := congrFun key (e.symm (Sum.inl ⟨a, ha⟩))
  simp only [Function.comp, Equiv.apply_symm_apply, G, Sum.elim_inl, Pi.zero_apply] at this
  rw [this, mul_zero]

theorem e1_eig_near (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) (ht : ∃ t : CC, ‖t‖ = r) (hg : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p)
    {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC} (hd : (Matrix.of w).det ≠ 0)
    (hw : ∀ i r', IsHolomorphicOverRadius β r (w i r') ∧ ThetaConnection T (w i) r' = (1 + C (x i) * X) * w i r') {y : CC}
    {u : Fin R → PowerSeries CC} (u0 : u ≠ 0) (hu : ∀ r', IsHolomorphicOverRadius β r (u r') ∧ ThetaConnection T u r' = (1 + C y * X) * u r') :
    ∃ i a, r * ‖y - x i - β a‖ ≤ expConvergenceRadius p := by
  obtain ⟨-, -, -, -, -, -, -, hM, -⟩ := W71.Fn.fn_fun CC io h β hio hβ
  have hc := e1_cl hio hβ
  let O := holomorphicOnRadiusSubring hc r hr
  let W : Matrix (Fin R) (Fin R) O := fun r i => ⟨w i r, (hw i r).1⟩
  have hW : O.subtype.mapMatrix W = (Matrix.of w)ᵀ := rfl
  set g := ((Matrix.of w)ᵀ).det with hg'
  have g0 : g ≠ 0 := by rwa [hg', det_transpose]
  have gh : g ∈ O := by
    rw [hg', ← hW, ← RingHom.map_det]
    exact W.det.2
  set f := ((Matrix.of w)ᵀ).adjugate *ᵥ u with hf
  have fh : ∀ i, f i ∈ O := mulVec_apply_mem_of_mem O (fun i j => by
    rw [← hW, ← RingHom.map_adjugate]
    exact (W.adjugate i j).2) fun i => (hu i).1
  have e : g • u = ∑ i, f i • w i := by
    rw [← mulVec_w, hf, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have h1 : ∑ i, (X * (derivative (R := CC) (f i) * g - f i * derivative (R := CC) g - C (y - x i) * (f i * g))) • w i = 0 := by
    funext r
    have h2 := congrFun (congrArg (ThetaConnection T) e) r
    have h3 := congrFun e r
    rw [thetaOperator_sum, thetaOperator_smul₂, (hu r).2] at h2
    simp only [Finset.sum_apply, thetaOperator_smul₂, (hw _ _).2, Pi.smul_apply, smul_eq_mul] at h2 h3
    have h4 : ∑ i, X * (derivative (R := CC) (f i) * g - f i * derivative (R := CC) g - C (y - x i) * (f i * g)) * w i r =
        g * ∑ i, (X * derivative (R := CC) (f i) * w i r + f i * ((1 + C (x i) * X) * w i r)) -
          (X * derivative (R := CC) g + g * (1 + C y * X)) * ∑ i, f i * w i r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_sub]; ring
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [h4, ← h2, ← h3]
    ring
  choose c hcc using fun i => hM (y - x i) (f i) g g0
    (sub_eq_zero.mp ((mul_eq_zero.mp (congrFun (eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd h1) i)).resolve_left X_ne_zero))
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hn
    push Not at hn
    refine u0 (smul_right_injective _ g0 ?_)
    simp only [e, smul_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [hcc i, hn i]; simp
  obtain ⟨a, ha⟩ := e1_near hio hβ hr ht hg (y := y - x i) (mul_ne_zero (by simpa using hi : C (c i) ≠ 0) g0)
    (O.mul_mem (holR_C₂ hc.zero r _) gh) (by rw [mul_left_comm, ← mul_assoc, ← hcc]; exact fh i)
  exact ⟨i, a, ha⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
