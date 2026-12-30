import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CotangentThomChernForm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open scoped ComplexConjugate
open ExteriorAlgebra (ι)

variable {n : ℕ} (e : Bool) {x : Point n} {u : Fin n → Coef n}

def IsHol (u : Fin n → Coef n) : Prop := ∀ i, ∀ x ∈ dom n, ∀ a, wirtingerDeriv true (u i) x (dir a) = 0

theorem wirtinger_pC_dir (hx : x ∈ dom n) (i a) : wirtingerDeriv e (pC i) x (dir a) = if e then 0 else (dir a).2.1 i :=
  wirtinger_of_affine_on_line ((pC i).smooth.diff hx) (by simp) e

theorem wirtinger_betaC_dir (hx : x ∈ dom n) (i a) : wirtingerDeriv e (βC i) x (dir a) = if e then 0 else ∑ k, (dir a).2.2 k * invEntryCoef k i x :=
  wirtinger_of_affine_on_line ((βC i).smooth.diff hx) (by cases a <;> simp [βC, dir, add_mul, sum_add_distrib, mul_sum, mul_assoc]) e

theorem isHol_graph_coefficient : IsHol (pC (n := n)) := fun i _ hx => wirtinger_pC_dir true hx i
theorem isHol_βC : IsHol (βC (n := n)) := fun i _ hx => wirtinger_betaC_dir true hx i
theorem wirtinger_bar (h : Coef n) (e' v) : wirtingerDeriv e (h.bar e') x v = tw e' (wirtingerDeriv (e != e') h x v) := wirtinger_tw h e e' v

theorem differential_coef_sum (u : Fin n → Coef n) : dm e (∑ i, u i) = ∑ i, dm e (u i) := by simp [dm, mul_sum, sum_mul]

theorem anticommutator_del_differential (h : Coef n) : ac (del e) (dm e h) = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • ac_del_dm e e h

namespace IsHol

variable (h : IsHol u)
include h

theorem dm_bar_eq_zero {e e'} (d : e ≠ e') (i) : dm e ((u i).bar e') = 0 :=
  FormOperator.ext fun W x hx => by simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, bne_iff_ne.2 d, h i x hx]

theorem closed (e' i) : ac (del e) (dm e' ((u i).bar e')) = 0 := by
  rcases eq_or_ne e e' with rfl | d
  · exact anticommutator_del_differential ..
  · rw [ac_del_dm, h.dm_bar_eq_zero d]; simp [ac]

theorem dm_sqC : dm e (sqC u) = ∑ i, mul ((u i).bar !e) * dm e ((u i).bar e) := by
  cases e <;> simp [sqC, differential_coef_sum, wedgeDifferential_mul, h.dm_bar_eq_zero]

theorem contact {v : Fin n → Coef n} (e' e'') :
    ac (del e) (∑ i, mul ((v i).bar e'') * dm e' ((u i).bar e')) = ∑ i, dm e ((v i).bar e'') * dm e' ((u i).bar e') := by
  have := ac_sum (fun _ : Unit => (del e : FormOperator n)) fun i => mul ((v i).bar e'') * dm e' ((u i).bar e')
  simpa [ac_times, h.closed] using this

theorem ddc_mul_sqC : ddc (mul (sqC u)) = ∑ i, dm false ((u i).bar false) * dm true ((u i).bar true) := by
  rw [ddc_mul_eq_anticommutator, h.dm_sqC, h.contact]; rfl

end IsHol

def symp : FormOperator n := ∑ i, dm e ((βC i).bar e) * dm e ((pC i).bar e)

theorem ddc_bott : let t : Coef n := sqC βC * sqC pC; ddc (bott βC) =
    mul (smoothLogCoef 2) * (ddc (mul t) * (contact false βC * contact true βC) - symp false * (dm true t * contact true βC) -
      dm false t * contact false βC * symp true) - mul (smoothLogCoef 1) * (symp false * symp true) -
    mul (smoothLogCoef 3) * (dm false t * contact false βC * (dm true t * contact true βC)) := by
  intro t
  have a (e e') : ac (del e) (contact e' βC : FormOperator n) = if e = e' then symp e else 0 := by
    rw [contact, isHol_graph_coefficient.contact]; split_ifs with h <;> simp [symp, isHol_βC.dm_bar_eq_zero, h]
  have b (e k) (W : Forms n) : del e (mul (smoothLogCoef k) W) = mul (smoothLogCoef (k + 1)) (dm e t W) + mul (smoothLogCoef k) (del e W) :=
    sub_eq_iff_eq_add.1 (LinearMap.congr_fun (differential_smoothLogCoef e k) W)
  have c (W : Forms n) : dm true t (contact false βC W) = -contact false βC (dm true t W) := by
    simpa using LinearMap.congr_fun ((isForm_one_wedgeDifferential true t).swap (isForm_contact false βC)) W
  have d (W : Forms n) : dm true t (symp false W) = symp false (dm true t W) := by
    have : IsForm 2 (symp false : FormOperator n) := .sum fun _ => (isForm_one_wedgeDifferential ..).mul (isForm_one_wedgeDifferential ..)
    simpa using LinearMap.congr_fun ((isForm_one_wedgeDifferential true t).swap this) W
  have s (W : Forms n) : del false (symp true W) = symp true (del false W) := by
    rw [← show _ = symp true from a true true]
    simp [ac, ac_apply (a false true), ac_apply (ac_del_del false true)]
  refine LinearMap.ext fun W => ?_
  conv_lhs => simp [ddc, ac, bott]
  simp [b, ac_apply (a _ _), ac_apply (ddc_mul_eq_anticommutator t).symm]
  simp only [c, d, s, map_neg]; abel

theorem value_thom [NeZero n] (hx : x ∈ dom n) (y : yAt x = 0) (l : 1 < rho x) (W : Forms n) : value x (thom W) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨E, _, _, F, w, hw, hF⟩ : ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℂ E) (F : E →ₐ[ℂ] ExteriorAlgebra ℂ (Cov x))
    (w : Cov x →ₗ[ℂ] Cov x →ₗ[ℂ] E), IsWedge w ∧ ∀ u v, F (w u v) = ι ℂ u * ι ℂ v :=
    ⟨Subalgebra.center ℂ (ExteriorAlgebra ℂ (Cov x)), inferInstance, inferInstance, Subalgebra.val _, _, isWedge_pair _, fun _ _ => rfl⟩
  have two {A B u v} (a : Takes x A (ι ℂ u)) (b : Takes x B (ι ℂ v)) : Takes x (A * B) (F (w u v)) := hF u v ▸ a.mul b
  let G (u : Fin (m + 1) → Coef (m + 1)) (e i) := grad e ((u i).bar e) x
  have one (u v : Fin (m + 1) → Coef (m + 1)) (e e') :
      Takes x (∑ i, mul ((v i).bar e') * dm e ((u i).bar e)) (ι ℂ (∑ i, tw e' (v i x) • G u e i)) := by
    simp only [map_sum, map_smul]; exact .sum fun i => (takes_wedgeDifferential_grad _ _ _).times ((v i).bar e')
  have sum (u v e e') : Takes x (∑ i, dm e ((u i : Coef _).bar e) * dm e' ((v i : Coef _).bar e')) (F (∑ i, w (G u e i) (G v e' i))) := by
    rw [map_sum]; exact .sum fun i => two (takes_wedgeDifferential_grad _ _ _) (takes_wedgeDifferential_grad _ _ _)
  obtain ⟨A, hA⟩ : ∃ A : (Fin (m + 1) → Coef (m + 1)) → Bool → Cov x, ∀ u e, ∑ i, tw (!e) (u i x) • G u e i = A u e := ⟨_, fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Bool → Cov x, ∀ e, ∑ i, tw e (βC i x) • G pC e i = θ e := ⟨_, fun _ => rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : _ → _ → Bool → Bool → E,
    ∀ u v e e', ∑ i, w (G u e i) (G v e' i) = O u v e e' := ⟨_, fun _ _ _ _ => rfl⟩
  simp only [hO] at sum
  have tA {u} (h : IsHol u) (e) : Takes x (dm e (sqC u)) (ι ℂ (A u e)) := by rw [h.dm_sqC, ← hA]; exact one _ _ _ _
  have tO {u} (h : IsHol u) : Takes x (ddc (mul (sqC u))) (F (O u u false true)) := h.ddc_mul_sqC ▸ sum _ _ _ _
  have tθ (e) : Takes x (contact e βC) (ι ℂ (θ e)) := by rw [← hθ]; exact one _ _ _ _
  obtain ⟨a, ha⟩ : ∃ a, sqC βC x = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, sqC pC x = c := ⟨_, rfl⟩
  have r : ((rho x ^ 2 : ℝ) : ℂ) = a * c := by rw [← rho_sq, Coef.mul_apply, ha, hc]
  have g : rho x ^ 2 > 1 := by nlinarith
  obtain ⟨a0, c0⟩ := mul_ne_zero_iff.1 (r ▸ Complex.ofReal_ne_zero.2 (one_pos.trans g).ne')
  have f (k) : smoothLogCoef k x = smoothLogDeriv k (rho x ^ 2) := rfl
  have f1 : smoothLogCoef 1 x = (a * c)⁻¹ := by rw [f, smoothLogDeriv_eq.2.1 _ g, ← r]; simp
  have f2 : smoothLogCoef 2 x = -(a * c)⁻¹ ^ 2 := by rw [f, smoothLogDeriv_eq.2.2.1 _ g, ← r]; simp
  have f3 : smoothLogCoef 3 x = 2 * (a * c)⁻¹ ^ 3 := by rw [f, smoothLogDeriv_eq.2.2.2 _ g, ← r]; simp
  let ξ := a⁻¹ • O βC βC false true - a⁻¹ ^ 2 • w (A βC false) (A βC true)
  let η := c⁻¹ • O pC pC false true - c⁻¹ ^ 2 • w (A pC false) (A pC true)
  obtain ⟨L, hL⟩ : ∃ L : Bool → Cov x, ∀ e, a⁻¹ • A βC e + c⁻¹ • A pC e = L e := ⟨_, fun _ => rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ξ + η = ζ := ⟨_, rfl⟩
  have tL (e) : Takes x (dm e (sqC βC * sqC pC)) (ι ℂ ((a * c) • L e)) := by
    rw [wedgeDifferential_mul]; convert ((tA isHol_graph_coefficient e).times _).add ((tA isHol_βC e).times _) using 1
    simp only [← hL, ha, hc, map_add, map_smul]; match_scalars <;> field_simp
  have tT : Takes x (ddc (mul (sqC βC * sqC pC))) (F ((a * c) • (ζ + w (L false) (L true)))) := by
    rw [ddc_mul_coef_mul]
    convert ((two (tA isHol_βC _) (tA isHol_graph_coefficient _)).add ((tO isHol_graph_coefficient).times _)).add
      ((two (tA isHol_graph_coefficient _) (tA isHol_βC _)).add ((tO isHol_βC).times _)) using 1
    simp only [← hL, ← hζ, ξ, η, ha, hc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_sub]
    match_scalars <;> field_simp <;> ring
  have tζ : Takes x ddcSmoothLogForm (F ζ) := by
    rw [ddcSmoothLogForm, ddc_mul_eq_anticommutator, differential_smoothLogCoef, ac_times, differential_smoothLogCoef, mul_assoc, ← ddc_mul_eq_anticommutator]
    convert ((two (tL _) (tL _)).times _).add (tT.times _) using 1
    simp only [zero_add, Nat.reduceAdd, f1, f2, map_smul, LinearMap.smul_apply, map_add]
    match_scalars <;> field_simp; ring
  have tη : Takes x fubiniStudyForm (F η) := by
    have p {x : Point (m + 1)} (hx : x ∈ dom _) := (pow_pos (len_pos hx.1) 2).ne'
    have q : (reciprocalLengthCoef ^ 2 : Coef _) x = c⁻¹ := by simp [← hc, sqC_apply]
    rw [fubiniStudyForm, ddc_mul_eq_anticommutator, differential_comp₂ true (l := logNormSqCoef) (d := reciprocalLengthCoef ^ 2) (F := Real.log) (F' := (·⁻¹)) (sqC_apply pC) (fun _ => rfl) (by simp)
      fun _ hx => Real.hasDerivAt_log (p hx), ac_times, differential_comp₂ false (l := reciprocalLengthCoef ^ 2) (d := -(reciprocalLengthCoef ^ 2) ^ 2) (F := (·⁻¹))
      (F' := fun t => -(t ^ 2)⁻¹) (sqC_apply pC) (by simp) (by simp) fun _ hx => hasDerivAt_inv (p hx), mul_assoc, ← ddc_mul_eq_anticommutator]
    convert ((two (tA isHol_graph_coefficient _) (tA isHol_graph_coefficient _)).times _).add ((tO isHol_graph_coefficient).times _) using 1
    rw [Coef.neg_apply, Coef.pow_apply, q]
    simp only [η, map_sub, map_smul]; module
  let γ := -(a⁻¹ * c⁻¹) • (w (θ false) (θ true) * ζ +
    (O βC pC false false - w (L false) (θ false)) * (O βC pC true true - w (L true) (θ true)))
  have tγ : Takes x (ddc (bott βC)) (F γ) := by
    rw [ddc_bott]
    have u (e) := two (tL e) (tθ e)
    have s (e) : Takes x (symp e) _ := sum βC pC e e
    convert (((((tT.mul (two (tθ _) (tθ _))).sub ((s _).mul (u _))).sub ((u _).mul (s _))).times _).sub
      (((s _).mul (s _)).times _)).sub (((u _).mul (u _)).times _) using 1
    simp only [← map_mul F, ← map_sub F, ← map_smul F]
    congr 1
    have : w (L false) (L true) * w (θ false) (θ true) = -(w (L false) (θ false) * w (L true) (θ true)) := by
      have := hw.mul (L false) (θ true) (L true + θ false)
      simp only [map_add, mul_add, add_mul, hw.mul] at this
      rw [hw.swap (θ true), hw.swap (θ true) (θ false)] at this
      linear_combination -this
    simp only [γ, f1, f2, f3, map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, sub_mul, this, mul_comm ζ]
    match_scalars <;> field_simp; ring
  replace tγ : Takes x gammaF (F γ) := fun W => by
    have b (V : Forms (m + 1)) : (bott sC - bott βC : FormOperator (m + 1)) V ∈ ideal _ (detAt x) 0 := mem_of_vanishes hx.2 fun x _ _ y => by
      simp [bott, contact, sC, y, dm_eq_sum, -Fintype.sum_sum_type]
    rw [← tγ W, gammaF, ← sub_add_cancel (bott sC) (bott βC), ddc_add, LinearMap.add_apply, map_add, add_eq_right]
    exact value_of_mem (add_mem (del_ideal _ (sub_mem (del_ideal _ (b _)) (b _))) (sub_mem (del_ideal _ (b _)) (b _))) y
  have d (e) : ∑ i, tw e (x.2.1 i) • G βC e i = -θ e := by
    have z : Submodule.mkQ _ (dyCovector e x) = (0 : Cov x) := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨e, rfl⟩)
    rw [eq_neg_iff_add_eq_zero, ← z, ← hθ, add_comm (G := Cov x)]
    refine .trans ?_ (map_sum (Submodule.mkQ _) _ _).symm
    simp only [map_smul, Fintype.sum_sum_type, G, grad, wirtinger_bar, bne_self_eq_false, wirtinger_pC_dir _ hx, wirtinger_betaC_dir _ hx]
    congr 1
    · simp [dir, Pi.single_apply]
    · simp [dir, Pi.single_apply, smul_sum, sum_smul, smul_smul, mul_comm]; exact sum_comm
  have z := hw.flags (p := x.2.1) (p' := fun i => conj (x.2.1 i)) (β := (βC · x)) (β' := fun i => conj (βC i x))
    (ξ := ξ) (η := η) (γ := γ) (by simpa [sqC] using ha) (by simpa [sqC, mul_comm] using hc) a0 c0 (yAt_eq x ▸ y)
    (by simpa [yAt_eq, mul_comm] using congrArg conj y) (hA βC false) (hA βC true) (hA pC false) (hA pC true) (hθ false) (hθ true)
    (d false) (d true) (by rw [hO]) (by rw [hO]) (by rw [hO, hO, hL, hL, hζ])
  have := Graded.chern (G := fun _ B z => Takes x B (F z)) 
    ⟨fun _ => by simpa using .zero, by simpa using .one, fun a b => by simpa using a.sub b, fun a b => by simpa using a.mul b⟩ tζ tη tγ m W
  rw [show chern ζ η γ m = 0 by rw [← hζ, chern, add_sub_cancel_right]; exact z] at this
  simpa [thom] using this

end FormsAsCovers.Infinity.Thom
