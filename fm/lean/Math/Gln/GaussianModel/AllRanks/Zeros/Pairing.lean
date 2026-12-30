import Gln.GaussianModel.AllRanks.Zeros.MirrorImage
import Gln.GaussianModel.AllRanks.Zeros.GeometricProgression
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Defs

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Limit Tube Label Zeta 𝔸
open RamanujanBound.Cusp (GA)
open scoped ComplexConjugate
variable {n M o : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {s : ℂ} {ℓ : Fin 2 → ℕ} {j : ℤ} {X ξ : Class P}

variable (P) in
theorem supports_jump (U : Chart n N) (j) : U.Supports (jump (P := P) U j) := by
  have sm (j : ℤ) := smooth_exactCut (R := fun _ : Unit => 0) (N := fun _ => N) (b := fun _ => U.box) (k := fun _ => j) (a := fun _ => 0)
    (.const _) (.const _) (.const _) (.const _) fun _ => U.datum
  exact ⟨(U.isBounded.tame_E P ((sm _).sub (sm _))).tame (), 1, fun _ => U.norm_E_le fun _ _ _ =>
    abs_sub_le_of_nonneg_of_le (exactCut_nonneg ..) (exactCut_le_one ..) (exactCut_nonneg ..) (exactCut_le_one ..)⟩

variable [NeZero n] [NeZero M]

theorem num_step {U : Chart n (.sym M)} (dv : fieldLevel n ∣ M) (cl : U.datum.Clean) (l : j ≤ -2) {x : ℤ → P → ℝ} {u : P → ℝ}
    (cut : ∀ j, U.Adapted j → Tame (x j) ∧ ∀ p, U.IsSharp (chain p) → x j p = U.cutTime j (chain p)) (tu : Tame u)
    (eu : ∀ p, chain p ∈ U.patch → u p = (chain p).total (.sym M) (exactCut _ 0 0)) (v w : Jet 2 (Mat n)) :
    HasDegree P U (fun g => kernel (frank n) j (covol g) * (v g * w g)) <| num (cls (z (P := P)) * cls (fun p : P => value U v p * (value U w p * jump U j p)) *
      cls u ^ (frank n - 1) * ∑ a ∈ Finset.range (frank n), cls (x (j + 1)) ^ a * cls (x j) ^ (frank n - 1 - a)) := by
  have S := (isLabel_value U v).mul ((isLabel_value U w).mul (supports_jump P U j).ofReal)
  have J {p : P} (m : U.IsSharp (chain p)) : jump U j p = U.time (chain p) * (stepAt (j + 1) (U.ball (chain p)).density - stepAt j (U.ball (chain p)).density) := by
    rw [jump, U.E_sharp m.2, exactCut_zero, exactCut_zero]; rfl
  have live (p : P) (o : z p = 0) (ne : value U v p * (value U w p * jump U j p) ≠ 0) : U.Adapted j ∧ U.Adapted (j + 1) ∧ stepAt 0 (U.ball (chain p)).density = 1 := by
    have m := Chart.isSharp_of_ne S ne o
    have ne : stepAt (j + 1) (U.ball (chain p)).density ≠ stepAt j (U.ball (chain p)).density := fun e => ne (by simp [J m, e])
    have a : ¬j + 2 ≤ U.index := fun _ => ne ((Chart.stepAt_eq_zero m.point_mem (by omega)).trans (Chart.stepAt_eq_zero m.point_mem (by omega)).symm)
    have b : ¬U.index + 2 ≤ j := fun _ => ne ((Chart.stepAt_eq_one m.point_mem (by omega)).trans (Chart.stepAt_eq_one m.point_mem (by omega)).symm)
    refine ⟨U.adapted (by omega) (by omega), U.adapted (by omega) (by omega), stepAt_eq_one ?_⟩
    linarith [(bounds_of_step ne).2, zpow_le_zpow_right₀ (a := (11 / 10 : ℝ)) (by norm_num) (show j + 1 ≤ -1 by omega)]
  wlog tx : Tame (x j) ∧ Tame (x (j + 1)) generalizing x
  · choose y ty ey _ using U.exists_cut P
    have := this (fun j _ => ⟨ty j, ey j⟩) ⟨ty _, ty _⟩
    rw [livesOn_z.mul_eq_zero fun p o => by_contra fun ne => tx ⟨(cut _ (live p o ne).1).1, (cut _ (live p o ne).2.1).1⟩] at this ⊢
    simpa only [zero_mul] using this
  have (a : ℕ) (m : a ∈ Finset.range (frank n)) := num_cuts (ι := Fin a ⊕ Fin (frank n - 1 - a)) (k := Sum.elim (fun _ => j + 1) fun _ => j) (x := Sum.elim (fun _ => x (j + 1)) fun _ => x j)
    (f := fun g => (stepAt (j + 1) (covol g)⁻¹ - stepAt j (covol g)⁻¹ : ℝ) * (v g * w g))
    dv (by have := Finset.mem_range.1 m; simp; omega) cl S (fun p m => by rw [J m, density_eq_covol m cl, value, value]; push_cast; ring) (Sum.forall.2 ⟨fun _ => tx.2, fun _ => tx.1⟩)
    (fun i p o ne => by
      have k {j} (A) := ((cut j A).2 p (Chart.isSharp_of_ne S ne o)).trans (total_eq_cutTime (Chart.isSharp_of_ne S ne o) A).symm
      cases i; exacts [k (live p o ne).2.1, k (live p o ne).1])
    tu (fun p o ne => eu p (Chart.isSharp_of_ne S ne o).1) fun p o ne => (live p o ne).2.2
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_const] at this
  rw [Finset.mul_sum, map_sum]
  convert HasDegree.sum this with g
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← mul_assoc, ← Complex.ofReal_mul]
  congr 3
  rw [kernel, covol]
  linear_combination geom_sum₂_mul (1 - stepAt (j + 1) |(of g).det|⁻¹) (1 - stepAt j |(of g).det|⁻¹) (frank n)

variable {h : 3 ≤ (Window.sym M).size} {d : Zeta.Datum n s o M ℓ} {b : ℝ} {c : ℂ} {W : Index n (.sym M) → Jet 2 (Mat n)}

theorem Generates.steps {𝒜 : GA (frank n) (Fld n) → Class P} (g : Generates h d.test 𝒜) (dv : fieldLevel n ∣ M) (r : HasRes d.toRoot 𝒜 ξ) (k : HasLabel h X W)
    (zX : cls (z (P := P)) * X = 0) (eW : ∀ i g, sharp g ∈ (Chart.of h i).box → W i g = c * (covol g ^ b : ℝ) * conj (farLabel d (.of h i) g)) :
    ∃ 𝓖 a, Steps P h d b c 𝓖 a ∧ d.res 𝓖 = num (ξ * X) := by
  obtain ⟨B, F, Z, x, loc, cd, e⟩ := g.terms
  obtain ⟨T, eT⟩ : ∃ T : B →L[ℂ] ℂ, ∀ y, T y = num (X * B.incl y) := ⟨num ∘L (X • B.incl), fun _ => rfl⟩
  have log (j γ) : T (layer Z j γ) = 0 := (T.hasSum (cd.log.hasSum_layer j γ)).unique <| hasSum_zero.congr_fun fun i => by
    obtain ⟨w, Y, e⟩ := loc.log i j γ
    rw [eT, e, ← mul_assoc, ← mul_assoc, mul_comm X, zX, zero_mul, zero_mul, map_zero]
  choose u tu eu using fun i => exists_time P (.of h i)
  have lab (i D) (s : (Chart.of h i).Supports D) := k i D (u i) s (tu i) fun p o ne => eu i p (Chart.isSharp_of_ne s ne o).1
  have (j : ℤ) (i) : ∃ Λ : Jet 2 (Mat n) →L[ℂ] ℂ, ∀ w, Λ w = num (cls (fun p : P => value (.of h i) w p * jump (.of h i) j p) * X *
      ∑ a ∈ Finset.range (frank n), cls (x i (j + 1)) ^ a * cls (x i j) ^ (frank n - 1 - a)) :=
    ⟨num ∘L ((X * ∑ a ∈ Finset.range (frank n), cls (x i (j + 1)) ^ a * cls (x i j) ^ (frank n - 1 - a)) • labelMap (supports_jump P (.of h i) j).ofReal), fun _ => congrArg num (mul_rotate ..).symm⟩
  choose Λ eΛ using this
  have flux (j i γ) : T (theta (F (j, i)).mat γ) = Λ j i (theta (chartTest (.of h i) d.test).mat γ) := by
    rw [eT, eΛ, loc.flux i j γ _ X _ (lab i), mul_left_comm, mul_assoc]
  have sum {j} (l : j ≤ -2) {Θ : GL (Fin n) 𝔸 → ℂ} {w : Index n (.sym M) → Jet 2 (Mat n)} {S} (sum : HasSum (fun i => Λ j i (w i)) S)
      (ew : ∀ i (p : P), (Chart.of h i).IsSharp (chain p) → ∀ G ∈ linearGL n, (Chart.of h i).Shows G ((Chart.of h i).g (chain p)) → value (.of h i) (w i) p = Θ G) :
      HasTotal P h (integrand d b c j Θ) S := by
    have sup (i) := (isLabel_value (.of h i) (w i)).mul (supports_jump P _ j).ofReal
    refine ⟨_, sum, fun i => ?_⟩
    rw [eΛ, lab i _ (sup i)]
    refine ⟨fun cl => ?_, fun cl => ⟨_, .mul (Complex.continuous_ofReal.comp_continuousOn ?_) ((W i).continuous.mul (w i).continuous).continuousOn,
      num_step dv cl l (loc.cut i) (tu i) (eu i) (W i) (w i), fun p s G m sh => ?_⟩⟩
    · simp only [Chart.z_mul_of_unclean ((isLabel_value _ _).mul (sup i)) cl, zero_mul, map_zero]
    · exact (show Continuous fun Δ => (1 - stepAt j Δ) ^ frank n - (1 - stepAt (j + 1) Δ) ^ frank n by fun_prop).comp_continuousOn
        (continuous_covol.continuousOn.inv₀ fun _ m => abs_ne_zero.2 (Chart.det_ne_zero_of_mem m))
    · rw [integrand, ← ew i p s G m sh, ← farLabel_apply d dv (isFixed p) s m sh, sh.absDet_eq_covol, ← eW i _ (sharp_mem s)]; rfl
  have fam := cd.main.push T
  have lay (j γ) : layer (fun a => push T (F a)) j γ = T (layer F j γ) := (fam.hasSum_layer j γ).unique (by simpa only [theta_push] using T.hasSum (cd.main.hasSum_layer j γ))
  refine ⟨_, fun i => layer (fun a => push T (F a)) (0 - 1 - i), ⟨dv, (cd.entire d.toRoot 0).map T, fun γ => ?_, fun _ => fam.vanishes _ _, fun i γ => ?_, ?_⟩, ?_⟩
  · simpa only [lay, map_sub, T.map_smul_of_tower, log, smul_zero, sub_zero] using T.hasSum (cd.hasSum 0 γ)
  · rw [show (0 - 1 - (i + 1 : ℕ) : ℤ) = -2 - i by omega]
    have := fam.hasSum_layer (-2 - i) γ
    simp only [theta_push, flux] at this
    exact sum (by omega) this fun i p s G m sh => theta_chartTest dv (isFixed p) s m sh d.level γ
  · refine sum le_rfl (w := fun i => d.lead (theta (chartTest (.of h i) d.test).mat)) ((fam.hasSum_moment d.toRoot (-2) (o + 1)).congr_fun fun i => ?_)
      fun i p s G m sh => lead_chartTest d dv (isFixed p) s m sh
    simp only [theta_push, flux]
    exact (Root.lead_map (d.vanishes_theta _).entire _).symm
  · rw [Root.res_map (cd.entire d.toRoot 0), eT, r.unique ((hasRes (cd.entire d.toRoot 0) B.incl).congr e), mul_comm]

end Grand.Zero
