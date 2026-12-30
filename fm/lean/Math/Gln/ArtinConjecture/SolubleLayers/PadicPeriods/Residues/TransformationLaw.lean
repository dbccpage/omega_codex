import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Torus
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Taylor
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {ρ : d → B.T} {z w : d → (d → L.X) → C}

theorem principalPart_const_mul (hρ : Rad ρ) (c : C) (hF : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) F) (α) :
    L.pp (B.teich n).tm ρ (fun x => c * F x) α = c * L.pp (B.teich n).tm ρ F α := by
  simpa using principalPart_sum₂ hρ {()} (fun _ => c) (fun _ _ => hF) α

theorem hasSum_principalPart (hρ : Rad ρ) {ι : Type} (c : ι → C) {F : ι → (d → L.X) → C} (hF : ∀ i, L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) (F i))
    {b : ι → ℝ} (hb : Tendsto b cofinite (𝓝 0)) (k : ∀ x ∈ L.torus ρ, ∀ i, ‖c i * F i x‖ ≤ b i) (α) :
    HasSum (fun i => c i * L.pp (B.teich n).tm ρ (F i) α) (L.pp (B.teich n).tm ρ (fun x => ∑' i, c i * F i x) α) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, e⟩ := exists_pos_mul_lt hε ‖(B.teich n).tm (mon ρ α.1)‖
  have A i := (IsLaurentAnalyticOn.const (c i)).mul hρ.dom (hF i)
  filter_upwards [tail_le (V := C) hb hδ] with s hs
  rw [dist_eq_norm', ← principalPart_sum₂ hρ s c fun i _ => hF i, ← principalPart_sub₂ hρ (IsLaurentAnalyticOn.tsum A hb k) (IsLaurentAnalyticOn.sum s fun i _ => A i)]
  exact (norm_principalPart_le₃ hρ ((IsLaurentAnalyticOn.tsum A hb k).sub hρ.dom (IsLaurentAnalyticOn.sum s fun i _ => A i)) (fun x hx => hs _ (k x hx)) α).trans_lt e

theorem cramer_pp_simple_poles_eq_det_mul (hρ : Rad ρ) (hG : L.IsLaurentAnalyticOn (B.teich n) ∅ (L.torus ρ) G) (g : Matrix d d C) (e : ∀ i x, w i x = ∑ j, g i j * z j x)
    (hz : ∀ i, L.IsLaurentAnalyticOn (B.teich n) {i} (L.torus ρ) fun x => (z i x)⁻¹) (hw : ∀ i, L.IsLaurentAnalyticOn (B.teich n) {i} (L.torus ρ) fun x => (w i x)⁻¹)
    (z0 : ∀ i, ∀ x ∈ L.torus ρ, z i x ≠ 0) (w0 : ∀ i, ∀ x ∈ L.torus ρ, w i x ≠ 0) (α) :
    L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, z i x) α = g.det * L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, w i x) α := by
  have hU := hρ.dom (L := L.toLT)
  let M (S : Finset d) : Matrix d d C := .of fun i j => if i ∈ S then g i j else (1 : Matrix d d C) i j
  let v (S : Finset d) i x := if i ∈ S then w i x else z i x
  have av S i : L.IsLaurentAnalyticOn (B.teich n) {i} (L.torus ρ) fun x => (v S i x)⁻¹ := by by_cases h : i ∈ S <;> simp [v, h, hz, hw]
  have v0 S i x (hx : x ∈ L.torus ρ) : v S i x ≠ 0 := by by_cases h : i ∈ S <;> simp [v, h, z0 i x hx, w0 i x hx]
  have A S (s : Finset d) := hG.univ.mul hU (IsLaurentAnalyticOn.prod hU s fun j _ => (av S j).univ)
  suffices ∀ S, L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, z i x) α =
      (M S).det * L.pp (B.teich n).tm ρ (fun x => G x * ∏ i, (v S i x)⁻¹) α by
    simpa [v, div_eq_mul_inv, show M .univ = g by ext; simp [M]] using this .univ
  intro S
  induction S using Finset.induction with
  | empty => simp [v, div_eq_mul_inv, show M ∅ = 1 by ext; simp [M]]
  | insert i S hi ih =>
    obtain ⟨c, ci, hc⟩ : ∃ c : d → C, c i = (M (insert i S)).det ∧ ∀ x, ∑ j, c j * v S j x = (M S).det * w i x := by
      refine ⟨(M S)ᵀ.cramer (g i), ?_, fun x => ?_⟩
      · rw [Matrix.cramer_transpose_apply]; congr 1; ext j k; by_cases h : j = i <;> simp [M, h]
      · have : (v S · x) = M S *ᵥ (z · x) := by
          ext j; by_cases h : j ∈ S <;> simp [v, M, h, Matrix.mulVec, dotProduct, e, Matrix.one_apply]
        change _ ⬝ᵥ (v S · x) = _
        rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer, smul_dotProduct, e, Matrix.det_transpose]; rfl
    rw [ih, ← principalPart_const_mul hρ _ (A S _), principalPart_congr₂ hρ
      (G := fun x => ∑ j, c j * ((w i x)⁻¹ * (G x * ∏ l ∈ Finset.univ.erase j, (v S l x)⁻¹))),
      principalPart_sum₂ hρ _ _ fun j _ => (hw i).univ.mul hU (A S _), Fintype.sum_eq_single i, ci]
    · congr 2; ext x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_left_comm]
      congr 2
      · simp [v]
      · exact Finset.prod_congr rfl (by simp +contextual [v])
    · intro j hj
      rw [principalPart_eq_zero_of_holomorphic (S := {j}ᶜ) (i := j) hρ (((hw i).mono (by simpa) subset_rfl).mul hU (hG.any.mul hU
        (IsLaurentAnalyticOn.prod hU _ fun l hl => (av S l).mono (by simpa [eq_comm] using hl) subset_rfl))) (by simp), mul_zero]
    · intro x hx
      rw [← mul_inv_cancel_right₀ (w0 i x hx) (M S).det, ← hc, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := v0 S j x hx
      rw [← Finset.mul_prod_erase _ _ hj]; field_simp

theorem pp_higher_poles_generating_series (hρ : Rad ρ) (hG : L.IsLaurentAnalyticOn (B.teich n) ∅ (L.torus ρ) G) (hw : ∀ i, L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) fun x => (w i x)⁻¹)
    {r : ℝ} (r0 : 0 < r) (hr : ∀ i, ∀ x ∈ L.torus ρ, r < ‖w i x‖) (α) : ∃ a : MvPowerSeries d C, ConvOn (r * 2⁻¹) a ∧
      (∀ k, a.coeff k = L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, w i x ^ (k i + 1)) α) ∧
      ∀ y, ‖y‖ ≤ r * 2⁻¹ → sumAt a y = L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, (w i x - y i)) α := by
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries d C, ∀ k, a.coeff k = L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, w i x ^ (k i + 1)) α :=
    ⟨fun k => L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, w i x ^ (k i + 1)) α, fun _ => rfl⟩
  have A (k : d →₀ ℕ) := analytic_div_prod_pow hρ.dom hG hw fun i => k i + 1
  obtain ⟨M, hM⟩ : ∃ M, ∀ (k : d →₀ ℕ), ∀ x ∈ L.torus ρ, ‖G x / ∏ i, w i x ^ (k i + 1)‖ ≤ M / r ^ k.degree := by
    obtain ⟨M, hM⟩ := hG.bdd hρ.dom
    have := bound_nonneg hρ hM
    refine ⟨M / ∏ _i : d, r, fun k x hx => ?_⟩
    rw [div_div, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp only [← pow_succ', norm_div, norm_prod, norm_pow]
    gcongr with i; exacts [hM x hx, (hr i x hx).le]
  refine ⟨a, conv_of_bdd (M := ‖(B.teich n).tm (mon ρ α.1)‖ * M) (fun k => ?_) r0.le, ha, fun y hy => ?_⟩
  · rw [ha, ← le_div_iff₀ (by positivity), mul_div_assoc]; exact norm_principalPart_le₃ hρ (A k) (hM k) α
  obtain ⟨o, ho⟩ : ∃ a : MvPowerSeries d C, ∀ m, a.coeff m = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  have N := Tendsto.const_mul M (conv_of_bdd (a := o) (M := 1) (by simp [ho]) zero_le_one)
  simp only [ho, norm_one, one_mul, mul_zero] at N
  simp only [sumAt_eq, ha, mul_comm _ (mo y _)]
  rw [(hasSum_principalPart hρ (mo y) A N (fun x hx k => (norm_mul_le_of_le (norm_monomial_le_pow_degree₂ hy k) (hM k x hx)).trans_eq
    (by rw [mul_pow]; field_simp)) α).tsum_eq]
  refine congrFun (principalPart_congr₂ hρ fun x hx => ?_) α
  have w0 i := r0.trans (hr i x hx)
  have := tsum_monomial_eq_prod_inv (z := fun i => y i / w i x) ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    rw [norm_div, div_le_iff₀ (w0 i)]; linarith [norm_le_pi_norm y i, hr i x hx])
  trans (G x / ∏ i, w i x) * ∑' m, mo (fun i => y i / w i x) m
  · rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
    simp only [mo, pow_succ, Finset.prod_mul_distrib, div_pow, Finset.prod_div_distrib]; ring
  · rw [this, Finset.prod_inv_distrib, ← div_eq_mul_inv, div_div, ← Finset.prod_mul_distrib]
    simp only [mul_sub, mul_one, mul_div_cancel₀ _ (norm_pos_iff.1 (w0 _))]

theorem pp_transformation_law {h} (a : ∀ i, Ann L h ‖ρ i‖) {g : Matrix d d 𝕠} (hg : L.Adm ρ g 0) (hG : L.IsLaurentAnalyticOn (B.teich n) ∅ (L.torus ρ) G)
    {D} (k' : Mon d D) (α) : L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, Lo L n n (x i) ^ (k'.1 i + 1)) α =
      ∑ k, sym D (g.map (B.type L.τ₀ n)) k k' *
        L.pp (B.teich n).tm ρ (fun x => G x / ∏ i, Lo L n n (L.aff g 0 x i) ^ (k.1 i + 1)) α := by
  have hρ := hg.rad
  have hU := hρ.dom (L := L.toLT)
  have := charZero B
  have p0 : (p : C) ≠ 0 := by simp [hp.1.ne_zero]
  have cl i := ((a i).close n).comp (V := L.torus ρ) (· i) fun x hx => hx i
  have nm i x (hx : x ∈ L.torus ρ) : ‖Lo L n n (x i)‖ = ‖(p : C) ^ h * Y B f n (-h) (ρ i)‖ := by
    simp [(cl i).norm hx, norm_Y, hx i]
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ i, r < ‖(p : C) ^ h * Y B f n (-h) (ρ i)‖ :=
    (eventually_all.2 fun i => eventually_lt_nhds (norm_pos_iff.2 (by simp [p0, hρ.1 i]))).exists_gt
  have lt i x hx := (hr i).trans_eq (nm i x hx).symm
  have le {y : d → C} (hy : ‖y‖ ≤ r * 2⁻¹) i : ‖y i‖ ≤ r := by linarith [norm_le_pi_norm y i]
  have ne {y : d → C} (hy : ‖y‖ ≤ r * 2⁻¹) i x (hx : x ∈ L.torus ρ) : Lo L n n (x i) - y i ≠ 0 :=
    fun e => (lt i x hx).not_ge (sub_eq_zero.1 e ▸ le hy i)
  have an {y : d → C} (hy : ‖y‖ ≤ r * 2⁻¹) i : L.IsLaurentAnalyticOn (B.teich n) {i} (L.torus ρ) fun x => (Lo L n n (x i) - y i)⁻¹ :=
    analytic_inv_of_close_mul_Y hU rfl (.trans (.of_le (hr i) (r0.trans (hr i)) (fun _ _ => by simpa using le hy i) (nm i)) (cl i))
      ((analytic_logarithm_coord hU n i).sub hU (.const _))
  have r2 : 0 < r * 2⁻¹ := by positivity
  have an0 i : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) fun x => (Lo L n n (x i))⁻¹ := by
    simpa using (an (y := 0) (by simpa using r0.le) i).univ
  obtain ⟨s, cs, hs, es⟩ := pp_higher_poles_generating_series hρ hG an0 r0 lt α
  obtain ⟨t, ct, ht, et⟩ := pp_higher_poles_generating_series hρ hG (fun i => (an0 i).comp hU hg.near hg.mapsTo) r0 (fun i x hx => lt i _ (hg.mapsTo hx)) α
  have g1 i j : ‖g.map (B.type L.τ₀ n) i j‖ ≤ 1 := norm_type_le _ _
  obtain ⟨u, cu, eu, hu⟩ := exists_subst ct r2 g1 (w := 0) (by simpa using r0.le)
  have E : s = (g.map (B.type L.τ₀ n)).det • u + 0 := by
    refine series_eq (.id _) (by simp [Set.range]) p0 (B.norm_prime_eq_inv₈ ▸ inv_prime_lt_one₆) r2 cs (conv_add r2.le _ cu conv_zero) fun y j => ?_
    generalize (p : C) ^ j • AddMonoidHom.id _ y = y
    intro hy
    have hy' := (norm_mulVec g1 y).trans hy
    rw [sumAt_add _ cu conv_zero hy, sumAt_zero, add_zero, ← eu y hy, add_zero, es y hy, et _ hy']
    exact cramer_pp_simple_poles_eq_det_mul hρ hG _ (fun i x => by simp [Phase.LT.aff, Matrix.mulVec, dotProduct, mul_sub]) (an hy)
      (fun i => (an hy' i).comp hU hg.near hg.mapsTo) (ne hy) (fun i x hx => ne hy' i _ (hg.mapsTo hx)) α
  rw [← hs, E, add_zero, map_smul, hu, tsum_eq_sum (s := Finset.univ.finsuppAntidiag D), ← Finset.sum_coe_sort, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sym, Matrix.of_apply, affPow, Pi.zero_apply, map_zero, add_zero, ht, smul_eq_mul]; ring
  · intro k hk
    have : (affPow (g.map (B.type L.τ₀ n)) 0 k).IsHomogeneous (∑ i, 1 * k i) := .prod _ _ _ fun i _ => .pow (by
      simpa using MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _) _
    refine mul_eq_zero_of_right _ (this.coeff_eq_zero ?_)
    rw [mem_mon.1 k'.2]; simpa [eq_comm] using hk

end ArtinSoluble.P.LubinTateResidues
