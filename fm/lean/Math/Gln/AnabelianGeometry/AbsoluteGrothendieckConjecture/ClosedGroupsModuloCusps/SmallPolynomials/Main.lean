import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SmallPolynomials.LeafToPlane
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SmallPolynomials.LeafSplitting

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.L0 (GaussField₂ form)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_sub_one_mul_koszul_eq_zero {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (r l : Fin R) :
    ∑ i, (th p (δ i) - 1) * kos p δ r l i = 0 := by
  simp only [kos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_sub (th p (δ _) - 1), mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem sum_mul_form_eq_sum_single {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) {h g : ℕ} (θ : Fin g → CC) (c : Fin g → Fin h → ℂ_[p])
    (a : Fin h → ℤ_[p]) : ∑ k, θ k * io (form (c k) a) =
      ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * ∑ k, θ k * io (form (c k) (Pi.single l 1)) := by
  simp only [form_pi_single_one₂]
  simp only [form, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (p)

theorem pa2_act (hL1 : L1_Cut p) (hDc : RowsToColumnsTransfer p) : PlaneSmallPolynomialBound p := by
  intro h R n act N U T δ ρ lam H g e G c b υ β hc0 hc hb hind hβ0 hβ1 hne ⟨c0, hc0', hlow⟩ μ r0 hμ
  classical
  have hz : ∀ a, β 0 a = 0 → a = 0 := fun a ha => by
    have := hlow a
    rw [ha, norm_zero] at this
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by simpa using this) hc0')
  have hne0 : β 0 ≠ 0 := fun e0 => hc0 (funext fun k => funext fun l => by
    have := congrFun (hz (Pi.single l 1) (by rw [e0]; rfl)) l
    simp at this)
  have hL' : Lin G.io β := ⟨G.io_norm, Fin.forall_fin_two.2
    ⟨⟨hne0, fun a => by simp only [hβ0]; exact sum_mul_form_eq_sum_single _ _ _ a⟩, hne, fun a => by simp only [hβ1]; exact sum_mul_form_eq_sum_single _ _ _ a⟩⟩
  obtain ⟨bt, hbt⟩ : ∃ bt : Fin (e + 1) → (Fin h → ℤ_[p]) → G.CC, bt = H.dat.bt G c b := ⟨_, rfl⟩
  have hb0 : bt 0 = β 0 := funext fun a => hbt ▸ (hβ0 a).symm
  have hbs : ∀ (i : Fin e) a, bt i.succ a = G.io (form (b i) a) := fun i a => hbt ▸ rfl
  have hL : Lin G.io bt := ⟨G.io_norm, Fin.cases (hb0 ▸ hL'.2 0) fun i => ⟨fun e0 =>
    hind.ne_zero (Sum.inr i) (funext fun l => G.io.injective (by
      rw [Sum.elim_inr, ← form_pi_single_one₂ (b i), ← hbs, e0]; simp)), fun a => by
      simp only [hbs, form_pi_single_one₂]
      simp only [form, map_sum, map_mul]⟩⟩
  obtain ⟨r1, hr1, hG1⟩ := LineCoordinates.c1_gen_big (io := G.io) (β := fun _ => β 1) ⟨G.io_norm, fun _ => hL'.2 1⟩ r0
  obtain ⟨C1, hC0, hC1⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖β 1 a‖ ≤ C * ‖a‖ := by
    refine ⟨‖fun l : Fin h => β 1 (Pi.single l 1)‖, norm_nonneg _, fun a => ?_⟩
    rw [(hL'.2 1).2 a]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul, G.io_norm, mul_comm]
    exact mul_le_mul (norm_le_pi_norm (fun l : Fin h => β 1 (Pi.single l 1)) l)
      ((le_of_eq (W71.Fn.norm_zc_eq _)).trans (norm_le_pi_norm a l)) (norm_nonneg _) (norm_nonneg _)
  have hsep : ∀ a : Fin h → ℤ_[p], (∀ k, form (c k) a = 0) → ∀ i, form (b i) a = 0 := fun a ha i => by
    rw [hz a (by simp [hβ0, ha])]; simp [form]
  obtain ⟨Γ, r, L, hr, hG, hA, eβ, ew, eT, ed, eρ⟩ : ∃ (Γ : Finset G.CC) (r : Fin (e + 1) → ℝ) (L : LeafModule₂ p G.CC e h R 1),
      (∀ i, max (max r0 μ⁻¹) (max (r1 * C1 / c0) (r1 * ‖υ‖)) ≤ r i) ∧ Gen bt r ∧ L.Acts r Γ μ ∧ L.β = bt ∧
      L.w = Fin.cons 1 0 ∧ (∀ i j, L.T i j = onL G.io bt (T i j + if i = j then OpenSubgroupModule.lg p lam else 0)) ∧
      (∀ i, L.d i = onL G.io bt (zA p (th p (δ i) - 1))) ∧ ∀ i, L.ρ 0 i = onL G.io bt (zA p (ρ 0 i)) := by
    obtain ⟨Γ, r, hr, hG, hA⟩ := exists_radii_leafModule_acts p H.dat lam 1 g e G c b (hL1 h R 1 n act N U T δ ρ lam H) torsion_exists_one_pow_prime_pow_eq_one
      H.lam_N H.lam_fix hc0 hc hb hind hsep μ _ hμ
    refine ⟨Γ, r, _, hr, hbt ▸ hG, hA, hbt.symm, rfl, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · rw [onL_add, apply_ite (onL G.io bt), onL_zero, hbt]
      simp only [leafModule, Dat.lfF, shift_one_eq_id]; rfl
    · simp only [hbt, leafModule, Dat.lfF, shift_one_eq_id]; rfl
    · simp only [hbt, leafModule, Dat.lfF, shift_one_eq_id]; rfl
  clear hbt
  subst eβ
  simp only [max_le_iff] at hr
  have hG' : Gen β ![r 0, r1] := Fin.forall_fin_two.2 ⟨hb0 ▸ hG 0, hG1⟩
  have hr' : ∀ i, 0 < r i := fun i => (hG i).1
  let φ : Fin (e + 1) → Fin 2 := Fin.cons 0 fun _ => 1
  let u : Fin (e + 1) → G.CC := Fin.cons 1 υ
  have hβ : ∀ x, (fun j => β j x) = ∑ i, Pi.single (φ i) (u i * L.β i x) := fun x => by
    funext j
    rw [Fin.sum_univ_succ, hb0]
    fin_cases j <;> simp [φ, u, hβ1, hbs, Finset.sum_apply]
  have hu : ∀ i, ![r 0, r1] (φ i) * ‖u i‖ ≤ r i := Fin.cases (by simp [φ, u]) fun i =>
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm υ i) hG1.1.le).trans (hr i.succ).2.2
  have hw : (Fin.cons 1 0 : Fin (e + 1) → ℤ) = fun i => ![1, 0] (φ i) := funext (Fin.cases rfl fun _ => rfl)
  have hO := fun f hf => leafRestriction_mem_characterSumFunctions (β := L.β) (f := f) hL.1 (fun i => (hL.2 i).2) hr' hf
  have hS := scaledRenameHom_onL φ u hβ G.io
  have hX : scaledRenameHom φ u (X 0) = X 0 := by rw [scaledRenameHom_X]; simp [φ, u]
  obtain ⟨Γ', H2⟩ := plane_bound_of_leaf_recursion (io := G.io) hDc L hL hG hL' hG' rfl (scaledRenameHom φ u) (scaledRenameHom_C φ u) hX
    (fun g K hg => scaledRenameHom_HLe φ u hβ (fun i => (hG' i).1.le) hu hg)
    (fun f => (congrArg (fun w => scaledRenameHom φ u (WeightedEulerOperator w f)) (ew.trans hw)).trans (scaledRenameHom_Eu_comm φ u _ f)) ew
    (fun i j => eT i j ▸ hO _ (add_mem (H.T_hol · · i j) (by split_ifs; exacts [sum_log_mem_H _, zero_mem _])))
    (fun i => ed i ▸ hO _ (zA_mem_H _)) (fun i => eρ i ▸ hO _ (zA_mem_H _))
    (fun e0 => hne0 (funext fun a => by
      obtain ⟨x, rfl⟩ := H.δ_span a
      have hd : ∀ i, β 0 (δ i) = 0 := fun i => by
        have h1 := ed i
        rw [e0, map_sub, map_one, onL_sub, onL_one, onL_th _ _ fun i => (hL.2 i).2] at h1
        exact hb0 ▸ congrFun (eq_zero_of_expSeries_eq_one (sub_eq_zero.1 h1.symm)) 0
      simp only [fun i => hz _ (hd i), smul_zero, Finset.sum_const_zero]
      exact additiveForm_apply_zero (discClassDeformation_radii_of_lin_of_gen hL' hG').add 0))
    ((inv_le_iff_one_le_mul₀' hμ).1 (hr 0).1.2) hA
  refine ⟨Γ', ![r 0, r1], Fin.forall_fin_two.2 ⟨(hr 0).1.1, hr1⟩, hG', fun a => ?_,
    fun k0 l0 zz ε hq hε => H2 (fun i => X 0 * onL G.io L.β (zA p (kos p δ k0 l0 i))) zz ε
      (fun i => ?_) ?_ (fun i => ?_) (fun j i => ?_) fun j i i' => ⟨mem_Hl_of_mem_characterSumFunctions (hε j i i').1, ?_⟩⟩
  · have h1 := (div_le_iff₀ hc0').1 (hr 0).2.1
    calc r1 * ‖β 1 a‖ ≤ r1 * C1 * ‖a‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC1 a) hG1.1.le
      _ ≤ r 0 * (c0 * ‖a‖) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ r 0 * ‖β 0 a‖ := mul_le_mul_of_nonneg_left (hlow a) (hr' 0).le
  · have hβa := (discClassDeformation_radii_of_lin_of_gen hL hG).add
    exact (characterSumSubring₂ (fun i => (hr' i).le) hβa ⊤).mul_mem
      ⟨_, DLe_of_Le_of_zero_mem (additiveForm_apply_zero hβa) (Set.mem_univ _) (gaussLe_X (fun i => (hr' i).le) 0)⟩ (hO _ (zA_mem_H _))
  · simp only [ed, mul_left_comm _ (X 0 : PS e G.CC), ← onL_mul, ← map_mul]
    rw [← Finset.mul_sum, ← onL_sum, ← map_sum, sum_sub_one_mul_koszul_eq_zero, map_zero, onL_zero, mul_zero]
  · rw [map_mul, hX, hS]; exact hq.1 i
  · rw [hq.2 j i]
    simp only [eT, hS, onL_add, map_add, add_mul, Finset.sum_add_distrib, apply_ite (onL G.io β), onL_zero,
      apply_ite (ik : PS 1 G.CC → LeafSeriesFractionField 1 G.CC), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      add_assoc]
    rfl
  · simp only [eρ, hS]; exact (hε j i i').2

theorem pa2_main : PlaneSmallPolynomialImplication p := fun h1 _ h3 => pa2_act p h1 h3

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
