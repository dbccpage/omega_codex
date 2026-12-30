import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem integralAdele_add_integralAdele (hb : AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x + y) := fun v => by
  rw [map_add]; exact (((hb.nrm v _).2.2 _).2).trans (max_le (hx v) (hy v))

theorem integral_adele_lastRow_one (hm : 0 < m) (j : Fin m) : IsIntegralAdele₂ (lastRow₄ (1 : G k m) j) := by
  rw [lastRow_eq_val_pred₂ hm, Units.val_one, Matrix.one_apply]
  split_ifs
  · exact one_integralAdele
  · intro v; rw [map_zero, norm_zero]; exact zero_le_one

theorem integral_adele_apply_of_cut_of_pos (hb : AdeleComponentProperties k) (hm : 0 < m) (Me : (Ad k)ˣ) (hMe : IsIntegralAdele₂ Me.val) (x : Fin m → Ad k) (hx : cut Me x) (j : Fin m) :
    IsIntegralAdele₂ (x j) := by
  have : x j = Me.val * ((Me⁻¹).val * (x j - lastRow₄ 1 j)) + lastRow₄ (1 : G k m) j := by
    rw [← mul_assoc, Units.mul_inv, one_mul]; ring
  rw [this]
  exact integralAdele_add_integralAdele hb (isIntegralAdele_mul hMe (hx j)) (integral_adele_lastRow_one hm j)

theorem last_fac (hb : AdeleComponentProperties k) (hm : 0 < m) (Mk : (Ad k)ˣ) (hMk : IsIntegralAdele₂ Mk.val) (N : ℕ) (R C : ℝ) (y o : G k m) (s : Fin m → (Ad k)ˣ)
    (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C) (hi : ∀ j, IsIntegralAdele₂ (lastRow₄ (y * dg s * o) j)) (hR : ∀ j, ‖pinf (lastRow₄ (y * dg s * o) j)‖ ≤ R) :
    1 ≤ (1 + m * (R * C)) ^ N * gz N Mk (rt s ⟨m - 1, by omega⟩).val := by
  have h1 : (s ⟨m - 1, by omega⟩).val ∈ box ((m : ℝ) * (R * C)) := by
    rw [s_last hm y o s hy]
    have := GeneralLinearForms.Proofs₂.IwasawaCompactSets.box_sum hb Finset.univ (fun j => lastRow₄ (y * dg s * o) j * o.inv j ⟨m - 1, by omega⟩) (c := R * C)
      (fun j _ => GeneralLinearForms.Proofs₂.IwasawaCompactSets.box_mul ⟨hR j, hi j⟩ (ho j _).2)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have h2 : rt s ⟨m - 1, by omega⟩ = s ⟨m - 1, by omega⟩ := by
    unfold rt
    rw [dif_neg (by simp; omega), inv_one, mul_one]
  rw [h2]
  unfold gz
  rw [if_pos (isIntegralAdele_mul hMk h1.2), ← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [h1.1]) N

variable [AdeleTopologyProperties k] [AdeleTopologyProperties k']

theorem bound1 (hmat : St_mat) (hfmT : TranslateMeanProperties) (hcmp' : AdelicGLComponentProperties k' n) (hrt : RightTranslationProperties k' n) (X : Dat k k') (h : m ≤ n)
    (hext : ExtensionEmbeddingProperties X.toExt h)
    {η : (Ad k')ˣ →* ℂ} {S₁ : Finset (Pl k)} {A : Sys k'} {M₁ : (Ad k)ˣ} {φ : AdelicBoundedContinuous k' n} {V : Submodule ℂ (AdelicBoundedContinuous k' n)} {ε : ℝ}
    {v : (Fin m → EE k) → AdelicBoundedContinuous k' n} {t : Fin m → (Ad k)ˣ} {t' : Fin n → (Ad k')ˣ} {D : (Ad k)ˣ} {D' : (Ad k')ˣ} {S : Finset (Pl k)}
    {r : ℕ} {M : (Ad k)ˣ} {e l : ℕ} {T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n} {P : (Fin m → Ad k) → Prop}
    (st : TestVectorBaseData X h η S₁ A M₁ φ V ε v t t') (ss : PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P)
    (C : ℝ) (hC : 1 ≤ C) (M₀' : (Ad k')ˣ) (N N' : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (HB : ∀ (w : AdelicBoundedContinuous k' n) (M₂ : (Ad k')ˣ) (p : ℕ) (y o : G k' n) (t : Fin n → (Ad k')ˣ), IsInvariantRationalUnipotentFromRow n w → IsSmoothVector₃ w → IsIntegralAdele₂ M₂.val →
      Lev Set.univ M₂ w → Uni y → o ∈ BoundedEntriesSet₂ C → ‖co X.c p w (y * dg t * o)‖ ≤
        B * (‖w‖ + pN N' w) * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, gz N (M₀' * M₂) (rt t i).val)
    (Kv Cp : ℝ) (hKv : ∀ x, ‖v x‖ ≤ Kv) (hCp : ∀ x, pN N' (v x) ≤ Cp) (N₀ : ℕ) (hN₀ : N₀ ≠ 0)
    (hc1 : IsIntegralAdele₂ ((N₀ : Ad k') * (M₀'⁻¹).val))
    (hc2 : IsIntegralAdele₂ ((N₀ : Ad k') * (M₀'⁻¹ * (if hm : m < n then t' ⟨m, hm⟩ else 1)).val))
    (p : ℕ) (x : Fin m → EE k) (y o : G k m) (s : Fin m → (Ad k)ˣ) (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C) :
    ‖co X.c p (T (v x)) (X.j h (y * dg s * o) * tau m t')‖ ≤
      B * (Kv + Cp) * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N (natCastIdele k N₀ hN₀ * M ^ e) (rt s i).val := by
  have hw := smooth_bound_level_of_average hfmT hcmp' hrt X h hext st ss x
  have e1 : X.j h (y * dg s * o) * tau m t' = X.j h y * dg (sp X.ι s t') * X.j h o := by
    rw [map_mul, map_mul, mul_assoc]
    have a1 : X.j h o * tau m t' = tau m t' * X.j h o := up_comm hmat h _ t'
    have a2 : X.j h (dg s) * tau m t' = dg (sp X.ι s t') := blockEmbedding_map_diagonal_mul_diagonal hmat h X.ι s t'
    rw [a1, ← mul_assoc, mul_assoc (X.j h y), a2]
  rw [e1]
  have b := HB (T (v x)) (X.ιu (M ^ e)) p (X.j h y) (X.j h o) (sp X.ι s t') hw.1 hw.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2
    (uni_up hmat h X.ι y hy) (hext.om C hC o ho)
  have htm : pinf (if hm : m < n then t' ⟨m, hm⟩ else 1 : (Ad k')ˣ).val = 1 := by
    split_ifs with hm
    · exact (ss.base ⟨m, hm⟩).1
    · rw [Units.val_one, map_one]
  refine b.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hw.2.2.2.1.trans (hKv x)) ((hw.2.2.1 N').trans (hCp x))) hB) ?_
    (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _)
    (mul_nonneg hB (add_nonneg ((norm_nonneg _).trans (hKv x)) ((smoothSeminorm_nonneg _ _).trans (hCp x)))))
  refine (prod_pad h (fun i => gz N (M₀' * X.ιu (M ^ e)) (rt (sp X.ι s t') i).val) (fun j => p ≤ j ∧ j + 1 < n)
    (fun _ => decayWeight_nonneg₃ _ _ _) (fun _ => gauge_gz_le_one _ _ _)).trans ?_
  refine Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i hi => ?_
  obtain ⟨c, hc, hr⟩ := exists_rt_sp_castLE_eq_map_rt_mul h X.ι s t' i (Finset.mem_filter.1 hi).2.2
  rw [hr]
  refine gauge_extension_le_gauge X.toExt hext.itg N N₀ hN₀ M₀' (M ^ e) (rt s i) c ?_ ?_
  · rcases hc with rfl | rfl
    · rw [Units.val_one, map_one]
    · have := congrArg pinf (Units.inv_mul (if hm : m < n then t' ⟨m, hm⟩ else 1 : (Ad k')ˣ))
      rwa [map_mul, htm, mul_one, map_one] at this
  · rcases hc with rfl | rfl
    · rwa [inv_one, mul_one]
    · rwa [inv_inv]

end GeneralLinearForms.Proofs₂.TestFunctionGauge
