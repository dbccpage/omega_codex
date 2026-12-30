import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
open Base GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation
namespace Bump
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def K0G (u : Pl k) (m : ℕ) (τ : u.adicCompletion k) : Subgroup (AdicGeneralLinear u m) :=
  have : IsUltrametricDist (u.adicCompletion k) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y => (((adelic_analysis_basis_statement k).nrm u x).2.2 y).2
  have ko := (adelicAnalysis_aux_three_holds k m).ko u
  have t := norm_nonneg τ
  { carrier := K0 u m τ
    one_mem' := ⟨one_mem _, fun b hb => by
      obtain _ | l := m
      · omega
      rw [GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂, Units.val_one, one_apply_ne (Fin.ne_of_gt (by rw [Fin.lt_def, Fin.val_last]; omega))]; simp⟩
    mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun b hb => by
      obtain _ | l := m
      · omega
      simp only [K0, GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂, Set.mem_ofPred_eq] at hx hy ⊢
      rw [Units.val_mul, mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg t fun c _ => ?_
      rw [norm_mul]
      by_cases e : c = Fin.last l
      · subst e; exact (mul_le_of_le_one_left (norm_nonneg _) ((ko _).1 hx.1 _ _).1).trans (hy.2 b hb)
      · exact (mul_le_of_le_one_right (norm_nonneg _) ((ko _).1 hy.1 _ _).1).trans (hx.2 c (by have := Fin.val_lt_last e; omega))⟩
    inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun b hb => by
      obtain _ | l := m
      · omega
      simp only [K0, GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂, Set.mem_ofPred_eq] at hx ⊢
      have K := (ko _).1 hx.1
      have s (d) : ‖∑ c : Fin l, x.val (.last l) c.castSucc * x.inv c.castSucc d‖ ≤ ‖τ‖ :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg t fun c _ => by
          rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (K _ _).2).trans (hx.2 _ (by simp))
      have e (d) := congrFun (congrFun x.val_inv (.last l)) d
      simp only [mul_apply, Fin.sum_univ_castSucc] at e
      have e1 := e (.last l)
      have e2 := e b
      rw [one_apply_eq] at e1
      rw [one_apply_ne (Fin.ne_of_gt (by rw [Fin.lt_def, Fin.val_last]; omega))] at e2
      have : x⁻¹.val (.last l) b = x.inv (.last l) b * (∑ c : Fin l, x.val (.last l) c.castSucc * x.inv c.castSucc (.last l)) +
          -x.inv (.last l) (.last l) * ∑ c : Fin l, x.val (.last l) c.castSucc * x.inv c.castSucc b := by
        change x.inv _ _ = _
        linear_combination (-x.inv (.last l) b) * e1 + x.inv (.last l) (.last l) * e2
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (K _ _).2).trans (s _)
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_neg]; exact (K _ _).2)).trans (s _)⟩ }

lemma open_K0 (u : Pl k) {τ : u.adicCompletion k} (h : τ ≠ 0) : IsOpen ((K0G u m τ).comap (gv u) : Set (G k m)) := by
  have C := adelicAnalysis_aux_three_holds k m
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have e : ∀ᶠ y : G k m in 𝓝 1, ∀ a b, ‖((gv u y).val - 1) a b‖ < ‖τ‖ := by
    simp only [eventually_all]
    intro a b
    have c : Continuous fun y : G k m => ‖((gv u y).val - 1) a b‖ :=
      (((Units.continuous_val.comp (C.cont.2.2 u)).sub continuous_const).matrix_elem a b).norm
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  filter_upwards [e, C.opn 1 1 one_pos] with y h1 h2
  refine ⟨(h2.2.2 u).1, fun b hb => ?_⟩
  obtain _ | l := m
  · omega
  have := h1 (.last l) b
  rw [Matrix.sub_apply, one_apply_ne (Fin.ne_of_gt (by rw [Fin.lt_def, Fin.val_last]; omega)), sub_zero] at this
  rw [GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂]; exact this.le

def CongruenceGroup (T : Finset (Pl k)) (M : (Ad k)ˣ) : Subgroup (G k m) where
  carrier := {y | Cong T M y}
  one_mem' := cong_one T M
  mul_mem' := cong_mul (adelicAnalysis_aux_three_holds k m) T M _ _
  inv_mem' := cong_inv (adelic_analysis_basis_statement k) T M _

lemma isOpen_integralAtPlaces (S : Finset (Pl k)) : IsOpen (IntegralAtPlacesSubgroup m S : Set (G k m)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((adelicAnalysis_aux_three_holds k m).opn 1 1 one_pos) fun _ h => (mem_integralAtPlacesSubgroup S).2 fun v _ => (h.2.2 v).1)

lemma near_zero {x : G k m} : Near Set.univ 0 1 x ↔ glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m := by
  rw [near_one, norm_le_zero_iff, sub_eq_zero, Units.val_eq_one]

lemma cpt_K [AdeleTopologyProperties k] : IsCompact {x : G k m | glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m} := by
  have C := adelicAnalysis_aux_three_holds k m
  refine ((reduction_theory_aux_two k m).cpt 1).of_isClosed_subset ((isClosed_eq C.cont.1 continuous_const).inter ?_) fun x h a b => ?_
  · have : {x : G k m | ∀ v, gv v x ∈ KO v m} = ⋂ v : Pl k, (IntegralAtPlacesSubgroup m {v} : Set (G k m)) := by ext; simp [mem_integralAtPlacesSubgroup]
    exact (congrArg IsClosed this).mpr (isClosed_iInter fun v => Subgroup.isClosed_of_isOpen _ (isOpen_integralAtPlaces _))
  · have K v := (C.ko v _).1 (h.2 v) a b
    have e1 : pinf (x.val a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b := congrArg (·.val a b) h.1
    have e2 : pinf (x.inv a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b := congrArg (·.inv a b) h.1
    have l : ‖(1 : Matrix (Fin m) (Fin m) (EE k)) a b‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    exact ⟨⟨e1 ▸ l, fun v => (K v).1⟩, e2 ▸ l, fun v => (K v).2⟩

lemma vol [AdeleTopologyProperties k] (S : Finset (Pl k)) {Ω : Set (G k m)} (hΩ : IsCompact Ω) : ∃ C : ℝ, ∀ U : Subgroup (G k m), IsOpen (U : Set (G k m)) → (∀ y, off S y ∈ U) → U ≤ IntegralAtPlacesSubgroup m S →
    U.relIndex (IntegralAtPlacesSubgroup m S) * (Measure.haar : Measure (G k m)).real (Ω ∩ U) ≤ C := by
  let A := ({x : G k m | glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m} * Ω) ∩ IntegralAtPlacesSubgroup m S
  have hA : IsCompact A := (cpt_K.mul hΩ).inter_right (Subgroup.isClosed_of_isOpen _ (isOpen_integralAtPlaces S))
  have st (x y) (h : glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m) (hy : y ∈ A) : x * y ∈ A := by
    obtain ⟨⟨a, ha, b, hb, rfl⟩, e⟩ := hy
    exact ⟨⟨x * a, ⟨by simp [h.1, ha.1], fun v => by rw [map_mul]; exact mul_mem (h.2 v) (ha.2 v)⟩, b, hb, mul_assoc _ _ _⟩, mul_mem ((mem_integralAtPlacesSubgroup S).2 fun v _ => h.2 v) e⟩
  refine ⟨(Measure.haar : Measure (G k m)).real A, fun U ho hU hle => ?_⟩
  have := (idx S U ho hU hle).2 ℝ (A.indicator 1) ((integrable_indicator_iff hA.measurableSet).2 (integrableOn_const hA.measure_lt_top.ne))
    (fun y h => (Set.mem_of_indicator_ne_zero h).2) fun x y h1 h2 => by
      have h := near_zero.1 (near_of_on S h1 h2)
      have : x * y ∈ A ↔ y ∈ A := ⟨fun e => by simpa using st x⁻¹ _ ⟨by simp [h.1], fun v => by rw [map_inv]; exact inv_mem (h.2 v)⟩ e, st x y h⟩
      simp [Set.indicator, this]
  rw [integral_indicator_one hA.measurableSet, integral_indicator_one hA.measurableSet, measureReal_restrict_apply hA.measurableSet, smul_eq_mul] at this
  rw [this]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x h => ⟨⟨⟨1, by simp, x, h.1, one_mul x⟩, hle h.2⟩, h.2⟩)
    ((measure_mono Set.inter_subset_left).trans_lt hA.measure_lt_top).ne) (Nat.cast_nonneg _)

end Bump
open Bump

theorem s_bump (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_bump k := by
  intro n m D M ε β Ω hM hβ hΩ
  obtain ⟨βc, βs, βb, -, βi, βn⟩ := hβ
  have uS : D.u ∈ D.S := (Finset.mem_sdiff.1 D.sets.2.2.1).1
  obtain ⟨C, hC⟩ := vol {D.u} hΩ
  obtain ⟨B, hB⟩ := βc.bounded_above_of_compact_support βs
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  let U₁ : Subgroup (G k m) := CongruenceGroup (D.S.erase D.u) M
  refine ⟨U₁.relIndex (IntegralAtPlacesSubgroup m D.S) * C * B, fun τ h0 _ => ?_⟩
  let W : Subgroup (G k m) := (K0G D.u m τ).comap (gv D.u)
  have Wo : IsOpen (W : Set (G k m)) := open_K0 D.u h0
  have W1 (S : Finset (Pl k)) (h : D.u ∈ S) y : off S y ∈ W := by
    rw [Subgroup.mem_comap, localComponent_off, ite_eq_left h]; exact one_mem _
  have Wl : W ≤ IntegralAtPlacesSubgroup m {D.u} := fun y h => (mem_integralAtPlacesSubgroup _).2 (by simpa using h.1)
  let U := U₁ ⊓ W
  have Uo : IsOpen (U : Set (G k m)) := (clopen (adelicAnalysis_aux_three_holds k m) _ M).isOpen.inter Wo
  have U1 y : off D.S y ∈ U := ⟨fun v hv => by rw [localComponent_off, ite_eq_left (Finset.mem_of_mem_erase hv)]; exact ⟨one_mem _, by simp⟩, W1 _ uS y⟩
  have Ul : U ≤ IntegralAtPlacesSubgroup m D.S := fun y h => (mem_integralAtPlacesSubgroup _).2 fun v hv => by
    by_cases e : v = D.u
    exacts [e ▸ h.2.1, (h.1 v (Finset.mem_erase.2 ⟨e, hv⟩)).1]
  obtain ⟨-, I⟩ := idx D.S U Uo U1 Ul
  set N := U.relIndex (IntegralAtPlacesSubgroup m D.S) with hN
  have sup y (h : β y ≠ 0) : y ∈ IntegralAtPlacesSubgroup m D.S := (mem_integralAtPlacesSubgroup _).2 fun v _ => (((βn y).2 h).1.2.2 v).1
  have lft x y (h1 : IsTrivialOffPlaces D.S x) (h2 : x ∈ IntegralAtPlacesSubgroup m D.S) : β (x * y) = β y := (βb x y (near_of_on _ h1 h2)).1
  have βI : Integrable β .haar := βc.integrable_of_hasCompactSupport βs
  refine ⟨(U : Set (G k m)).indicator fun x => (N : ℝ) • β x, N * B, IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen Uo, Uo⟩ (by fun_prop), fun x => ?_, ?_, fun x h => ?_, ?_, fun F Fb hF => ?_⟩
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_smul, Real.norm_natCast]; exact mul_le_mul_of_nonneg_left (hB x) (Nat.cast_nonneg _)
  · simp only [norm_indicator_eq_indicator_norm, norm_smul, Real.norm_natCast]
    rw [integral_indicator Uo.measurableSet, integral_const_mul, ← smul_eq_mul,
      ← I ℝ (fun x => ‖β x‖) βI.norm (fun y h => sup y (norm_ne_zero_iff.1 h)) fun x y a b => by rw [lft x y a b]]
    exact βi
  · have xU := Set.mem_of_indicator_ne_zero h
    rw [Set.indicator_of_mem xU] at h
    exact ⟨((βn x).2 (right_ne_zero_of_smul h)).1, xU.2⟩
  · have l : N ≤ U₁.relIndex (IntegralAtPlacesSubgroup m D.S) * W.relIndex (IntegralAtPlacesSubgroup m {D.u}) := Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul_left _
      (Subgroup.relIndex_le_of_le_right (fun y h => (mem_integralAtPlacesSubgroup _).2 (by simpa using (mem_integralAtPlacesSubgroup _).1 h _ uS)) (idx _ W Wo (W1 _ (by simp)) Wl).1))
    have l' : (N : ℝ) ≤ U₁.relIndex (IntegralAtPlacesSubgroup m D.S) * W.relIndex (IntegralAtPlacesSubgroup m {D.u}) := by exact_mod_cast l
    have c := hC W Wo (W1 _ (by simp)) Wl
    change _ * Measure.haar (Ω ∩ W) ≤ _
    rw [← ofReal_measureReal ((measure_mono Set.inter_subset_left).trans_lt hΩ.measure_lt_top).ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right l' measureReal_nonneg).trans ?_) B0
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)
  · funext (g : G k m)
    have Fc : Continuous (F : G k m → ℂ) := Fb.1
    change ∫ x : G k m, _ * F (g * x) ∂.haar = ∫ x : G k m, β x * F (g * off D.S x) ∂.haar
    rw [I ℂ (fun x => β x * F (g * off D.S x)) ((βc.mul (Fc.comp (continuous_const.mul (cont_off D.S)))).integrable_of_hasCompactSupport βs.mul_right) (fun y h => sup y (left_ne_zero_of_mul h))
      (fun x y a b => by simp only [lft x y a b, map_mul, off_on _ subset_rfl a, one_mul]), ← integral_smul, ← integral_indicator Uo.measurableSet]
    congr 1; ext x
    by_cases e : x ∈ (U : Set (G k m))
    · have P := on_part D.S x
      have yU : x * (off D.S x)⁻¹ ∈ U := mul_mem e (inv_mem (U1 x))
      have := hF _ (g * off D.S x) P.1 yU.1 yU.2
      rw [mul_assoc, ← (comm_off D.S subset_rfl P.1 x).eq, inv_mul_cancel_right] at this
      simp only [Set.indicator_of_mem e, smul_mul_assoc, this]
    · simp [Set.indicator_of_notMem e]

end GeneralLinearForms.Steinberg
