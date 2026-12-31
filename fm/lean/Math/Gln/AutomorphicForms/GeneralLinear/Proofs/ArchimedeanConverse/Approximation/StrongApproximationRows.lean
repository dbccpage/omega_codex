import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.RowNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.StrongApproximationRows
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.GluingRowFunction (norm_vecMul_eq_of_mem_integralGL)
open GeneralLinearForms.Proofs₂.ApproximationAtFinitePlaces (um near_one)
open GeneralLinearForms.Proofs₂.GluingReduction (ex_min)
open GeneralLinearForms.Proofs₂.ApproximationRowNorms (norm_add_le_max_adicCompletion_vec iso norm_vecMul_le_mul_sum real_lt)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def ch (u : Pl k) : k →+* u.adicCompletion k := (pv u).comp (algebraMap k (Ad k))

theorem localMaps_apply_eq (u : Pl k) (x : k) : cv u x = ch u x := rfl

theorem ex_g (T : Finset (Pl k)) (M : (Ad k)ˣ) (h : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k)) :
    ∃ g : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k), (∀ u ∈ T, ∀ x : Fin m → u.adicCompletion k, x ᵥ* (g u).val = pv u M.val • x ∧
      (g u)⁻¹.val *ᵥ x = pv u (M⁻¹).val • x) ∧ ∀ u ∉ T, g u = h u := by
  refine ⟨fun u => if u ∈ T then Units.map (Matrix.scalar (Fin m)).toMonoidHom (Units.map (pv u).toMonoidHom M) else h u, fun u hu x => ?_, fun u hu => if_neg hu⟩
  simp only [if_pos hu]
  refine ⟨?_, ?_⟩
  · funext j
    show (x ᵥ* Matrix.scalar (Fin m) (pv u M.val)) j = _
    simp [Matrix.scalar_apply, Matrix.vecMul_diagonal, mul_comm]
  · funext j
    show (Matrix.scalar (Fin m) (pv u (M⁻¹).val) *ᵥ x) j = _
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem sub_le (hb : AdeleComponentProperties k) (u : Pl k) (a b : Fin m → u.adicCompletion k) (c : ℝ) (ha : ‖a‖ ≤ c) (hb' : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max_adicCompletion_vec hb u a (-b)).trans (max_le ha (by rwa [norm_neg]))

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → PrimitiveVectorApproximation → St_lin → ArchimedeanConverse.St_sr := by
  intro hbas hcmp hapv hlin k _ _ m T M h r d hm hT hM hh hr hd hmax
  have hb := hbas k
  have C := hcmp k m
  have hMne : ∀ v, pv v M.val ≠ 0 := fun v h0 => by
    have : pv v M.val * pv v (M⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h0, zero_mul] at this; exact zero_ne_one this
  have hMi : ∀ v, pv v (M⁻¹).val = (pv v M.val)⁻¹ := fun v =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
  have hMp : ∀ v, 0 < ‖pv v M.val‖ := fun v => norm_pos_iff.2 (hMne v)
  have e2 : ∀ v, ‖pv v (M ^ 2).val‖ = ‖pv v M.val‖ ^ 2 := fun v => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  have hM2 : ∀ v ∈ T, ‖pv v M.val‖ ^ 2 < ‖pv v M.val‖ := fun v hv => by
    have := hM v hv; have h0 := hMp v; nlinarith
  obtain ⟨t₀, ht₀⟩ := hT
  have hDT : ∀ u ∈ T, ‖cv u d‖ = 1 := fun u hu =>
    near_one hb u _ (lt_of_le_of_lt (hd u hu) (by rw [e2]; exact (hM2 u hu).trans (hM u hu)))
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := hDT t₀ ht₀
    rw [localMaps_apply_eq, map_zero, norm_zero] at this
    exact zero_ne_one this
  have hDne : ∀ u, cv u d ≠ 0 := fun u => by rw [localMaps_apply_eq]; exact (map_ne_zero _).2 hd0
  have hDp : ∀ u, 0 < ‖cv u d‖ := fun u => norm_pos_iff.2 (hDne u)
  have hDle : ∀ u ∉ T, ‖cv u d‖ ≤ 1 := fun u hu => (le_max_right _ _).trans_eq (hmax u hu)
  have hrle : ∀ u ∉ T, ‖cw u r ᵥ* (h u).val‖ ≤ 1 := fun u hu => (le_max_left _ _).trans_eq (hmax u hu)
  have f1 : {u : Pl k | ¬ h u ∈ KO u m}.Finite := hh
  have f2 : {u : Pl k | ¬ ‖pv u (algebraMap k (Ad k) d⁻¹)‖ ≤ 1}.Finite := hb.ae _
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), S = T ∪ f1.toFinset ∪ f2.toFinset := ⟨_, rfl⟩
  have hTS : T ⊆ S := fun v hv => by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hKS : ∀ u ∉ S, h u ∈ KO u m := fun u hu => by
    by_contra hc
    exact hu (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (f1.mem_toFinset.2 hc)))
  have hD1 : ∀ u ∉ S, ‖cv u d‖ = 1 := by
    intro u hu
    have h2 : ‖ch u d⁻¹‖ ≤ 1 := by
      by_contra hc
      exact hu (by rw [hS]; exact Finset.mem_union_right _ (f2.mem_toFinset.2 hc))
    rw [map_inv₀, norm_inv, ← localMaps_apply_eq] at h2
    exact le_antisymm (hDle u fun h => hu (hTS h)) ((inv_le_one₀ (hDp u)).1 h2)
  obtain ⟨j0⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ∀ u : Pl k, Fin m → u.adicCompletion k, (∀ u ∈ T, x u = Pi.single j0 (pv u M.val)) ∧
      (∀ u ∉ T, ‖cv u d‖ < 1 → x u = cw u r) ∧ ∀ u ∉ T, ¬ ‖cv u d‖ < 1 → x u ᵥ* (h u).val = Pi.single j0 1 := by
    refine ⟨fun u => if u ∈ T then Pi.single j0 (pv u M.val) else if ‖cv u d‖ < 1 then cw u r else Pi.single j0 1 ᵥ* (h u)⁻¹.val,
      fun u hu => by simp only [if_pos hu], fun u hu hl => by simp only [if_neg hu, if_pos hl], fun u hu hl => ?_⟩
    simp only [if_neg hu, if_neg hl]
    rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
  obtain ⟨Y, hYd⟩ : ∃ Y : Pl k → ℝ, ∀ v, Y v = ∑ i, ∑ j, ‖(h v).val i j‖ := ⟨_, fun _ => rfl⟩
  have hY0 : ∀ v, 0 ≤ Y v := fun v => by rw [hYd]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨ε, hε, hεle⟩ := ex_min S (fun v => min (‖pv v M.val‖ ^ 2) (‖cv v d‖ / (2 * (1 + Y v)))) fun v _ =>
    lt_min (pow_pos (hMp v) 2) (div_pos (hDp v) (by have := hY0 v; positivity))
  obtain ⟨ξ, ξ1, ξ2⟩ := hapv k m S x ε hm hε ⟨t₀, hTS ht₀, by
    rw [hx1 t₀ ht₀]
    intro h0
    have := congrFun h0 j0
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact hMne t₀ this⟩
  have hS1 : ∀ u ∈ S, ‖(cw u ξ - x u) ᵥ* (h u).val‖ < ‖cv u d‖ := by
    intro v hv
    have h1 := (ξ1 v hv).trans ((hεle v hv).trans (min_le_right _ _))
    calc _ ≤ ‖cw v ξ - x v‖ * Y v := by rw [hYd]; exact norm_vecMul_le_mul_sum hb v _ _
      _ ≤ ‖cv v d‖ / (2 * (1 + Y v)) * Y v := mul_le_mul_of_nonneg_right h1 (hY0 v)
      _ < ‖cv v d‖ := real_lt _ _ (hDp v) (hY0 v)
  have hTn : ∀ u ∈ T, ‖cw u ξ‖ = ‖pv u M.val‖ := by
    intro u hu
    have h1 := (ξ1 u (hTS hu)).trans ((hεle u (hTS hu)).trans (min_le_left _ _))
    have hxn : ‖x u‖ = ‖pv u M.val‖ := by rw [hx1 u hu, Pi.norm_single]
    have e : cw u ξ = x u + (cw u ξ - x u) := by abel
    rw [e, iso hb u _ _ (by rw [hxn]; exact lt_of_le_of_lt h1 (hM2 u hu)), hxn]
  have A : ∀ u ∉ T, ‖cw u ξ ᵥ* (h u).val‖ = 1 := by
    intro u hu
    by_cases huS : u ∈ S
    · have dec : cw u ξ ᵥ* (h u).val = x u ᵥ* (h u).val + (cw u ξ - x u) ᵥ* (h u).val := by
        rw [← add_vecMul]; congr 1; abel
      have hxn : ‖x u ᵥ* (h u).val‖ = 1 := by
        by_cases hl : ‖cv u d‖ < 1
        · rw [hx2 u hu hl]
          rcases max_eq_iff.1 (hmax u hu) with h1 | h1
          · exact h1.1
          · exact absurd h1.1 hl.ne
        · rw [hx3 u hu hl, Pi.norm_single, norm_one]
      rw [dec, iso hb u _ _ (by rw [hxn]; exact (hS1 u huS).trans_le (hDle u hu)), hxn]
    · rw [norm_vecMul_eq_of_mem_integralGL hb C u _ (hKS u huS), ξ2 u huS]
  have B : ∀ u ∉ T, ‖(cw u ξ - cw u r) ᵥ* (h u).val‖ ≤ ‖cv u d‖ := by
    intro u hu
    by_cases hl : ‖cv u d‖ < 1
    · have huS : u ∈ S := by
        by_contra hc
        rw [hD1 u hc] at hl
        exact lt_irrefl _ hl
      have := hS1 u huS
      rw [hx2 u hu hl] at this
      exact this.le
    · rw [sub_vecMul, le_antisymm (hDle u hu) (not_lt.1 hl)]
      exact sub_le hb u _ _ 1 (A u hu).le (hrle u hu)
  obtain ⟨r', hr'⟩ : ∃ r' : Fin m → k, ∀ a, r' a = d⁻¹ * (ξ a - r a) := ⟨_, fun _ => rfl⟩
  have hr'' : r + d • r' = ξ := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr', mul_inv_cancel_left₀ hd0]
    ring
  have hcw : ∀ u, cw u r' = (cv u d)⁻¹ • (cw u ξ - cw u r) := fun u => by
    funext a
    show ch u (r' a) = (ch u d)⁻¹ * (ch u (ξ a) - ch u (r a))
    rw [hr', map_mul, map_inv₀, map_sub]
  obtain ⟨g, hg1, hg2⟩ := ex_g T M h
  have hrT : ∀ u ∈ T, ‖cw u r‖ ≤ ‖pv u M.val‖ := fun u hu =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ((hr u hu a).trans_eq (e2 u)).trans (hM2 u hu).le
  obtain ⟨b, hb1, hb2⟩ := hlin k m g ξ (1 - d) (by
      filter_upwards [hh, T.finite_toSet.compl_mem_cofinite] with u h1 h2
      rw [hg2 u h2]; exact h1) (fun u => by
    by_cases hu : u ∈ T
    · rw [(hg1 u hu _).1, norm_smul, hTn u hu, ← sq, ← e2]
      have e : cv u (1 - d) = -(cv u d - 1) := by
        simp only [localMaps_apply_eq, map_sub, map_one]; ring
      rw [e, norm_neg]
      exact hd u hu
    · rw [hg2 u hu, A u hu]
      have e : cv u (1 - d) = 1 + -cv u d := by
        simp only [localMaps_apply_eq, map_sub, map_one]; ring
      rw [e]
      exact (um hb u _ _).trans (max_le (by rw [norm_one]) (by rw [norm_neg]; exact hDle u hu)))
  refine ⟨r', b, fun u hu a => ?_, fun u hu a => ?_, fun u hu a => ?_, fun u hu => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (norm_le_pi_norm (cw u r') a).trans ?_
    rw [hcw, norm_smul, norm_inv, hDT u hu, inv_one, one_mul]
    exact sub_le hb u _ _ _ (hTn u hu).le (hrT u hu)
  · refine (norm_le_pi_norm (cw u b) a).trans ?_
    have := hb1 u
    rw [(hg1 u hu _).2, hMi, norm_smul, norm_inv, inv_mul_le_iff₀ (hMp u), mul_one] at this
    exact this
  · rw [hr'']
    exact (norm_le_pi_norm (cw u ξ) a).trans_eq (hTn u hu)
  · rw [hcw, smul_vecMul, norm_smul, norm_inv, inv_mul_le_iff₀ (hDp u), mul_one]
    exact B u hu
  · rw [hr'']; exact (A u hu).le
  · have := hb1 u
    rwa [hg2 u hu] at this
  · rw [hr'', hb2]; ring

end GeneralLinearForms.Proofs₂.StrongApproximationRows
