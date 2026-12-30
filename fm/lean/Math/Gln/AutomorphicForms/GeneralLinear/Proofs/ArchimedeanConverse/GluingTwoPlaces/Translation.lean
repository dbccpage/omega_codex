import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Summability
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Smoothing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem exists_matrix_entry_bound {K : Type} [NormedField K] (X : Matrix (Fin n) (Fin n) K) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a b, ‖X a b‖ ≤ A := by
  refine ⟨∑ a, ∑ b, ‖X a b‖, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun a b => ?_⟩
  exact (Finset.single_le_sum (f := fun b => ‖X a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem exists_conj_mem_maximalCompact (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : ∃ ε : ℝ, 0 < ε ∧
    ∀ p : GL (Fin n) (v.adicCompletion k), (∀ a b, ‖(p.val - 1) a b‖ ≤ ε) → (∀ a b, ‖(p⁻¹.val - 1) a b‖ ≤ ε) → x⁻¹ * p * x ∈ KO v n := by
  obtain ⟨A, A0, hA⟩ := exists_matrix_entry_bound x⁻¹.val
  obtain ⟨B, B0, hB⟩ := exists_matrix_entry_bound x.val
  have d0 : 0 < A * B + 1 := add_pos_of_nonneg_of_pos (mul_nonneg A0 B0) one_pos
  have ent : ∀ p : GL (Fin n) (v.adicCompletion k), (∀ a b, ‖(p.val - 1) a b‖ ≤ (A * B + 1)⁻¹) → ∀ a b, ‖(x⁻¹ * p * x).val a b‖ ≤ 1 := by
    intro p hp a b
    have e : (x⁻¹ * p * x).val = 1 + x⁻¹.val * (p.val - 1) * x.val := by
      have : x⁻¹.val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mul_sub, sub_mul, mul_one, this]
      simp
    rw [e, Matrix.add_apply]
    refine (((hb.nrm v _).2.2 _).2).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · have h1 := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_mul_entry_le₃ hb v (x⁻¹.val * (p.val - 1)) x.val (M := A * (A * B + 1)⁻¹) (M' := B)
        (mul_nonneg A0 (inv_nonneg.2 d0.le)) B0
        (fun a b => GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_mul_entry_le₃ hb v _ _ A0 (inv_nonneg.2 d0.le) hA hp a b) hB a b
      refine h1.trans ?_
      rw [mul_right_comm, ← div_eq_mul_inv, div_le_one d0]
      linarith
  refine ⟨_, inv_pos.2 d0, fun p h1 h2 => (C.ko v _).2 fun a b => ⟨ent p h1 a b, ?_⟩⟩
  have : (x⁻¹ * p * x).inv = (x⁻¹ * p⁻¹ * x).val := by
    show ((x⁻¹ * p * x)⁻¹).val = _
    congr 1; group
  rw [this]
  exact ent p⁻¹ h2 a b

theorem fin_min {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ y ∈ s, 0 < f y) : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ s, ε ≤ f y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε, e0, he⟩ := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    refine ⟨min ε (f a), lt_min e0 (hf a (Finset.mem_insert_self _ _)), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (he y h)

theorem modulus_mul₄ {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, mul_one], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, mul_one]

theorem modulus_one₃ (S : Set (Pl k)) : IsModulus₂ S (1 : (Ad k)ˣ) :=
  ⟨by simp, fun v => by simp, fun v _ => by simp⟩

theorem modulus_pow₄ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (j : ℕ) : IsModulus₂ S (M ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact modulus_one₃ S
  | succ j ih => rw [pow_succ]; exact modulus_mul₄ ih h

theorem modulus_mono₄ {S S' : Set (Pl k)} (hs : S ⊆ S') {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ S' M :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v fun h' => hv (hs h')⟩

theorem exM (hb : AdeleComponentProperties k) (T : Finset (Pl k)) (ε : ℝ) (e0 : 0 < ε) : ∃ M : (Ad k)ˣ, IsModulus₂ T M ∧ ∀ v ∈ T, ‖pv v M.val‖ < 1 ∧ ‖pv v M.val‖ ≤ ε := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, modulus_one₃ _, by simp⟩
  | insert v T _ ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨w, hw, hw1⟩ := GeneralLinearForms.Proofs₂.ForcedZeroSmoothing.mod_v' hb v
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e0 hw1
    have hwj : IsModulus₂ (↑(insert v T) : Set (Pl k)) (w ^ (j + 1)) := modulus_pow₄ (modulus_mono₄ (by simp) hw) _
    refine ⟨M * w ^ (j + 1), modulus_mul₄ (modulus_mono₄ (by simp) hM) hwj, fun v' hv' => ?_⟩
    rw [Units.val_mul, map_mul, norm_mul]
    by_cases e : v' = v
    · subst e
      have h1 : ‖pv v' (w ^ (j + 1)).val‖ ≤ ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ := by
        rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, pow_succ]
      have h2 : ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ ≤ ‖pv v' w.val‖ ^ j := mul_le_of_le_one_right (by positivity) hw1.le
      have h3 : ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ < 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw1.le)).trans_lt hw1
      have h4 := hM.2.1 v'
      constructor
      · exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt (h1.trans_lt h3)
      · exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (h1.trans (h2.trans hj.le))
    · have hT : v' ∈ T := (Finset.mem_insert.1 hv').resolve_left e
      have h4 := hwj.2.1 v'
      exact ⟨(mul_le_of_le_one_right (norm_nonneg _) h4).trans_lt (h v' hT).1, (mul_le_of_le_one_right (norm_nonneg _) h4).trans (h v' hT).2⟩

theorem wt_tr (hb : St_base) (hwl : InverseTransposeLongWeylRules) {S : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight S c a) (x : G k m) : IsWhittakerTypeWeight S c fun h => a (h * x) := by
  have C := hb.cmp k m
  obtain ⟨x', h0, h1⟩ := C.ex 1 (fun v => if v ∈ S then gv v x else 1) (by
    filter_upwards [C.ae x] with v hv
    split_ifs
    · exact hv
    · exact one_mem _)
  have := (GeneralLinearForms.Proofs₂.DualWhittakerFunction.main hb hwl k m S c a ha).2 1 x' ⟨h0, fun v hv => by rw [h1, if_neg (by simpa using hv)]⟩
  convert this using 2 with h
  rw [one_mul]
  exact ha.dep _ _ fun v hv => by rw [map_mul, map_mul, h1, if_pos hv]

theorem fam_tr {S : Finset (Pl k)} {c : k} {W : G k n → ℂ} (hW : Fam S c W) (t : G k n) : Fam S c fun x => W (x * t) :=
  ⟨fun g h e1 e2 => hW.1 _ _ (by rw [map_mul, map_mul, e1]) fun v hv => by rw [map_mul, map_mul, e2 v hv],
    fun y g hy h1 => by simpa only [mul_assoc] using hW.2 y (g * t) hy h1⟩

theorem transl [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {sh : G k (m + 1) → ℂ}
    (hK : ∀ κ g, (∀ v ∉ S, gv v κ ∈ KO v (m + 1)) → sh (g * κ) = sh g) (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)
    {g p : G k (m + 1)} {z : G k m} {t t' : G k (m + 1)} (ht : IsGluedAtTwoPlaces u u' g z t) (ht' : IsGluedAtTwoPlaces u u' (p * g) z t')
    (h1 : (gv u (uh z))⁻¹ * (gv u p)⁻¹ * gv u (uh z) ∈ KO u (m + 1)) (h2 : (gv u' (uh z))⁻¹ * (gv u' p)⁻¹ * gv u' (uh z) ∈ KO u' (m + 1))
    (P : G k (m + 1)) : WhittakerProduct₂ w sh (P * t') = WhittakerProduct₂ w sh (P * (p * t)) := by
  refine wd_congr hK w (by simp only [map_mul, ht.inf, ht'.inf]) fun v _ => ?_
  have e : (gv v (P * (p * t)))⁻¹ * gv v (P * t') = (gv v t)⁻¹ * (gv v p)⁻¹ * gv v t' := by
    simp only [map_mul]; group
  rw [e]
  by_cases a : v = u
  · subst a; rw [ht.at1, ht'.at1]; exact h1
  by_cases b : v = u'
  · subst b; rw [ht.at2, ht'.at2]; exact h2
  rw [ht.off v a b, ht'.off v a b, map_mul]
  have : (gv v g)⁻¹ * (gv v p)⁻¹ * (gv v p * gv v g) = 1 := by group
  rw [this]; exact one_mem _

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
