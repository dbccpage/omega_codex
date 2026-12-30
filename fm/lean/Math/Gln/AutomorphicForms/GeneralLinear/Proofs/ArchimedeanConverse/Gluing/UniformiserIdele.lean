import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingUniformiserIdele
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem rowFunction_congr (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) {c c' : (Ad k)ˣ} (h : ∀ u ∉ T, ‖pv u c.val‖ = ‖pv u c'.val‖) (y : G k n) : TranslateValueAtContent T M A c y = TranslateValueAtContent T M A c' y := by
  have hP : (fun γ : GL (Fin n) k => Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) c) = fun γ => Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) c' := by
    funext γ
    refine propext (and_congr_right fun _ => ⟨fun hc u hu => (hc u hu).trans (h u hu), fun hc u hu => (hc u hu).trans (h u hu).symm⟩)
  have key : ∀ (P Q : GL (Fin n) k → Prop), P = Q → (if h : ∃ γ, P γ then A (rat h.choose * y) else 0) = if h : ∃ γ, Q γ then A (rat h.choose * y) else 0 := by
    rintro P Q rfl; rfl
  exact key _ _ hP

theorem exUnif (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem ex_t (hb : AdeleComponentProperties k) (u : Pl k) : ∃ t : (Ad k)ˣ, ‖pv u t.val‖ = (q u)⁻¹ ∧ ∀ v ≠ u, ‖pv v t.val‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exUnif u
  have hn : ‖ϖ.val‖ = (q u)⁻¹ := by
    have := ((hb.nrm u ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  let f : ∀ v : Pl k, v.adicCompletion k := fun v => if h : v = u then h ▸ ϖ.val else 1
  let f' : ∀ v : Pl k, v.adicCompletion k := fun v => if h : v = u then h ▸ (ϖ⁻¹).val else 1
  have hfu : f u = ϖ.val := by simp [f]
  have hfu' : f' u = (ϖ⁻¹).val := by simp [f']
  have hfv : ∀ v ≠ u, f v = 1 := fun v hv => by simp [f, hv]
  have hfv' : ∀ v ≠ u, f' v = 1 := fun v hv => by simp [f', hv]
  have hae : ∀ᶠ v in cofinite, v ≠ u := (Set.finite_singleton u).compl_mem_cofinite
  obtain ⟨z, z1, z2⟩ := hb.ex 1 f (hae.mono fun v hv => by rw [hfv v hv, norm_one])
  obtain ⟨z', z1', z2'⟩ := hb.ex 1 f' (hae.mono fun v hv => by rw [hfv' v hv, norm_one])
  have hm : z * z' = 1 := hb.ext _ _ (by rw [map_mul, z1, z1', mul_one, map_one]) fun v => by
    rw [map_mul, z2, z2', map_one]
    by_cases hv : v = u
    · subst hv; rw [hfu, hfu', ← Units.val_mul, mul_inv_cancel, Units.val_one]
    · rw [hfv v hv, hfv' v hv, mul_one]
  refine ⟨⟨z, z', hm, by rw [mul_comm]; exact hm⟩, ?_, fun v hv => ?_⟩
  · show ‖pv u z‖ = _; rw [z2, hfu, hn]
  · show ‖pv v z‖ = _; rw [z2, hfv v hv, norm_one]

theorem ex_e (hb : AdeleComponentProperties k) (u : Pl k) (r : (Ad k)ˣ) : ∃ e : ℤ, ‖pv u r.val‖ = (q u)⁻¹ ^ e := by
  have hne : pv u r.val ≠ 0 := by
    intro h
    have : pv u r.val * pv u (r⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h, zero_mul] at this; exact zero_ne_one this
  have hv : Valued.v (pv u r.val) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v (pv u r.val) = WithZero.exp (-j) := ⟨-(WithZero.log (Valued.v (pv u r.val))), by rw [neg_neg, WithZero.exp_log hv]⟩
  exact ⟨j, by rw [((hb.nrm u _).2.1 j).1 hj, _root_.inv_zpow']⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ArchimedeanConverse.CongruenceTranslatePrescribedContent → ContentFunctionRules → St_ind := by
  intro hbas _ _ _ k _ _ m T M A _ _ _ _ _ step c c' y
  have hb := hbas k
  choose t ht1 ht2 using ex_t hb
  have s1 : ∀ u ∉ T, ∀ c : (Ad k)ˣ, TranslateValueAtContent T M A (c * t u) y = TranslateValueAtContent T M A c y := fun u hu c =>
    step u hu c (c * t u) y ⟨by rw [Units.val_mul, map_mul, norm_mul, ht1, div_eq_mul_inv], fun v hv => by rw [Units.val_mul, map_mul, norm_mul, ht2 u v hv, mul_one]⟩
  have s2 : ∀ u ∉ T, ∀ (j : ℤ) (c : (Ad k)ˣ), TranslateValueAtContent T M A (c * t u ^ j) y = TranslateValueAtContent T M A c y := by
    intro u hu j
    induction j using Int.induction_on with
    | zero => intro c; simp
    | succ i ih => intro c; rw [_root_.zpow_add_one, ← mul_assoc, s1 u hu, ih]
    | pred i ih =>
      intro c
      rw [← s1 u hu (c * t u ^ (-(i : ℤ) - 1)), mul_assoc, ← _root_.zpow_add_one, sub_add_cancel, ih]
  obtain ⟨r, rfl⟩ : ∃ r, c' = c * r := ⟨c⁻¹ * c', by group⟩
  choose e he using fun u => ex_e hb u r
  have hfin : {u : Pl k | ¬ (‖pv u r.val‖ ≤ 1 ∧ ‖pv u (r⁻¹).val‖ ≤ 1)}.Finite := (hb.ae r.val).and (hb.ae (r⁻¹).val)
  have hone : ∀ u, u ∉ hfin.toFinset → ‖pv u r.val‖ = 1 := by
    intro u hu
    have hu' : ‖pv u r.val‖ ≤ 1 ∧ ‖pv u (r⁻¹).val‖ ≤ 1 := by
      by_contra hc; exact hu (by simpa using hc)
    have hm : ‖pv u r.val‖ * ‖pv u (r⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    refine le_antisymm hu'.1 ?_
    by_contra hc
    have hc' : ‖pv u r.val‖ < 1 := not_le.1 hc
    have : ‖pv u r.val‖ * ‖pv u (r⁻¹).val‖ < 1 := by
      calc _ ≤ ‖pv u r.val‖ * 1 := mul_le_mul_of_nonneg_left hu'.2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hc'
    linarith
  set F : Finset (Pl k) := hfin.toFinset.filter (· ∉ T) with hF
  have s3 : ∀ (s : Finset (Pl k)), (∀ u ∈ s, u ∉ T) → ∀ c : (Ad k)ˣ, TranslateValueAtContent T M A (c * ∏ u ∈ s, t u ^ e u) y = TranslateValueAtContent T M A c y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ c; simp
    | insert a s ha ih =>
      intro hs c
      rw [Finset.prod_insert ha, ← mul_assoc, ih (fun u hu => hs u (Finset.mem_insert_of_mem hu)), s2 a (hs a (Finset.mem_insert_self _ _))]
  have hnorm : ∀ v ∉ T, ‖pv v (∏ u ∈ F, t u ^ e u : (Ad k)ˣ).val‖ = ‖pv v r.val‖ := by
    intro v hv
    have e1 : ‖pv v (∏ u ∈ F, t u ^ e u : (Ad k)ˣ).val‖ = ∏ u ∈ F, ‖pv v (t u).val‖ ^ e u := by
      rw [Units.coe_prod, map_prod, norm_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hz : pv v (t u ^ e u : (Ad k)ˣ).val = ((Units.map (pv v).toMonoidHom (t u)) ^ e u : (v.adicCompletion k)ˣ).val := by
        rw [← map_zpow]; rfl
      rw [hz, Units.val_zpow_eq_zpow_val, norm_zpow]; rfl
    rw [e1]
    by_cases hvF : v ∈ F
    · rw [Finset.prod_eq_single v (fun u _ huv => by rw [ht2 u v (Ne.symm huv), _root_.one_zpow]) (fun h => absurd hvF h), ht1, he v]
    · rw [Finset.prod_eq_one fun u hu => by
        have : v ≠ u := fun h => hvF (h ▸ hu)
        rw [ht2 u v this, _root_.one_zpow]]
      refine (hone v fun h => hvF ?_).symm
      rw [hF, Finset.mem_filter]; exact ⟨h, hv⟩
  rw [← s3 F (fun u hu => (Finset.mem_filter.1 hu).2) c]
  refine rowFunction_congr T M A (fun u hu => ?_) y
  rw [Units.val_mul, map_mul, norm_mul, Units.val_mul, map_mul, norm_mul, hnorm u hu]

end GeneralLinearForms.Proofs₂.GluingUniformiserIdele
