import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Induction
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Transfer
import Gln.GaussianModel.FiniteCovers.CostFunction.Statement

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Filter Real Marks

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

variable {T} in
theorem Marks.isPolynomial_mul {a N φ} (h : T.IsPolynomial a N φ) {c : ℝ} (l : |c| ≤ 1) : T.IsPolynomial a N (c * φ ·) :=
  ⟨fun z b => by grw [abs_mul, l, one_mul, h.bound z b], fun y z b b' => by grw [← mul_sub, abs_mul, l, one_mul, h.lipschitz y z b b'],
    fun z m g m' => have ⟨A, e⟩ := h.coset z m g m'; ⟨(c * A ·), fun u => by simp only [Complex.ofReal_mul, e, Finset.mul_sum, mul_left_comm (c : ℂ)]⟩⟩

variable [P.HasInfinity] (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)] (a : ℕ)

theorem Target.marksFit : T.MarksFit G a := by
  classical
  obtain ⟨_, climbs⟩ := Marks.climbs G T a
  obtain ⟨A, top⟩ := climbs.top
  obtain ⟨K, pK, transfer⟩ := Marks.transfer G T a
  obtain ⟨n₀, transfer⟩ := eventually_atTop.1 transfer
  obtain ⟨E, rounds⟩ := Marks.exists_rounds T a
  obtain ⟨D, centres⟩ := exists_centres Z
  obtain ⟨B, hB⟩ : ∃ B, B = n₀ + D + E + 4000 + ⌈1 + 3 * K⌉₊ := ⟨_, rfl⟩
  refine ⟨10 * A + B + 10, fun ε h n t two long le Ω I _ _ _ _ M φ cΩ cI poly => ?_⟩
  have pε := h.1; have half := h.2; have inv := two_le_inv h
  have small : ε ^ 10 ≤ ε ^ 2 / 256 := by grw [pow_add ε 2 8, pow_le_pow_left₀ pε.le half 8]; linarith
  have square : ε ^ 2 ≤ ε := by nlinarith
  have bB : B ≤ ε⁻¹ ^ B := by grw [← inv, le_two_pow, zpow_natCast]
  have lg : 1 / 2 ≤ log n := by grw [← two]; push_cast; linarith [log_two_gt_d9]
  have big : B / 2 ≤ ε ^ 2 * t := by
    grw [← long, ← pow_le_pow_right₀ (m := 2 + B) (a := ε⁻¹) (by linarith) (by omega), pow_add, ← bB, ← lg]; apply le_of_eq; field_simp
  have Bt : B ≤ t := Nat.cast_le (α := ℝ).1 (by grw [square, half] at big; linarith)
  obtain ⟨s, st, most, ladder⟩ := top (ε ^ 10) ⟨by positivity, by linarith⟩ n t two
    (by grw [← long, ← inv_pow, ← pow_mul]; gcongr; exacts [by linarith, by omega]) (by omega)
  obtain ⟨Ω₀, _, _, M₀, l, Y, -, cheap, -, firm, near⟩ := ladder I
  obtain ⟨N, rfl⟩ := M₀.exists_extend (Lens.fst (B := Ω))
  obtain ⟨ζ, sζ, r⟩ := rounds 1 n one_pos
  replace near := near n le_rfl ζ sζ.1 fun z o => r n (by omega) z (mem_target o).1 (by simpa using (mem_target o).2)
  obtain ⟨c, fine, centre⟩ := centres 2 (200 * n)
  let k (x : Z) (w i) : ℤ := ⌊2 ^ (200 * n : ℤ) * (-2 ^ (-t : ℤ) * φ w i x)⌋
  have err {z} (o : T.B.ψ z ≠ 0) (w i) : Below (-160 * n) (2 ^ (-200 * n : ℤ) * k (c z) w i - -2 ^ (-t : ℤ) * φ w i z) := by
    have b := (mem_target o).2
    have d := centre z (b.trans (by simp))
    have := (Z.abs_pos_sub_le _ _).trans (d.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    have : Below (n + -(200 * n : ℕ)) (φ w i (c z) - φ w i z) := ⟨((poly w i).lipschitz _ _
      (by linarith [abs_sub_abs_le_abs_sub (Z.pos (c z)) (Z.pos z)]) (by linarith)).trans (by grw [d, two_add, zpow_neg, zpow_natCast, zpow_natCast, inv_pow])⟩
    refine (((Below.zpow (-t)).mul this).add ((Below.zpow (-200 * n)).mul (.floor (2 ^ (200 * n : ℤ) * (-2 ^ (-t : ℤ) * φ w i (c z)))))).neg.congr ?_
    simp only [k, neg_mul (200 : ℤ), zpow_neg]; field_simp; ring
  have c₀ := cellIn_flag sζ.1 (N.restrict .fst) (√(Fintype.card I * s))⁻¹ fun ζ x => marks s ζ (l.get x)
  have norm : ‖Y‖ ≤ 3 := by
    have := near_trans (δ := 1) near c₀ (.const (y := 0) (by simpa using M.constW_flag id 0)) zero_le_one fun z _ => by
      grw [d2_zero, GaussianFoundations.Flag.norm_smul (h := by positivity), Model.norm_flag, ent_pi' fun _ => ent_word_le _, inv_mul_le_one]
    rw [Plane.Band.cells, T.B.fibred.cellFlag_const, GaussianFoundations.Flag.map_zero, d2_zero] at this; linarith
  have sq : 300 * n ≤ n ^ 2 := sq n ▸ Nat.mul_le_mul_right _ (by omega)
  replace cheap := transfer n (by omega) (φ := fun w i z => -2 ^ (-t : ℤ) * φ w i z) ((fine.comp k).mono (by simp) (by norm_cast; omega)) firm cheap norm (by simp)
    (by grw [Fintype.card_prod, cΩ, cI, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    (fun w i => isPolynomial_mul (poly w i) (by simpa using ((Below.zpow (-t)).mono (f := 0)).abs)) fun _ => err
  have t₀ : (0 : ℝ) < t := mod_cast (by omega : 0 < t)
  have s₀ : (0 : ℝ) < s := (mul_pos (by linarith) t₀).trans_le most
  set u := (√(Fintype.card I * t))⁻¹
  have ratio : u * √(Fintype.card I * s) ≤ 1 := by grw [st]; exact inv_mul_le_one
  let N' := N.restrict (l.prod .id)
  let v (p : ℂ × Z) (x : (I → DigitLevel a n) × Ω) (i) := word s (-(2 ^ (-200 * n : ℤ) * k p.2 x.2 i) + form p.1 (value (x.1 i)))
  have c₁ := cellIn_flag (sζ.1.prod fine.1) N' u v
  let g := shift N (adds l) (fine.1.comp fun x w i => Pi.single origin (k x w i))
  have close : d2 ((u * √(Fintype.card I * s)) • g • Y) (T.B.cells fun z => u • N'.flag (v (ζ z, c z))) ≤ ε := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul ratio ((d2_gate_smul g ..).trans_le near) (d2_nonneg ..) zero_le_one).trans (by linarith))
    rw [← d2_smul (h := by positivity), gate_smul_cells _ (toW c₀), ← T.B.fibred.cellFlag_smul ((toW c₀).gate g)]
    congr 2; ext1 z
    rw [aut_smul, GaussianFoundations.Flag.smul_smul (h := by positivity) (h' := by positivity), mul_inv_cancel_right₀ (by positivity), Marks.shift_apply,
      Model.flag_restrict, Model.flag_restrict, Model.gate_smul_flag_eq_flag_comp_symm]
    congr 2; refine (Equiv.eq_comp_symm _ _ fun x : Ω₀ × Ω => marks s (ζ z) (l.get x.1)).2 (funext₂ fun x i => ?_)
    obtain ⟨j, e⟩ := form_origin (ζ z) (l.get x.1 i) (k (c z) x.2 i)
    simp only [Function.comp, v, controlled_perm_apply, Lens.prod_get, Lens.id_get, get_adds, e, ← add_assoc, word_add_int, marks]; congr 1; ring
  obtain ⟨τ, mem, conj⟩ := Marks.exists_conj (N.restrict .snd) M
  let γ : P.Gates := ⟨fun _ => τ, .const _, fun _ => mem⟩
  have c₂ := cellIn_removed u N' c₁
  have cost : (ε ^ 10)⁻¹ ^ A + K * 3 ≤ ε⁻¹ ^ (10 * A + B + 10) := by
    grw [← pow_le_pow_right₀ (a := ε⁻¹) (by linarith) (Nat.le_add_right _ 10), pow_add, ← bB, ← inv_pow, ← pow_mul]
    have : 1 + 3 * K ≤ B := Nat.ceil_le.1 (by omega)
    nlinarith only [this, pK, one_le_pow₀ (n := 10 * A) (one_le_two.trans inv)]
  refine ⟨γ • remove u N' ((u * √(Fintype.card I * s)) • g • Y), fun z => τ • removed u N' (u • N'.flag (v (ζ z, c z))),
    ⟨c₂.1.comp (τ • ·), fun z t => ⟨P.Const.relImage mem.1 (c₂.2 z t).1, Class.relImage _ mem.2 (c₂.2 z t).2⟩⟩,
    ((bounded_remove_register _ ((cheap.mono cost).smul (by positivity))).bounded_smul_of_gate_const (h := γ) fun _ _ => rfl).mono (mul_le_of_le_one_left (by positivity) ratio), ?_, ?_, ?_⟩
  · have := Y.norm_nonneg
    grw [norm_gate_smul, norm_remove _ (by positivity), GaussianFoundations.Flag.norm_smul (h := by positivity), norm_gate_smul, ratio, norm,
      ← pow_le_pow_right₀ (m := 2) (a := ε⁻¹) (by linarith) (by omega), ← inv]; norm_num
  · exact (congrArg _ (gate_smul_cells γ (toW c₂)).symm).trans_le ((d2_gate_smul ..).trans_le ((d2_remove u N' c₁ _).trans close))
  rintro z o _ ⟨w, good, full, rfl⟩
  rw [← conj, ← aut_smul, d2_aut, ← restrict_prod' N l, Model.flag_restrict _ .snd]
  have tiny : ε ^ (10 * A + B + 10) ≤ ε ^ 10 := pow_le_pow_of_le_one pε.le (by linarith) (by omega)
  refine d2_removed (η := Fintype.card I * (16 + ε ^ 10 * t)) (v := fun x i => (w x i : ZMod (2 ^ t))) N' ?_ ?_ pε.le ?_
  · have := gap_sum (fun x i => -(2 ^ (-200 * n : ℤ) * k (c z) x i)) (fun x i => w x i / 2 ^ t) (fun (x : I → DigitLevel a n) i => form (ζ z) (value (x i))) st
      fun x i => ((err o x i).add ((Below.zpow (-t)).mul (f := 1) (y := w x i - φ x i z) ⟨by simpa using good x i⟩)).neg.congr
        (by simp only [zpow_neg, zpow_natCast]; ring)
    simp only [word_div] at this
    exact this.trans (by gcongr; linarith)
  · grw [ent_pi' fun _ => ent_word_le _, ← full, tiny, st]; linarith [(Fintype.card I).cast_nonneg (α := ℝ)]
  · have : (4000 : ℝ) ≤ B := mod_cast (by omega)
    grw [small]; linear_combination (Fintype.card I : ℝ) * (by linarith : 49 * (16 + ε ^ 2 / 256 * t) ≤ ε ^ 2 * t)

end FiniteCoverTheory.Cost
