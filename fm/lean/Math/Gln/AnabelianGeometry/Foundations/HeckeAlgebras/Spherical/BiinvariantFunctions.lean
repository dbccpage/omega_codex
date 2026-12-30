import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.Pieri
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

variable (O) in
def isIntegralBiinvariant (A : GL (Fin k) K → Prop) : Prop := ∀ c, ∀ h ∈ IntegralGeneralLinearSubgroup O k, ∀ h' ∈ IntegralGeneralLinearSubgroup O k, A c → A (h * c * h')
variable (O) in
def doubleCosetOperator₃ (A : GL (Fin k) K → Prop) (W : GL (Fin k) K → Om) (g : GL (Fin k) K) : Om :=
  ∑ᶠ (c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k) (_ : A c.out), W (g * c.out)
variable (O Om) in
def heckeStructureConstant (A B : GL (Fin k) K → Prop) (e : GL (Fin k) K) : Om := doubleCosetOperator₃ O A (fun c => if B (c⁻¹ * e) then 1 else 0) 1
variable {A B C : GL (Fin k) K → Prop} {W : GL (Fin k) K → Om}
theorem isIntegralBiinvariant_mul_mul_iff (a : isIntegralBiinvariant O A) (c) {h h'} (b : h ∈ IntegralGeneralLinearSubgroup O k) (b' : h' ∈ IntegralGeneralLinearSubgroup O k) : A (h * c * h') ↔ A c :=
  ⟨fun q => by convert a _ _ (inv_mem b) _ (inv_mem b') q using 1; group, a _ _ b _ b'⟩
theorem isIntegralBiinvariant_mul_right_iff (a : isIntegralBiinvariant O A) (c) {h} (b : h ∈ IntegralGeneralLinearSubgroup O k) : A (c * h) ↔ A c := by simpa using isIntegralBiinvariant_mul_mul_iff a c (one_mem _) b
theorem isIntegralBiinvariant_mul_left_iff (a : isIntegralBiinvariant O A) (c) {h} (b : h ∈ IntegralGeneralLinearSubgroup O k) : A (h * c) ↔ A c := by simpa using isIntegralBiinvariant_mul_mul_iff a c b (one_mem _)
theorem doubleCosetOperator_mul_eq_finsum (b : isIntegralBiinvariant O B) (R : IsRightIntegralInvariant₄ O W) (g c) :
    doubleCosetOperator₃ O B W (g * c) = ∑ᶠ e : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k, if B (c⁻¹ * e.out) then W (g * e.out) else 0 := by
  rw [← finsum_comp_equiv (MulAction.toPerm c)]
  refine finsum_congr fun d => ?_
  obtain ⟨h, hh, e⟩ := pieri_out (O := O) (c * d.out)
  have : (MulAction.toPerm c d).out = c * d.out * h := by
    rw [← e, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul]
  rw [finsum_eq_if, this, ← mul_assoc g, R _ _ hh, ← mul_assoc, inv_mul_cancel_left, mul_assoc]
  simp only [isIntegralBiinvariant_mul_right_iff b _ hh]
theorem doubleCosetOperator_rightInvariant (b : isIntegralBiinvariant O B) (R : IsRightIntegralInvariant₄ O W) : IsRightIntegralInvariant₄ O (doubleCosetOperator₃ O B W) := fun g h hh => by
  rw [doubleCosetOperator_mul_eq_finsum b R]
  refine finsum_congr fun d => ?_
  simp only [finsum_eq_if, isIntegralBiinvariant_mul_left_iff b _ (inv_mem hh)]
theorem doubleCosetOperator_eq_sum (a : {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | A c.out}.Finite) (W : GL (Fin k) K → Om) (g) :
    doubleCosetOperator₃ O A W g = ∑ c ∈ a.toFinset, W (g * c.out) := finsum_mem_eq_finite_toFinset_sum _ a
theorem doubleCosetOperator_comp_eq_sum (a : {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | A c.out}.Finite) (b : isIntegralBiinvariant O B)
    (c : {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | C c.out}.Finite) (m : ∀ x y, A x → B y → C (x * y)) (R : IsRightIntegralInvariant₄ O W) (g) :
    doubleCosetOperator₃ O A (doubleCosetOperator₃ O B W) g = ∑ e ∈ c.toFinset, heckeStructureConstant O Om A B e.out * W (g * e.out) := by
  simp only [heckeStructureConstant, doubleCosetOperator_eq_sum a, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [doubleCosetOperator_mul_eq_finsum b R, finsum_eq_sum_of_support_subset (s := c.toFinset)]
  · simp
  · intro e he
    have : B (x.out⁻¹ * e.out) := by_contra fun q => he (if_neg q)
    simpa using m _ _ (a.mem_toFinset.1 hx) this
theorem rightInvariant_indicator_inv_mul (b : isIntegralBiinvariant O B) (e) : IsRightIntegralInvariant₄ O fun c => if B (c⁻¹ * e) then (1 : Om) else 0 := fun g h hh => by
  simp only [_root_.mul_inv_rev, mul_assoc, isIntegralBiinvariant_mul_left_iff b _ (inv_mem hh)]
theorem heckeStructureConstant_mul_mul (a : isIntegralBiinvariant O A) (b : isIntegralBiinvariant O B) (e) {h h'} (p : h ∈ IntegralGeneralLinearSubgroup O k) (p' : h' ∈ IntegralGeneralLinearSubgroup O k) :
    heckeStructureConstant O Om A B (h * e * h') = heckeStructureConstant O Om A B e := by
  unfold heckeStructureConstant
  rw [← doubleCosetOperator_rightInvariant a (rightInvariant_indicator_inv_mul b e) 1 _ (inv_mem p)]
  simp only [doubleCosetOperator₃, one_mul, _root_.mul_inv_rev, inv_inv, ← mul_assoc, isIntegralBiinvariant_mul_right_iff b _ p']
private def tr (g : GL (Fin k) K) : GL (Fin k) K :=
  ⟨g.valᵀ, g⁻¹.valᵀ, by rw [← transpose_mul, g.inv_mul, transpose_one], by rw [← transpose_mul, g.mul_inv, transpose_one]⟩
private theorem trm (g h : GL (Fin k) K) : tr (g * h) = tr h * tr g := Units.ext (transpose_mul _ _)
private theorem tri (g : GL (Fin k) K) : tr g⁻¹ = (tr g)⁻¹ := Units.ext rfl
private theorem trt (g : GL (Fin k) K) : tr (tr g) = g := Units.ext rfl
private theorem transpose_diagonal_pow (a : Fin k → ℤ) : tr (pw π a) = pw π a := Units.ext (diagonal_transpose _)
private theorem transpose_mem_integralGeneralLinear {g : GL (Fin k) K} (h : g ∈ IntegralGeneralLinearSubgroup O k) : tr g ∈ IntegralGeneralLinearSubgroup O k :=
  mem_integralGeneralLinearSubgroup_of_integral_inv (fun a b => int_of_mem_Kg h b a) fun a b => int_of_mem_Kg (inv_mem h) b a
private theorem biinvariant_transpose_iff (F : Fr O π ψ) (a : isIntegralBiinvariant O A) (g) : A (tr g) ↔ A g := by
  obtain ⟨s, h, p, h', p', -, rfl⟩ := (iwasawa_holds K O π Om ψ k F g).2
  rw [trm, trm, transpose_diagonal_pow, ← mul_assoc, isIntegralBiinvariant_mul_mul_iff a _ p p', isIntegralBiinvariant_mul_mul_iff a _ (transpose_mem_integralGeneralLinear p') (transpose_mem_integralGeneralLinear p)]
theorem heckeStructureConstant_comm (F : Fr O π ψ) (a : isIntegralBiinvariant O A) (b : isIntegralBiinvariant O B) (e) : heckeStructureConstant O Om A B e = heckeStructureConstant O Om B A e := by
  obtain ⟨s, h, p, h', p', -, rfl⟩ := (iwasawa_holds K O π Om ψ k F e).2
  rw [heckeStructureConstant_mul_mul a b _ p p', heckeStructureConstant_mul_mul b a _ p p']
  let θ : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k → GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k := fun c => QuotientGroup.mk (tr (c.out⁻¹ * pw π s))
  have t : ∀ c, ∃ u ∈ IntegralGeneralLinearSubgroup O k, (θ c).out = tr (c.out⁻¹ * pw π s) * u ∧ (θ c).out⁻¹ * pw π s = u⁻¹ * tr c.out := fun c => by
    obtain ⟨u, hu, e⟩ := pieri_out (O := O) (tr (c.out⁻¹ * pw π s))
    exact ⟨u, hu, e, by rw [e, trm, transpose_diagonal_pow, tri]; group⟩
  have iv : Function.Involutive θ := fun c => by
    obtain ⟨u, hu, -, e⟩ := t c
    change QuotientGroup.mk _ = _
    rw [e, trm, trt, QuotientGroup.mk_mul_of_mem _ (transpose_mem_integralGeneralLinear (inv_mem hu)), QuotientGroup.out_eq']
  unfold heckeStructureConstant doubleCosetOperator₃
  rw [← finsum_comp_equiv iv.toPerm]
  refine finsum_congr fun c => ?_
  obtain ⟨u, hu, e, e'⟩ := t c
  simp only [finsum_eq_if, one_mul, Function.Involutive.coe_toPerm, e', isIntegralBiinvariant_mul_left_iff b _ (inv_mem hu), biinvariant_transpose_iff F b]
  simp only [e, isIntegralBiinvariant_mul_right_iff a _ hu, biinvariant_transpose_iff F a]
  split_ifs <;> rfl
theorem doubleCosetOperator_eq_self (a : ∀ c, A c ↔ c ∈ IntegralGeneralLinearSubgroup O k) (R : IsRightIntegralInvariant₄ O W) (g) : doubleCosetOperator₃ O A W g = W g := by
  obtain ⟨u, hu, e⟩ := pieri_out (O := O) (1 : GL (Fin k) K)
  unfold doubleCosetOperator₃
  rw [finsum_eq_single _ (QuotientGroup.mk 1), finsum_eq_if, e, one_mul, if_pos ((a _).2 hu), R _ _ hu]
  intro c hc
  rw [finsum_eq_if, if_neg fun q => hc ?_]
  rw [← c.out_eq]
  exact QuotientGroup.eq.2 (by simpa using (a _).1 q)
theorem length_zero_iff_mem_integralGeneralLinearSubgroup {c : GL (Fin k) K} : Len O π c 0 ↔ c ∈ IntegralGeneralLinearSubgroup O k :=
  ⟨fun h => mem_Kg_of_int_of_valuation_det h.1 (by simpa using h.2), fun h => ⟨int_of_mem_Kg h, by simpa using valuation_det_eq_one_of_mem_maximalCompact h⟩⟩
theorem isIntegralBiinvariant_length (n : ℕ) : isIntegralBiinvariant O fun c : GL (Fin k) K => Len O π c n := fun _ _ p _ p' a => pieri_len a p p'
theorem isIntegralBiinvariant_length_and_integral (n : ℕ) : isIntegralBiinvariant O fun c : GL (Fin k) K => Len O π c n ∧ Int O (pw π 1 * c⁻¹) :=
  fun _ _ p _ p' a => ⟨pieri_len a.1 p p', pieri_tt a.2 p p'⟩
theorem length_mul_add {x y : GL (Fin k) K} {i j} (a : Len O π x i) (b : Len O π y j) : Len O π (x * y) (i + j) :=
  ⟨integral_matrix_mul a.1 b.1, by rw [Units.val_mul, det_mul, map_mul, a.2, b.2, pow_add]⟩
theorem finite_cosets_length (F : Fr O π ψ) (n : ℕ) : {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | Len O π c.out n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (QuotientGroup.mk 1)).subset fun c q => ?_
    rw [← c.out_eq]
    exact QuotientGroup.eq.2 (by simpa using length_zero_iff_mem_integralGeneralLinearSubgroup.1 q)
  | succ n ih =>
    refine (Set.Finite.image2 (fun c d => c.out • d) (pieri_fin (k := k) F 1) ih).subset fun e q => ?_
    obtain ⟨s, h, p, h', p', -, r⟩ := (iwasawa_holds K O π Om ψ k F e.out).2
    rw [Set.mem_setOf_eq, r, isIntegralBiinvariant_mul_mul_iff (isIntegralBiinvariant_length _) _ p p', length_uniformizerDiagonal_iff F] at q
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := s) (by rw [q.2]; omega)
    obtain ⟨u, hu, e1⟩ := pieri_out (O := O) (h * pw π (pieriA_i {i}))
    obtain ⟨w, hw, e2⟩ := pieri_out (O := O) (u⁻¹ * pw π (-pieriA_i {i} + s))
    refine ⟨QuotientGroup.mk (h * pw π (pieriA_i {i})), ?_, QuotientGroup.mk (u⁻¹ * pw π (-pieriA_i {i} + s)), ?_, ?_⟩
    · rw [Set.mem_setOf_eq, e1]; exact isIntegralBiinvariant_length_and_integral 1 _ _ p _ hu (pieri_length_uniformizerDiagonal_indicator_card F {i})
    · rw [Set.mem_setOf_eq, e2]
      refine pieri_len ((length_uniformizerDiagonal_iff F).2 ⟨fun l => ?_, by simp [Finset.sum_add_distrib, q.2, pieriA_i]⟩) (inv_mem hu) hw
      have : 0 ≤ s l := q.1 l
      simp only [pieriA_i, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Finset.mem_singleton]
      split_ifs with t
      · subst t; omega
      · omega
    · simp only
      rw [e1, MulAction.Quotient.smul_mk, ← e.out_eq, r, diagonalZpow_add, ← diagonalZpow_inv, smul_eq_mul]
      exact QuotientGroup.eq.2 (by convert p' using 1; group)
end PadicSections.G.FunctionFieldLanglands.Lo
