import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.AdelicLevel

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S] {i j : Fin n}

def el (h : i ≠ j) (x : R) : GL (Fin n) R :=
  ⟨transvection i j x, transvection i j (-x), by simp [transvection_mul_transvection_same _ _ h], by simp [transvection_mul_transvection_same _ _ h]⟩
theorem map_elementaryMatrix (h : i ≠ j) (f : R →+* S) (x) : GeneralLinearGroup.map f (el h x) = el h (f x) :=
  Units.ext (Matrix.ext fun a b => by simp [el, transvection, Matrix.one_apply, Matrix.single_apply, apply_ite f])
theorem elementaryMatrix_add (h : i ≠ j) (x y : R) : el h (x + y) = el h x * el h y := Units.ext (transvection_mul_transvection_same _ _ h ..).symm
theorem elementaryMatrix_zero (h : i ≠ j) : el h (0 : R) = 1 := Units.ext (transvection_zero ..)

theorem sl_gen {F : Type} [Field F] (hn : 1 < n) (H : Subgroup (GL (Fin n) F)) (h : ∀ i j (e : i ≠ j) x, el e x ∈ H) (s : GL (Fin n) F) (d : s.val.det = 1) : s ∈ H := by
  have := Fin.nontrivial_iff_two_le.2 hn
  rw [show s = SpecialLinearGroup.toGL ⟨s.val, d⟩ from Units.ext rfl]
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun A => SpecialLinearGroup.toGL A ∈ H) _ (fun i j e c hc => ?_)
    (fun i j e c => by convert h i j e c using 1; exact Units.ext rfl) fun A B a b => by rw [map_mul]; exact mul_mem a b
  convert mul_mem (mul_mem (mul_mem (h j i e.symm (-1)) (h i j e ((c - 1) / c))) (h j i e.symm c)) (h i j e ((c⁻¹ - 1) / c)) using 1
  ext a b
  simp only [el, transvection, Units.val_mul, mul_add, add_mul, mul_one, one_mul, single_mul_single_same, single_mul_single_of_ne, e, e.symm, ne_eq, not_false_eq_true, zero_mul,
    Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Matrix.zero_apply, SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.diag2n_coe, diagonal_apply]
  grind

theorem det_partialScalar_one (hn : 0 < n) (u : Rˣ) : (blockScalarDiagonal 1 u : GL (Fin n) R).val.det = u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [blockScalarDiagonal]
theorem map_partialScalar (f : R →+* S) (i : ℕ) (u : Rˣ) : GeneralLinearGroup.map f (blockScalarDiagonal i u : GL (Fin n) R) = blockScalarDiagonal i (Units.map f u) :=
  Units.ext (Matrix.ext fun a b => by simp [blockScalarDiagonal, diagonal_apply, apply_ite f])
theorem partialScalar_unit_one (i : ℕ) : (blockScalarDiagonal i (1 : Rˣ) : GL (Fin n) R) = 1 := Units.ext (by simp [blockScalarDiagonal])

theorem sa (hn : 1 < n) {τ} (e : CompletionRealEquiv τ) {D : G ℚ n → ℂ} (cD : Continuous D) (inv : ∀ γ g, D (rat γ * g) = D g) (z : ∀ x, 0 < x.val.det → D (infinitePlaceEmbedding _ e x) = 0)
    (dg : ∀ u : (Ad ℚ)ˣ, pinf u.val = 1 → (∀ v, ‖pv v u.val‖ = 1) → ∀ g, D (g * blockScalarDiagonal 1 u) = D g) : D = 0 := by
  have B := adelic_analysis_basis_statement ℚ
  have K := adelicAnalysis_aux_three_holds ℚ n
  obtain ⟨q1, -, q3, q4, -, q6, -⟩ := s_ClassicalMaassForms_St_q0 n τ e
  let N : Subgroup (G ℚ n) := (⨅ v, (gv v).ker) ⊓ (Units.posSubgroup ℝ).comap (GeneralLinearGroup.det.comp (gr τ))
  have hN : ∀ g, g ∈ N ↔ (∀ v, gv v g = 1) ∧ 0 < (gr τ g).val.det := fun g => and_congr (Subgroup.mem_iInf) .rfl
  have : (⨅ v, (gv (k := ℚ) (n := n) v).ker).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  let C := (rat.range ⊔ N).topologicalClosure
  have cR : ∀ γ, rat γ ∈ C := fun γ => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨γ, rfl⟩)
  have cN : N ≤ C := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have zC : ∀ g ∈ C, D g = 0 := closure_minimal (t := {g | D g = 0}) (fun g hg => by
    rw [Subgroup.mul_normal] at hg
    obtain ⟨_, ⟨γ, rfl⟩, y, hy, rfl⟩ := hg
    exact (inv γ y).trans (q3 y ((hN y).1 hy).1 ▸ z _ ((hN y).1 hy).2)) (isClosed_eq cD continuous_const)
  have ct : ∀ i j : Fin n, Continuous fun x : Ad ℚ => transvection i j x := fun i j => continuous_matrix fun a b => by
    simp only [transvection, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  have cE : ∀ i j (h : i ≠ j) x, el h x ∈ C := fun i j h x => (adelic_analysis_strong_approximation ℚ).2.2.2.2.1.induction_on (p := fun x => el h x ∈ C) x
    ((Subgroup.isClosed_topologicalClosure _).preimage (Units.continuous_iff.2 ⟨ct i j, (ct i j).comp continuous_neg⟩)) fun y => by
      rw [show el h (algebraMap ℚ (Ad ℚ) y.1 + infiniteInclusion y.2) = rat (el h y.1) * el h (infiniteInclusion y.2) by rw [rat, map_elementaryMatrix, elementaryMatrix_add]]
      refine mul_mem (cR _) (cN ((hN _).2 ⟨fun v => by rw [gv, map_elementaryMatrix, (B.infiniteEmbeddingComponents _).2, elementaryMatrix_zero], ?_⟩))
      rw [gr, map_elementaryMatrix]
      exact one_pos.trans_eq (det_transvection_of_ne _ _ h _).symm
  have cS : ∀ s : G ℚ n, s.val.det = 1 → glInfiniteComponent s = 1 → s ∈ C := fun s h h1 => mem_of_loc (Subgroup.isClosed_topologicalClosure _) h1 fun v =>
    sl_gen hn (C.comap (finitePlaceEmbedding v)) (fun i j h x => by
      rw [Subgroup.mem_comap, K.ext (finitePlaceEmbedding v (el h x)) (el h (ev v x)) (by rw [(K.jF _ _).1, glInfiniteComponent, map_elementaryMatrix, (B.ev _ _).1, elementaryMatrix_zero]) fun w => by
        rcases eq_or_ne w v with rfl | n
        · rw [(K.jF _ _).2.1, gv, map_elementaryMatrix, (B.ev _ _).2.1]
        · rw [(K.jF _ _).2.2 w n, gv, map_elementaryMatrix, (B.ev _ _).2.2 w n, elementaryMatrix_zero]]
      exact cE _ _ _ _) _ ((RingHom.map_det ..).symm.trans (by rw [h, map_one]))
  have key : ∀ g : G ℚ n, 0 < (gr τ g).val.det → (∀ v, ‖pv v g.val.det‖ = 1) → D g = 0 := fun g p n => by
    obtain ⟨k, hk⟩ : ∃ k, g = infinitePlaceEmbedding _ e (gr τ g) * k := ⟨_, (mul_inv_cancel_left _ _).symm⟩
    have k1 : glInfiniteComponent k = 1 := (q4 k).1 (by have := congrArg (gr τ) hk; rwa [map_mul, (q1 _).1, left_eq_mul] at this)
    have u1 : pinf k.val.det = 1 := by rw [RingHom.map_det]; exact (congrArg (·.val.det) k1).trans det_one
    rw [hk, ← inv_mul_cancel_right k (blockScalarDiagonal 1 (GeneralLinearGroup.det k)), ← mul_assoc, dg _ u1 fun v => ?_]
    · refine zC _ (mul_mem (cN ((hN _).2 ⟨(q1 _).2, by rwa [(q1 _).1]⟩)) (cS _ ?_ ?_))
      · exact (det_mul ..).trans (by rw [show (blockScalarDiagonal 1 (GeneralLinearGroup.det k) : G ℚ _)⁻¹ = blockScalarDiagonal 1 (GeneralLinearGroup.det k)⁻¹ from Units.ext rfl, det_partialScalar_one hn.le]; exact Units.mul_inv (GeneralLinearGroup.det k))
      · rw [map_mul, k1, one_mul, map_inv, inv_eq_one, glInfiniteComponent, map_partialScalar, ← partialScalar_unit_one 1]
        exact congrArg _ (Units.ext u1)
    · have := congrArg (fun x => (gv v x).val.det) hk
      simp only [map_mul, (q1 _).2, one_mul] at this
      rw [← n v, RingHom.map_det]
      exact congrArg _ ((RingHom.map_det ..).trans this.symm)
  funext g
  obtain ⟨r, r0, hr⟩ := MainTheorems₃.MaassForms₂.idele (GeneralLinearGroup.det g)⁻¹
  have step : ∀ r' : ℚˣ, r'.val = r ∨ r'.val = -r → 0 < r'.val * (gr τ g).val.det → D g = 0 := fun r' h p => by
    rw [← inv (blockScalarDiagonal 1 r')]
    refine key _ ?_ fun v => ?_
    · rw [map_mul, q6, Units.val_mul, det_mul]
      convert p
      exact (RingHom.map_det ..).symm.trans (by rw [det_partialScalar_one hn.le]; rfl)
    · rw [Units.val_mul, det_mul, show (rat (blockScalarDiagonal 1 r') : G ℚ n).val.det = algebraMap ℚ _ r'.val from (RingHom.map_det ..).symm.trans (by rw [det_partialScalar_one hn.le]), map_mul, norm_mul,
        show ‖pv v (algebraMap ℚ (Ad ℚ) r'.val)‖ = _ from h.elim (fun h => h ▸ hr v) fun h => by rw [h, map_neg, map_neg, norm_neg, hr], ← norm_mul, ← map_mul]
      exact (congrArg (‖pv v ·‖) (Units.inv_mul (GeneralLinearGroup.det g))).trans (by simp)
  rcases (GeneralLinearGroup.det (gr τ g)).ne_zero.lt_or_gt with h | h
  · exact step (-Units.mk0 r r0.ne') (.inr rfl) (mul_pos_of_neg_of_neg (by simpa using r0) h)
  · exact step (Units.mk0 r r0.ne') (.inl rfl) (mul_pos (by simpa using r0) h)

open LaplaceEigenvalues (sy ep)
theorem reflection_eq_partialScalar : (ep : GL (Fin n) ℝ) = blockScalarDiagonal 1 (-1) := Units.ext (by simp [ep, blockScalarDiagonal])
theorem det_mul_reflection (hn : 0 < n) (x : GL (Fin n) ℝ) : (x * ep).val.det = -x.val.det := by simp [reflection_eq_partialScalar, det_partialScalar_one hn]
theorem signExtension_of_det_pos (hn : 0 < n) (ψ : GL (Fin n) ℝ → ℂ) {x} (h : 0 < x.val.det) : sy ψ x = ψ x := by
  simp only [sy, ClassicalMaassForms.pl, det_mul_reflection hn, h, neg_pos, h.not_gt, ite_true, ite_false, add_zero]
theorem signExtension_of_det_neg (hn : 0 < n) (ψ : GL (Fin n) ℝ → ℂ) {x} (h : x.val.det < 0) : sy ψ x = ψ (x * ep) := by
  simp only [sy, ClassicalMaassForms.pl, det_mul_reflection hn, h, neg_pos, h.not_gt, ite_true, ite_false, zero_add]

theorem _root_.GeneralLinearForms.Least.s_sa : St_sa := fun m hm N χ M τ e Φ h => ⟨(natLevel_iff_row h.1).2 fun _ _ => atV h, fun c z =>
  sa (by omega) e c (apply_rat_mul_of_invariant h.2.2.1) (fun x p => (signExtension_of_det_pos m.succ_pos (fun x => Φ (infinitePlaceEmbedding _ e x)) p).symm.trans (congrFun z x)) fun u u1 u2 =>
    onK1 h (by rw [glInfiniteComponent, map_partialScalar, ← partialScalar_unit_one 1]; exact congrArg _ (Units.ext u1)) fun w => by rw [gv, map_partialScalar]; exact rowV_dia_of_norm_eq_one hm (u2 w)⟩

end GeneralLinearForms.Least.SphericalCharacterParity
