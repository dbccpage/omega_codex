import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.InnerElement

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Submodule ProPGrothendieck.VirtuallySolubleAction AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]
variable {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k)
include s
theorem in_a {c : ℕ} {b : Y.Q →₀ ℂ_[p]} (hb : ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ l : List Y.Q, l.length = c → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) → lg k f = b.sum fun q a => a • lg (MulAut.conj q) f)
    {A : Type} [Ring A] [Algebra ℤ_[p] A] {ι : Y.Q →* A} {x} (hx : x = Sum.elim Y.a Y.b) (au : IsUniversalUnipotent p c ι x) : ∃ u, u - 1 ∈ span ℤ_[p] (Set.range (ι · - 1)) ∧ ∀ t, u * ι (k (x t)) = ι (x t) * u := by
  obtain ⟨⟨fin, op, a3⟩, un, i, e, he⟩ := au
  obtain rfl | c0 := eq_or_ne c 0
  · have := subsingleton_of_zero_eq_one (a3 [] rfl).symm
    exact ⟨1, by simp, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨j1, j3⟩ := augmentation_mul_le_and_pow_eq_bot (R := ℤ_[p]) ι a3 rfl
  have mj : ∀ q, ι q - 1 ∈ span ℤ_[p] (Set.range (ι · - 1)) := fun q => subset_span ⟨q, rfl⟩
  obtain ⟨f, hf⟩ := un ℤ_[p] 1 ⟨inferInstance, fun k => by simp, by
    rintro (_ | ⟨a, t⟩) rfl
    · simp at c0
    simp⟩
  have f1 : ∀ u ∈ span ℤ_[p] (Set.range (ι · - 1)), f u = 0 := span_le (p := LinearMap.ker f.toLinearMap) |>.2 (by rintro _ ⟨q, rfl⟩; simp [show f (ι q) = 1 from congrFun hf q])
  obtain ⟨κ, hκ⟩ := un A (ι.comp k.toMonoidHom) ⟨fin, fun n => (op n).preimage s.1, fun l m => by simpa [Function.comp_def] using a3 (l.map k) (by simpa)⟩
  let r : A →ₐ[ℤ_[p]] ℚ_[p] ⊗[ℤ_[p]] A := Algebra.TensorProduct.includeRight
  have nN : ∀ u ∈ span ℤ_[p] (Set.range (ι · - 1)), r u ∈ span ℚ_[p] (Set.range (r.toMonoidHom.comp ι · - 1)) := span_le (p := ((span ℚ_[p] (Set.range (r.toMonoidHom.comp ι · - 1))).restrictScalars ℤ_[p]).comap r.toLinearMap) |>.2 (by
    rintro _ ⟨q, rfl⟩; exact subset_span ⟨q, ((map_sub r _ _).trans (by rw [map_one]; rfl)).symm⟩)
  generalize span ℤ_[p] (Set.range (ι · - 1)) = J at *
  have t : ⊤ ≤ 1 ⊔ (span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2) := e.span_eq.ge.trans (span_le.2 (by
    rintro _ ⟨⟨_ | ⟨a, _ | ⟨b, t⟩⟩, w⟩, rfl⟩ <;> rw [he]
    exacts [mem_sup_left (one_le.1 le_rfl), mem_sup_right (mem_sup_left (subset_span ⟨a, (mul_one _).symm⟩)), mem_sup_right (mem_sup_right (submodule_pow_le_pow_of_mul_le j1 two_ne_zero (by simp) (list_prod_map_mem_pow_length (fun s => mj _) _)))]))
  have l2 : span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2 ≤ J := sup_le (span_le.2 (Set.range_subset_iff.2 fun s => mj _)) ((sq J).le.trans j1)
  have j2 := t.trans (sup_le_sup_left l2 _)
  have j4 : J ≤ span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2 := fun u r => by
    obtain ⟨_, a', b, b1, rfl⟩ := mem_sup.1 (t (mem_top (x := u)))
    obtain ⟨a, rfl⟩ := mem_one.1 a'
    rwa [show a = 0 by simpa [f1 b (l2 b1)] using f1 _ r, map_zero, zero_add]
  have sp := fun k' => pow_le_span_words_avoiding_pair (k := k') (fun t => mj (x t)) j4 j3 (a := .inl i) (b := .inr i) Sum.inl_ne_inr (fun t => ∑ j, ((if t = (.inl j, .inr j) then 1 else 0) - if t = (.inr j, .inl j) then 1 else 0)) (by simp) (by simp) (by
    have := neg_mem (surfaceRelation_sub_leading_term_mem_cube ι mj Y.a Y.b)
    rw [Y.sf.2.1, map_one, sub_self, zero_sub, neg_neg] at this
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simpa [sub_smul, hx] using this)
  have h : ∀ k ≠ 0, ∀ y, y ∈ J ^ k ↔ ∀ w, w.1.length < k → e.repr y w = 0 := fun k k0 y => Iff.trans ⟨fun m => (le_total k c).elim (sp k · m) fun l => Set.mem_of_eq_of_mem (j3.le (submodule_pow_le_pow_of_mul_le j1 c0 l m)) (zero_mem _),
    fun m => span_le.2 (by rintro _ ⟨w, o, rfl⟩; exact submodule_pow_le_pow_of_mul_le j1 k0 o.1 (list_prod_map_mem_pow_length (fun t => mj (x t)) w)) m⟩ (mem_span_words_iff_repr_eq_zero e he)
  obtain ⟨u, u1, u2⟩ := exists_sub_one_mem_and_mul_algHom_eq_mul s hb (r.toMonoidHom.comp ι) (fun l o => by simpa [map_list_prod, Function.comp_def] using congrArg r (a3 l o)) (fun g => Metric.continuous_iff'.2 fun y ε ε0 => by
    obtain ⟨C, hC⟩ := exists_norm_le_of_fg (Λ := ⊤) fin.1 (g.restrictScalars ℤ_[p] ∘ₗ r.toLinearMap)
    obtain ⟨n, hn⟩ := ((tendsto_norm_p_pow_mul_zero (p := p) C).eventually (gt_mem_nhds ε0)).exists
    refine mem_of_superset (((op n).preimage (continuous_const_mul y⁻¹)).mem_nhds ⟨0, by simp⟩) fun v ⟨z, o⟩ => (?_ : dist (g (r (ι v))) (g (r (ι y))) ≤ _).trans_lt hn
    rw [dist_eq_norm, ← map_sub, ← map_sub, show ι v - ι y = p ^ n • (ι y * z) by rw [← mul_smul_comm, ← o, mul_sub, ← map_mul, mul_inv_cancel_left, mul_one], map_nsmul, map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC _ trivial) (by positivity)) rfl (eq_top_iff.2 fun z _ => by
    induction z with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem (a trivial) (b trivial)
    | tmul q a =>
      obtain ⟨_, a', b, b1, rfl⟩ := mem_sup.1 (j2 (mem_top (x := a)))
      obtain ⟨a, rfl⟩ := mem_one.1 a'
      rw [show q ⊗ₜ (algebraMap _ A a + b) = q • r (algebraMap _ A a + b) by simp [r, TensorProduct.smul_tmul'], map_add, r.commutes, Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℚ_[p]]
      exact smul_mem _ _ (add_mem (smul_mem _ _ (mem_sup_left (one_le.1 le_rfl))) (mem_sup_right (nN b b1)))) (Algebra.TensorProduct.map (.id ℚ_[p] ℚ_[p]) κ) fun y => congrArg r (congrFun hκ y)
  obtain ⟨⟨n, q, q0⟩, o⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[p]) (TensorProduct.mk ℤ_[p] ℚ_[p] A 1) u
  replace o : q • u = r n := o
  have := Module.Free.of_basis e
  have ri : Function.Injective r := Algebra.TensorProduct.includeRight_injective Subtype.val_injective
  obtain ⟨j, ji⟩ : ∃ j, j ≠ i := have := Fin.nontrivial_iff_two_le.2 Y.sf.1; exists_ne i
  have : Finite (Fin Y.g ⊕ Fin Y.g) := inferInstance
  obtain ⟨v, v1, v2⟩ := in_core (Y := fun t => ι (k (x t)) - 1) (z := .inl j) (z' := .inr j) e he h (fun t => mj _) (by simpa) (by simp) (by simp) (by simpa) (by simp) j1 (n := n) (nonZeroDivisors.ne_zero q0) (fun t => mj _) (by
    refine (pow_one J).le ((h 1 one_ne_zero _).2 fun w l => ?_)
    have k1 := (span_le (p := LinearMap.ker ((e.baseChange ℚ_[p]).coord w))).2 (Set.range_subset_iff.2 fun y => show (e.baseChange ℚ_[p]).repr (r (ι y) - 1) w = 0 by
      rw [← map_one r, ← map_sub]; simp [r, -map_sub, (h 1 one_ne_zero _).1 ((pow_one J).ge (mj y)) w l]) (smul_mem _ (q : ℚ_[p]) u1)
    rw [smul_sub, show (q : ℚ_[p]) • u = r n from (algebraMap_smul ℚ_[p] q u).trans o, show (q : ℚ_[p]) • (1 : ℚ_[p] ⊗[ℤ_[p]] A) = r (q • 1) by rw [map_smul, map_one]; exact algebraMap_smul ℚ_[p] q _, ← map_sub] at k1
    simpa [r, -map_sub, -map_smul, Algebra.smul_def] using k1) fun t => ri (by
    have : u * r (ι (k (x t))) = r (ι (x t)) * u := (congrArg (u * r ·) (congrFun hκ _).symm).trans (u2 (r (ι (x t))))
    simp only [map_mul, map_sub, ← o, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, this, one_mul, mul_one])
  exact ⟨v, v1, fun t => by simpa [mul_sub, sub_mul] using v2 t⟩
omit s in
theorem in_holds : InnerOverFieldAtAllDepths := by
  intro p hp Y k s H
  have pp : ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  let x := Sum.elim Y.a Y.b
  have K : IsClosed (Set.range fun q t => q * x t * q⁻¹) := (isCompact_range (by fun_prop)).isClosed
  suffices ∃ q, (fun t => q * x t * q⁻¹) = fun t => k (x t) from this.imp fun q o => MulEquiv.ext (SurfaceGroupOuterActions.M.mk_dense pp Y.sf ((MulAut.conj q).toMonoidHom.eqLocus k.toMonoidHom)
    (isClosed_eq (show Continuous fun y => q * y * q⁻¹ by fun_prop) s.1) (congrFun o))
  by_contra n
  obtain ⟨O, hO⟩ := isOpen_pi_iff'.1 (K.isOpen_compl.preimage (continuous_const_mul fun t => k (x t))) 1 (by simpa using n)
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_iInter_of_finite fun t => (hO.1 t).1) (Set.mem_iInter.2 fun t => (hO.1 t).2)
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  obtain ⟨e, he⟩ := pp M.toSubgroup M.isOpen inferInstance
  have hG : IsPGroup p (Y.Q ⧸ M.toSubgroup) := .of_card he
  obtain ⟨c, hc⟩ := MarkedLine.exists_prod_single_sub_one_eq_zero_of_isPGroup p _ hG
  obtain ⟨A, _, _, ι, au⟩ := truncatedGroupRingExists_holds p Y.Q Y.g x Y.odd pp Y.sf c
  obtain ⟨b, hb⟩ := H c
  obtain ⟨w, w1, w2⟩ := in_a s hb rfl au
  let _ : Algebra ℤ_[p] (ZMod p) := (PadicInt.toZMod (p := p)).toAlgebra
  have : Finite (MonoidAlgebra (ZMod p) (Y.Q ⧸ M.toSubgroup)) := Module.finite_of_finite (ZMod p)
  let j := (MonoidAlgebra.of (ZMod p) _).comp (QuotientGroup.mk' M.toSubgroup)
  obtain ⟨f, hf⟩ := au.2.1 _ j ⟨inferInstance, fun n => ((isLocallyConstant_quotient_mk_of_isOpen₆ M.isOpen).comp (MonoidAlgebra.of (ZMod p) _)) {y | ∃ z, y - 1 = p ^ n • z}, fun s o => by
    simpa [List.map_map, Function.comp_def, j] using hc (s.map (QuotientGroup.mk' M.toSubgroup)) (by simpa using o)⟩
  have hf := congrFun hf
  simp only [Function.comp] at hf
  let ε := ((MonoidAlgebra.lift (ZMod p) (ZMod p) (Y.Q ⧸ M.toSubgroup) 1).restrictScalars ℤ_[p]).comp f
  have a : ε (w - 1) = 0 := (Submodule.span_le (p := LinearMap.ker ε.toLinearMap)).2 (by rintro _ ⟨q, rfl⟩; simp [ε, hf, j]) w1
  rw [map_sub, map_one, sub_eq_zero] at a
  obtain ⟨q, hq⟩ := exists_conj_of_augmentation_one_intertwiner hG (u := f w) (x := fun t => (x t : Y.Q)) (y := fun t => (k (x t) : Y.Q)) a fun t => by
    have := congrArg f (w2 t)
    rwa [map_mul, map_mul, hf, hf] at this
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  exact hO.2 (show (fun t => (k (x t))⁻¹ * (q * x t * q⁻¹)) ∈ Set.univ.pi O from fun t _ => Set.mem_iInter.1 (hM (QuotientGroup.eq.1 ((hq t).trans rfl : _ = ((q * x t * q⁻¹ : Y.Q) : Y.Q ⧸ M.toSubgroup)))) t) ⟨q, funext fun t => (mul_inv_cancel_left ..).symm⟩
omit s in
theorem in_of (_ : VirtuallySolubleAction.LogarithmsOnPolynomialFunctions) : InnerOverFieldAtAllDepths := in_holds
end ProPGrothendieck.SO.F
