import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.WeightSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
section one
variable {L : Type} [Field L] [CharZero L] {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a)

lemma finite_tensorSpace : Module.Finite L (TensorPowerDetModel L n W.m) :=
  ⟨⟨Finset.univ.image fun d => StandardTensor (L := L) d, by
    rw [eq_top_iff]
    intro x _
    rw [expand x]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩⟩

instance : Module.Finite L W.S := by
  haveI := finite_tensorSpace W
  exact FiniteDimensional.finiteDimensional_submodule W.S

abbrev wd : ℕ := Module.finrank L W.S
def wb : Module.Basis (Fin (wd W)) L W.S := Module.finBasis L W.S
def wc (p : Fin (wd W)) : TensorPowerDetModel L n W.m →ₗ[L] L := ((wb W).coord p).exists_extend.choose

lemma weightCoord_eq_repr (p : Fin (wd W)) (x : W.S) : wc W p x.1 = (wb W).repr x p :=
  LinearMap.congr_fun ((wb W).coord p).exists_extend.choose_spec x

lemma wc_wb_eq_ite (p q : Fin (wd W)) : wc W p (wb W q).1 = if p = q then 1 else 0 := by
  rw [weightCoord_eq_repr, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

def highestWeightRepMatrix : GL (Fin n) L →* Matrix (Fin (wd W)) (Fin (wd W)) L where
  toFun g p q := wc W p (W.ξ g (wb W q).1)
  map_one' := by
    ext p q
    rw [map_one, Module.End.one_apply, wc_wb_eq_ite, Matrix.one_apply]
  map_mul' g h := by
    ext p q
    show wc W p (W.ξ (g * h) (wb W q).1) = ∑ r, wc W p (W.ξ g (wb W r).1) * wc W r (W.ξ h (wb W q).1)
    rw [map_mul, Module.End.mul_apply]
    have e : W.ξ h (wb W q).1 = ∑ r, wc W r (W.ξ h (wb W q).1) • (wb W r).1 := by
      have := congrArg Subtype.val ((wb W).sum_repr ⟨W.ξ h (wb W q).1, W.stab h _ (wb W q).2⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      conv_lhs => rw [← this]
      exact Finset.sum_congr rfl fun r _ => by rw [← weightCoord_eq_repr]
    conv_lhs => rw [e, map_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]

lemma wc_action_eq_sum_wM (g : GL (Fin n) L) (x : W.S) (p : Fin (wd W)) :
    wc W p (W.ξ g x.1) = ∑ q, highestWeightRepMatrix W g p q * (wb W).repr x q := by
  have := congrArg Subtype.val ((wb W).sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  conv_lhs => rw [← this, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

lemma tensorPowerDetRep_Et (m k : ℕ) (g : GL (Fin n) L) (d e : Fin m → Fin n) :
    co e (tensorPowerDetRep L n m k g (StandardTensor d)) = (∏ q, g.val (e q) (d q)) * g.val.det ^ (-(k : ℤ)) := by
  unfold tensorPowerDetRep StandardTensor
  rw [MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod, co_tprod]
  congr 1
  · refine Finset.prod_congr rfl fun q _ => ?_
    show (g.val *ᵥ (Pi.single (d q) 1 : Fin n → L)) (e q) = _
    simp
  · show ((Matrix.GeneralLinearGroup.det g ^ (-(k : ℤ)) : Lˣ) : L) * 1 = _
    simp

lemma exists_wM_eq_sum_prod_mul_det_zpow : ∃ c : (Fin W.m → Fin n) → (Fin W.m → Fin n) → Fin (wd W) → Fin (wd W) → L, ∀ g p q,
    highestWeightRepMatrix W g p q = ∑ d, ∑ e, c d e p q * (∏ r, g.val (e r) (d r)) * g.val.det ^ (-(W.k : ℤ)) := by
  refine ⟨fun d e p q => co d (wb W q).1 * wc W p (StandardTensor e), fun g p q => ?_⟩
  show wc W p (tensorPowerDetRep L n W.m W.k g (wb W q).1) = _
  conv_lhs => rw [expand (wb W q).1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul]
  conv_lhs => rw [expand (tensorPowerDetRep L n W.m W.k g (StandardTensor d)), map_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, tensorPowerDetRep_Et, smul_eq_mul, smul_eq_mul]
  ring

def w0 : GL (Fin n) L :=
  ⟨(1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id, (1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id,
    by ext i j
       rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun c _ hc => by simp [Matrix.one_apply, Ne.symm hc]) (by simp)]
       simp [Matrix.one_apply],
    by ext i j
       rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun c _ hc => by simp [Matrix.one_apply, Ne.symm hc]) (by simp)]
       simp [Matrix.one_apply]⟩

lemma w0_conj (b : GL (Fin n) L) (i j : Fin n) : ((w0⁻¹ * b * w0 : GL (Fin n) L)).val i j = b.val i.rev j.rev := by
  simp only [Units.val_mul]
  show ((1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id * b.val * (1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id) i j = _
  simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]
  rw [Finset.sum_eq_single i.rev (fun x _ hx => if_neg fun h => hx (by rw [h, Fin.rev_rev])) (by simp)]
  simp

lemma upper_vec : W.ξ w0 W.v ≠ 0 ∧ ∀ b : GL (Fin n) L, b.val.BlockTriangular id →
    W.ξ b (W.ξ w0 W.v) = (∏ i, b.val i i ^ a i.rev) • W.ξ w0 W.v := by
  refine ⟨fun h => W.ne ?_, fun b hb => ?_⟩
  · have := congrArg (W.ξ w0⁻¹) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  · have e : b * w0 = w0 * (w0⁻¹ * b * w0) := by group
    have h1 : W.ξ (w0⁻¹ * b * w0) W.v = (∏ i, (w0⁻¹ * b * w0 : GL (Fin n) L).val i i ^ a i) • W.v :=
      W.lw _ fun i j hij => by rw [w0_conj]; exact hb (show id j.rev < id i.rev from Fin.rev_lt_rev.2 hij)
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, h1, map_smul]
    congr 1
    exact (Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [w0_conj])

lemma thetaGL_thetaGL₂ {R : Type} [CommRing R] (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := by
  ext i j
  rfl

lemma lower_vec (b : GL (Fin n) L) (hb : b.val.BlockTriangular id) :
    W.ξ (inverseTransposeHom₄ b) W.v = (∏ i, b.val i i ^ (-a i)) • W.v := by
  obtain ⟨hi, hd⟩ := (show (b⁻¹).val.BlockTriangular id ∧ ∀ i, (b⁻¹).val i i = (b.val i i)⁻¹ from by
    have h1 : (b⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
    refine ⟨h1, fun i => eq_inv_of_mul_eq_one_right ?_⟩
    have := congrFun (congrFun b.mul_inv i) i
    rwa [Matrix.mul_apply, Finset.sum_eq_single i (fun c _ hc => ?_) (by simp), Matrix.one_apply_eq] at this
    rcases lt_or_gt_of_ne hc with e | e
    · rw [hb e, zero_mul]
    · rw [h1 e, mul_zero])
  have := W.lw (inverseTransposeHom₄ b) fun i j hij => hi hij
  rw [show W.ξ (inverseTransposeHom₄ b) W.v = tensorPowerDetRep L n W.m W.k (inverseTransposeHom₄ b) W.v from rfl, this]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show (b⁻¹).val i i ^ a i = _
  rw [hd, _root_.inv_zpow, _root_.zpow_neg]

variable (j : L ≃+* ℂ)

def psi (up : Prop) : GL (Fin n) ℂ →* GL (Fin n) L :=
  if up then Matrix.GeneralLinearGroup.map j.symm.toRingHom else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map j.symm.toRingHom)

def xi (up : Prop) : GL (Fin n) ℂ →* WeilDeligneTheory.Mat (wd W) ℂ :=
  (j.toRingHom.mapMatrix : Matrix (Fin (wd W)) (Fin (wd W)) L →+* _).toMonoidHom.comp ((highestWeightRepMatrix W).comp (psi j up))

lemma xi_apply (up : Prop) (g : GL (Fin n) ℂ) (p q : Fin (wd W)) : xi W j up g p q = j (highestWeightRepMatrix W (psi j up g) p q) := rfl

lemma psi_surj (up : Prop) : Function.Surjective (psi (n := n) j up) := by
  have h : ∀ g : GL (Fin n) L, Matrix.GeneralLinearGroup.map j.symm.toRingHom
      (Matrix.GeneralLinearGroup.map j.toRingHom g) = g := fun g => by ext a b; simp
  intro g
  by_cases hu : up
  · exact ⟨Matrix.GeneralLinearGroup.map j.toRingHom g, by rw [psi, if_pos hu]; exact h g⟩
  · exact ⟨Matrix.GeneralLinearGroup.map j.toRingHom (inverseTransposeHom₄ g), by rw [psi, if_neg hu, MonoidHom.comp_apply, h, thetaGL_thetaGL₂]⟩

def hwt (up : Prop) (a : Fin n → ℤ) : Fin n → ℤ := if up then fun i => a i.rev else fun i => -a i

lemma isHighestWeight_xi (up : Prop) : DefiniteUnitaryGroup.IsHighestWeightRep (hwt up a) (xi W j up) := by
  refine ⟨?_, ⟨?_, fun V hV => ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := exists_wM_eq_sum_prod_mul_det_zpow W
    by_cases hu : up
    · refine ⟨W.k, fun p q => ∑ d, ∑ e, MvPolynomial.C (j (c d e p q)) * ∏ r, MvPolynomial.X (e r, d r), fun g p q => ?_⟩
      have h0 := g.det_ne_zero
      rw [xi_apply, hc]
      simp only [psi, if_pos hu, map_sum, map_mul, map_prod, map_zpow₀, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.GeneralLinearGroup.map_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hd : j (Matrix.GeneralLinearGroup.map j.symm.toRingHom g).val.det = g.val.det := by
        rw [show (Matrix.GeneralLinearGroup.map j.symm.toRingHom g).val = j.symm.toRingHom.mapMatrix g.val from rfl,
          ← RingHom.map_det]
        simp
      rw [hd, _root_.zpow_neg, zpow_natCast]
      simp [mul_assoc, inv_mul_cancel₀ (pow_ne_zero W.k h0)]
    · refine ⟨W.m, fun p q => ∑ d, ∑ e, MvPolynomial.C (j (c d e p q)) *
        (∏ r, (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).adjugate (d r) (e r)) *
        (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ^ W.k, fun g p q => ?_⟩
      have h0 := g.det_ne_zero
      rw [xi_apply, hc]
      have hadj : ∀ i l, MvPolynomial.eval (fun z : Fin n × Fin n => g.val z.1 z.2)
          ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).adjugate i l) = g.val.adjugate i l := fun i l => by
        have e1 := RingHom.map_adjugate (MvPolynomial.eval fun z : Fin n × Fin n => g.val z.1 z.2)
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ)
        rw [Matrix.mvPolynomialX_mapMatrix_eval] at e1
        exact (congrFun (congrFun e1 i) l)
      have hdet : MvPolynomial.eval (fun z : Fin n × Fin n => g.val z.1 z.2)
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det = g.val.det := by
        rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]
      have hent : ∀ i l, j ((psi j up g).val i l) = (g.val.det)⁻¹ * g.val.adjugate l i := fun i l => by
        simp only [psi, if_neg hu, MonoidHom.comp_apply]
        show j ((Matrix.GeneralLinearGroup.map j.symm.toRingHom g)⁻¹.val l i) = _
        rw [← map_inv]
        show j (j.symm ((g⁻¹).val l i)) = _
        rw [j.apply_symm_apply, Matrix.coe_units_inv, Matrix.inv_def]
        simp
      have hd : j (psi j up g).val.det = (g.val.det)⁻¹ := by
        show j.toRingHom _ = _
        rw [RingHom.map_det, show j.toRingHom.mapMatrix (psi j up g).val = ((g⁻¹).val)ᵀ from Matrix.ext fun i l => by
          show j ((psi j up g).val i l) = _
          rw [hent, Matrix.transpose_apply, Matrix.coe_units_inv, Matrix.inv_def]
          simp]
        rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      simp only [map_sum, map_mul, map_prod, map_pow, map_zpow₀, MvPolynomial.eval_C, Finset.sum_mul, hadj, hdet,
        hent, hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      rw [_root_.inv_zpow, _root_.zpow_neg, inv_inv, zpow_natCast, inv_pow]
      field_simp
  · have : Nontrivial W.S := ⟨⟨⟨W.v, W.vS⟩, 0, fun h => W.ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  · let co' : W.S → (Fin (wd W) → ℂ) := fun x p => j ((wb W).repr x p)
    let V' : Submodule L W.S :=
      { carrier := {x | co' x ∈ V}
        add_mem' := fun {x y} hx hy => by
          show co' (x + y) ∈ V
          have : co' (x + y) = co' x + co' y := by funext p; simp [co']
          rw [this]; exact V.add_mem hx hy
        zero_mem' := by
          show co' 0 ∈ V
          have : co' 0 = 0 := by funext p; simp [co']
          rw [this]; exact V.zero_mem
        smul_mem' := fun c x hx => by
          show co' (c • x) ∈ V
          have : co' (c • x) = j c • co' x := by funext p; simp [co']
          rw [this]; exact V.smul_mem _ hx }
    have hst : ∀ g, ∀ x ∈ V'.map W.S.subtype, tensorPowerDetRep L n W.m W.k g x ∈ V'.map W.S.subtype := by
      rintro g _ ⟨x, hx, rfl⟩
      obtain ⟨g', rfl⟩ := psi_surj j up g
      refine ⟨⟨_, W.stab _ _ x.2⟩, ?_, rfl⟩
      show co' _ ∈ V
      have : co' ⟨_, W.stab (psi j up g') _ x.2⟩ = xi W j up g' *ᵥ co' x := by
        funext p
        show j ((wb W).repr _ p) = _
        rw [← weightCoord_eq_repr]
        show j (wc W p (W.ξ (psi j up g') x.1)) = _
        rw [wc_action_eq_sum_wM, map_sum]
        simp [Matrix.mulVec, dotProduct, co', xi_apply]
      rw [this]; exact hV g' _ hx
    have hinv : ∀ z : Fin (wd W) → ℂ, co' ((wb W).equivFun.symm fun p => j.symm (z p)) = z := fun z => by
      funext p
      show j ((wb W).equivFun ((wb W).equivFun.symm fun p => j.symm (z p)) p) = z p
      rw [LinearEquiv.apply_symm_apply]
      exact j.apply_symm_apply _
    rcases W.irr _ (Submodule.map_subtype_le _ _) hst with h | h
    · left
      rw [eq_bot_iff]
      intro z hz
      have h1 : (wb W).equivFun.symm (fun p => j.symm (z p)) ∈ V' := by show co' _ ∈ V; rwa [hinv]
      have h2 := (Submodule.mem_bot L).1 (h ▸ Submodule.mem_map_of_mem (f := W.S.subtype) h1)
      rw [Submodule.mem_bot, ← hinv z]
      funext p
      rw [show (wb W).equivFun.symm (fun p => j.symm (z p)) = 0 from Subtype.ext h2]
      simp [co']
    · right
      rw [eq_top_iff]
      intro z _
      have h1 : ((wb W).equivFun.symm fun p => j.symm (z p)).1 ∈ V'.map W.S.subtype :=
        h.symm ▸ ((wb W).equivFun.symm fun p => j.symm (z p)).2
      obtain ⟨x, hx, e⟩ := h1
      have : x = (wb W).equivFun.symm fun p => j.symm (z p) := Subtype.ext e
      rw [← hinv z, ← this]; exact hx
  · have key : ∀ x : W.S, x ≠ 0 → (∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
        W.ξ (psi j up b) x.1 = j.symm (∏ i, b.val i i ^ hwt up a i) • x.1) →
        ∃ v ≠ 0, ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
          xi W j up b *ᵥ v = (∏ i, b.val i i ^ hwt up a i) • v := by
      intro x h0 hx
      refine ⟨fun p => j ((wb W).repr x p), fun h => h0 ((wb W).repr.injective (Finsupp.ext fun p => ?_)), fun b hb => ?_⟩
      · simpa using congrFun h p
      · funext p
        have e := congrArg j ((wc_action_eq_sum_wM W (psi j up b) x p).symm.trans (congrArg (wc W p) (hx b hb)))
        rw [map_smul, weightCoord_eq_repr, smul_eq_mul, map_mul, j.apply_symm_apply, map_sum] at e
        simp only [map_mul] at e
        simpa [Matrix.mulVec, dotProduct, xi_apply] using e
    have htri : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
        (Matrix.GeneralLinearGroup.map j.symm.toRingHom b).val.BlockTriangular id := fun b hb i l h => by
      show j.symm (b.val i l) = 0
      rw [hb h, map_zero]
    by_cases hu : up
    · obtain ⟨h0, h1⟩ := upper_vec W
      refine key ⟨W.ξ w0 W.v, W.stab _ _ W.vS⟩ (fun h => h0 (congrArg Subtype.val h)) fun b hb => ?_
      simp only [psi, hwt, if_pos hu]
      rw [h1 _ (htri b hb)]
      simp [map_prod, map_zpow₀]
    · refine key ⟨W.v, W.vS⟩ (fun h => W.ne (congrArg Subtype.val h)) fun b hb => ?_
      simp only [psi, hwt, if_neg hu, MonoidHom.comp_apply]
      rw [lower_vec W _ (htri b hb)]
      simp [map_prod, map_zpow₀]

end one
end ArtinGaloisProofs.WeightConventionPairing
