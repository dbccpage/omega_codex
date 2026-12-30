import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusConjugateLift.BreuilKisinRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem uniformiser_of_eq_base (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) :
    BreuilKisin.Un B.𝒦 X.u := by
  refine ⟨inferInstance, B.π, ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩, ?_⟩
  rw [hX]; exact B.h5.untilt

section
variable (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x)
include hX

theorem exists_subring_breuilKisinCoeffSubmodule : ∃ T₀ : Subring (IntegersTensorAinf E), ∀ r, r ∈ T₀ ↔ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := by
  obtain ⟨S, hS⟩ := exists_subring_eq_breuilKisinRing (uniformiser_of_eq_base B X hX)
  refine ⟨(BreuilKisin.E.SO E S).toSubring, fun r => ?_⟩
  rw [← BreuilKisin.E.SO_eq S hS]
  exact Iff.trans Subalgebra.mem_toSubring (Subalgebra.mem_toSubmodule _).symm

omit hX in
theorem det_red (ψ : SpecialFibreComponents E) (M : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) : red ψ M.det = (M.map (red ψ)).det :=
  RingHom.map_det (red ψ).toRingHom M

theorem glOf (R : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hR : ∀ a b, R a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (z : SpecialFibreComponents E → GL (Fin n) X.S) (hz : ∀ ψ, R.map (red ψ) = (z ψ).val.map X.S.subtype) :
    ∃ Z : GL (Fin n) (IntegersTensorAinf E), Z.val = R ∧ ∀ a b, Z⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := by
  obtain ⟨T₀, hT⟩ := exists_subring_breuilKisinCoeffSubmodule B X hX
  have hdet : R.det ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := by
    let R' : Matrix (Fin n) (Fin n) T₀ := Matrix.of fun a b => ⟨R a b, (hT _).2 (hR a b)⟩
    have e : R = T₀.subtype.mapMatrix R' := rfl
    rw [← hT, e, ← RingHom.map_det]; exact (R'.det).2
  have hu : IsUnit R.det := by
    obtain ⟨r', -, e⟩ := X.unitS _ hdet fun ψ => by
      rw [det_red, hz ψ]
      exact (RingHom.map_det X.S.subtype (z ψ).val) ▸ (Matrix.isUnits_det_units (z ψ)).map _
    exact IsUnit.of_mul_eq_one _ e
  obtain ⟨Z, hZ⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
  refine ⟨Z, hZ, fun a b => ?_⟩
  have S3 : ∀ w : (IntegersTensorAinf E)ˣ, w.val ∈ T₀ → w⁻¹.val ∈ T₀ := fun w hw => by
    obtain ⟨r', r'1, e⟩ := X.unitS _ ((hT _).1 hw) fun ψ => w.isUnit.map (red ψ)
    rw [Units.inv_eq_of_mul_eq_one_right e]; exact (hT _).2 r'1
  exact (hT _).1 (GL_inv_mem T₀ S3 Z (fun a b => (hT _).2 (by rw [hZ]; exact hR a b)) a b)

theorem liftGL (z : SpecialFibreComponents E → GL (Fin n) X.S) :
    ∃ Z : GL (Fin n) (IntegersTensorAinf E), (∀ a b, Z.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧
      (∀ a b, Z⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧ ∀ ψ, Z.val.map (red ψ) = (z ψ).val.map X.S.subtype := by
  choose r r1 r2 using fun a b : Fin n =>
    X.liftS (fun ψ => ((z ψ).val a b : Fl p)) (fun ψ => ((z ψ).val a b).2)
  have hmap : ∀ ψ, (Matrix.of r).map (red ψ) = (z ψ).val.map X.S.subtype :=
    fun ψ => Matrix.ext fun a b => r2 a b ψ
  obtain ⟨Z, hZ, hZi⟩ := glOf B X hX (Matrix.of r) r1 z hmap
  exact ⟨Z, fun a b => by rw [hZ]; exact r1 a b, hZi, fun ψ => by rw [hZ]; exact hmap ψ⟩

omit hX in
theorem red_xi_ne (τ : SgK B.𝒦 E) (ψ : SpecialFibreComponents E) : red ψ (X.ξ τ) ≠ 0 := by
  by_cases h : ψ = X.j τ
  · rw [h]; exact (X.act τ).ne_zero_iff.2 X.u0
  · exact (X.inact τ ψ h).ne_zero

theorem liftPar (τ : SgK B.𝒦 E) (a : ℕ) (q q' : SpecialFibreComponents E → GL (Fin n) X.S)
    (h : ∀ ψ, (q' ψ).val.map X.S.subtype * Dm n (red ψ (X.ξ τ)) a =
      Dm n (red ψ (X.ξ τ)) a * (q ψ).val.map X.S.subtype) :
    ∃ Q Q' : GL (Fin n) (IntegersTensorAinf E), (∀ i j, Q.val i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧ (∀ i j, Q⁻¹.val i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧
      (∀ i j, Q'.val i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧ (∀ i j, Q'⁻¹.val i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧
      (∀ ψ, Q.val.map (red ψ) = (q ψ).val.map X.S.subtype) ∧
      (∀ ψ, Q'.val.map (red ψ) = (q' ψ).val.map X.S.subtype) ∧
      Q'.val * Dm n (X.ξ τ) a = Dm n (X.ξ τ) a * Q.val := by
  have hu := uniformiser_of_eq_base B X hX
  set ξ := X.ξ τ with hξ
  have h1 : ξ ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := X.ξS τ
  choose y y1 y2 using fun i j : Fin n => X.liftS (fun ψ =>
    if ¬ i.val < a ∧ j.val < a then ((q' ψ).val i j : Fl p) else ((q ψ).val i j : Fl p))
    (fun ψ => by split_ifs; exacts [((q' ψ).val i j).2, ((q ψ).val i j).2])
  have h' : ∀ ψ i j, ((q' ψ).val i j : Fl p) * (if j.val < a then red ψ ξ else 1) =
      (if i.val < a then red ψ ξ else 1) * ((q ψ).val i j : Fl p) := fun ψ i j => by
    simpa only [Dm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Subring.coe_subtype]
      using congrFun (congrFun (h ψ) i) j
  let RQ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := Matrix.of fun i j =>
    if ¬ i.val < a ∧ j.val < a then ξ * y i j else y i j
  let RQ' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := Matrix.of fun i j =>
    if i.val < a ∧ ¬ j.val < a then ξ * y i j else y i j
  have m1 : ∀ i j, RQ i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i j => by
    simp only [RQ, Matrix.of_apply]; split_ifs
    exacts [breuilKisinCoeffSubmodule_mul hu h1 (y1 i j), y1 i j]
  have m2 : ∀ i j, RQ' i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i j => by
    simp only [RQ', Matrix.of_apply]; split_ifs
    exacts [breuilKisinCoeffSubmodule_mul hu h1 (y1 i j), y1 i j]
  have r1 : ∀ ψ, RQ.map (red ψ) = (q ψ).val.map X.S.subtype := fun ψ => Matrix.ext fun i j => by
    have := h' ψ i j
    have e := y2 i j ψ
    simp only [RQ, Matrix.map_apply, Matrix.of_apply, Subring.coe_subtype]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
      simp only [hi, hj, if_true, if_false, not_true, not_false_iff, and_true, and_false, and_self,
        mul_one, one_mul, map_mul] at this e ⊢
    all_goals first | exact e | (rw [e, ← this, mul_comm])
  have r2 : ∀ ψ, RQ'.map (red ψ) = (q' ψ).val.map X.S.subtype := fun ψ => Matrix.ext fun i j => by
    have := h' ψ i j
    have e := y2 i j ψ
    simp only [RQ', Matrix.map_apply, Matrix.of_apply, Subring.coe_subtype]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
      simp only [hi, hj, if_true, if_false, not_true, not_false_iff, and_true, and_false, and_self,
        mul_one, one_mul, map_mul] at this e ⊢
    · rw [e]; exact (mul_left_cancel₀ (red_xi_ne B X τ ψ) (by rw [← this, mul_comm])).symm
    · rw [e, this]
    · exact e
    · rw [e]; exact this.symm
  obtain ⟨Q, q1, q2⟩ := glOf B X hX RQ m1 q r1
  obtain ⟨Q', k1, k2⟩ := glOf B X hX RQ' m2 q' r2
  refine ⟨Q, Q', fun i j => q1 ▸ m1 i j, q2, fun i j => k1 ▸ m2 i j, k2, fun ψ => q1 ▸ r1 ψ,
    fun ψ => k1 ▸ r2 ψ, ?_⟩
  rw [q1, k1]
  ext1 i j
  by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
    simp only [RQ, RQ', Dm, hi, hj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, if_true,
      if_false, not_true, not_false_iff, and_true, and_false, mul_one, one_mul, and_self, mul_comm]
end

section
variable (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) {N : ℕ}
  (st : Fin N → SgK B.𝒦 E × ℕ)

theorem map_mul_red (ψ : SpecialFibreComponents E) (M M' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) :
    (M * M').map (red ψ) = M.map (red ψ) * M'.map (red ψ) :=
  Matrix.map_mul (f := (red ψ).toRingHom)

theorem red_spec (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (ψ : SpecialFibreComponents E) (i : Fin (N + 1)) :
    (X.red st h ψ i).val.map X.S.subtype = (h i).val.map (red ψ) := by
  have ex : ∃ g : GL (Fin n) X.S, g.val.map X.S.subtype = (h i).val.map (red ψ) := by
    let V : Matrix (Fin n) (Fin n) X.S := Matrix.of fun a b =>
      ⟨red ψ ((h i).val a b), X.redS ψ _ (hh i a b).1⟩
    let W : Matrix (Fin n) (Fin n) X.S := Matrix.of fun a b =>
      ⟨red ψ ((h i)⁻¹.val a b), X.redS ψ _ (hh i a b).2⟩
    have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) X.S => M.map X.S.subtype :=
      Matrix.map_injective Subtype.val_injective
    have eV : V.map X.S.subtype = (h i).val.map (red ψ) := rfl
    have eW : W.map X.S.subtype = (h i)⁻¹.val.map (red ψ) := rfl
    have one : (1 : Matrix (Fin n) (Fin n) X.S).map X.S.subtype = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have one' : (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)).map (red ψ) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have hVW : V * W = 1 := inj (by
      change (V * W).map X.S.subtype = (1 : Matrix (Fin n) (Fin n) X.S).map X.S.subtype
      rw [Matrix.map_mul, eV, eW, one, ← map_mul_red, Units.mul_inv, one'])
    have hWV : W * V = 1 := inj (by
      change (W * V).map X.S.subtype = (1 : Matrix (Fin n) (Fin n) X.S).map X.S.subtype
      rw [Matrix.map_mul, eV, eW, one, ← map_mul_red, Units.inv_mul, one'])
    exact ⟨⟨V, W, hVW, hWV⟩, rfl⟩
  exact Classical.epsilon_spec ex

theorem red_eq {h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)}
    (e : ∀ ψ i, (h i).val.map (red ψ) = (h' i).val.map (red ψ)) : X.red st h = X.red st h' := by
  funext ψ i
  change Classical.epsilon _ = Classical.epsilon _
  congr 1
  funext g
  rw [e ψ i]

theorem mulMem (hu : BreuilKisin.Un B.𝒦 X.u) {M M' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)}
    (hM : ∀ a b, M a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) (hM' : ∀ a b, M' a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) (a b : Fin n) :
    (M * M') a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => breuilKisinCoeffSubmodule_mul hu (hM a k) (hM' k b)

theorem liftEq (hX : X.u = B.x) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h)
    (hP' : X.ExactPositionPoint st h') (hQ : (X.sf n st).SameLatticeChain (X.red st h) (X.red st h')) :
    ∃ (h'' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (C : GL (Fin n) (IntegersTensorAinf E)), X.ExactPositionPoint st h'' ∧
      X.red st h'' = X.red st h' ∧ (∀ a b, C.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u) ∧
      X.mat st h'' = C⁻¹.val * X.mat st h * C.val.map (coeffTensorMap _ φA) := by
  have hu := uniformiser_of_eq_base B X hX
  obtain ⟨c, q, q', a1, a2⟩ := hQ
  obtain ⟨C, C1, C1i, C2⟩ := liftGL B X hX c
  have hrel : ∀ i ψ, (q' ψ i).val.map X.S.subtype * Dm n (red ψ (X.ξ (st i).1)) (st i).2 =
      Dm n (red ψ (X.ξ (st i).1)) (st i).2 * (q ψ i).val.map X.S.subtype := fun i ψ => by
    have := congrArg (fun M => M.map X.S.subtype) (a1 ψ i)
    simp only [Matrix.map_mul, partialDiagonal_map] at this
    exact this
  choose Q Q' b1 b1i b2 b2i b3 b4 b5 using fun i =>
    liftPar B X hX (st i).1 (st i).2 (fun ψ => q ψ i) (fun ψ => q' ψ i) (hrel i)
  let C' : GL (Fin n) (IntegersTensorAinf E) := Matrix.GeneralLinearGroup.map (coeffTensorMap (OE E) φA).toRingHom C
  have nC : ∀ a b, C'.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun a b => breuilKisinCoeffSubmodule_phi hu (C1 a b)
  have nCi : ∀ a b, C'⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun a b => by
    rw [← map_inv]; exact breuilKisinCoeffSubmodule_phi hu (C1i a b)
  let h'' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E) := fun i =>
    ((Fin.cons C Q : Fin (N + 1) → _) i)⁻¹ * h i * (Fin.snoc Q' C' : Fin (N + 1) → _) i
  have em : X.mat st h'' = C⁻¹.val * X.mat st h * C'.val :=
    tupleProduct_conj (fun i => (h i).val) _ C C' Q Q' b5
  have cs1 : ∀ i a b, ((Fin.cons C Q : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧
      ((Fin.cons C Q : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i => by
    induction i using Fin.cases
    · exact fun a b => ⟨C1 a b, C1i a b⟩
    · exact fun a b => ⟨b1 _ a b, b1i _ a b⟩
  have cs2 : ∀ i a b, ((Fin.snoc Q' C' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧
      ((Fin.snoc Q' C' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i => by
    induction i using Fin.lastCases
    · rw [Fin.snoc_last]; exact fun a b => ⟨nC a b, nCi a b⟩
    · rw [Fin.snoc_castSucc]; exact fun a b => ⟨b2 _ a b, b2i _ a b⟩
  have hh'' : ∀ i a b, (h'' i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧ (h'' i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u :=
    fun i a b => by
      constructor
      · simp only [h'', Units.val_mul]
        exact mulMem B X hu (mulMem B X hu (fun a b => (cs1 i a b).2) (fun a b => (hP.1 i a b).1))
          (fun a b => (cs2 i a b).1) a b
      · simp only [h'', mul_inv_rev, inv_inv, Units.val_mul]
        exact mulMem B X hu (fun a b => (cs2 i a b).2)
          (mulMem B X hu (fun a b => (hP.1 i a b).2) (fun a b => (cs1 i a b).1)) a b
  let Gr := fun ψ : SpecialFibreComponents E => Matrix.GeneralLinearGroup.map (n := Fin n) (red ψ).toRingHom
  let Gs := Matrix.GeneralLinearGroup.map (n := Fin n) X.S.subtype
  have rc : ∀ ψ i, Gr ψ ((Fin.cons C Q : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i) =
      Gs ((Fin.cons (c ψ) (q ψ) : Fin (N + 1) → GL (Fin n) X.S) i) := fun ψ i => by
    induction i using Fin.cases
    · exact Units.ext (C2 ψ)
    · exact Units.ext (b3 _ ψ)
  have rs : ∀ ψ i, Gr ψ ((Fin.snoc Q' C' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) i) =
      Gs ((Fin.snoc (q' ψ) (Matrix.GeneralLinearGroup.map (X.sf n st).φ (c ((X.sf n st).prev ψ))) :
        Fin (N + 1) → GL (Fin n) X.S) i) := fun ψ i => by
    induction i using Fin.lastCases
    · rw [Fin.snoc_last, Fin.snoc_last]
      refine Units.ext (Matrix.ext fun a b => ?_)
      change red ψ (coeffTensorMap (OE E) φA (C.val a b)) = (frobenius (Fl p) p) (((c (frobeniusInvComponent ψ)).val a b : X.S) : Fl p)
      rw [O.red_φ, frobenius_def]
      exact congrArg (· ^ p) (congrFun (congrFun (C2 (frobeniusInvComponent ψ)) a) b)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact Units.ext (b4 _ ψ)
  have rh : ∀ ψ i, Gr ψ (h i) = Gs (X.red st h ψ i) := fun ψ i =>
    Units.ext (red_spec B X st h hP.1 ψ i).symm
  have e2 : ∀ ψ i, (h'' i).val.map (red ψ) = (h' i).val.map (red ψ) := fun ψ i => by
    rw [← red_spec B X st h' hP'.1 ψ i]
    have : Gr ψ (h'' i) = Gs (X.red st h' ψ i) := by
      rw [a2 ψ i]
      simp only [h'', map_mul, map_inv, rc, rs, rh]
    exact congrArg Units.val this
  have hred : X.red st h'' = X.red st h' := red_eq B X st e2
  refine ⟨h'', C, ⟨hh'', hred ▸ hP'.2.1, ?_⟩, hred, C1, em⟩
  obtain ⟨H, H', eH⟩ := hP.2.2
  let f := (coeffAinfToBdRPlus p (OE E)).comp (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))
  have h0 : ∃ H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), (X.mat st h).map f =
      H.val * Del (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) * H'.val :=
    ⟨H, H', by rw [← eH, Matrix.map_map]; rfl⟩
  obtain ⟨K, K', eK⟩ := exact_conj f C⁻¹ C' (X.mat st h) _ h0
  exact ⟨K, K', by rw [em, Matrix.map_map]; exact eK⟩
end

end ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
