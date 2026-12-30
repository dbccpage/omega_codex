import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] {g : ℕ} {α β α' β' : Fin g → GL n A}
theorem vl_map_comp₂ (f : A →+* B) (α β : Fin g → GL n A) (i) : vl (GeneralLinearGroup.map f ∘ α) (GeneralLinearGroup.map f ∘ β) i = (vl α β i).map f := by cases i <;> rfl
theorem eq_and_eq_of_generatorValues_eq (h : vl α β = vl α' β') : α = α' ∧ β = β' :=
  ⟨funext fun i => Units.ext (congrFun h (.inl i)), funext fun i => Units.ext (congrFun h (.inr i))⟩
theorem surfaceRelation_map_eq_one (f : A →+* B) (h : rel α β = 1) : rel (GeneralLinearGroup.map f ∘ α) (GeneralLinearGroup.map f ∘ β) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, h, map_one]
omit [Fintype n] [DecidableEq n] in
theorem map_quotient_eq_iff_sub_mem (K : Ideal A) (M N : Matrix n n A) : M.map (Ideal.Quotient.mk K) = N.map (Ideal.Quotient.mk K) ↔ ∀ k l, (M - N) k l ∈ K := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, Ideal.Quotient.eq, Matrix.sub_apply]
theorem surfaceRelation_congr_mod_ideal (lk : LinearisedRelationProperties) (K : Ideal A) (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) :
    (∀ k l, ((rel α' β').1 - (rel α β).1) k l ∈ K) ∧ ∀ ξ k l, (RelationDerivative α' β' ξ - RelationDerivative α β ξ) k l ∈ K := by
  have e := fun i => (map_quotient_eq_iff_sub_mem K _ _).2 (h i)
  obtain ⟨a, b⟩ := eq_and_eq_of_generatorValues_eq (funext fun i => (vl_map_comp₂ _ α' β' i).trans ((e i).trans (vl_map_comp₂ _ α β i).symm))
  refine ⟨(map_quotient_eq_iff_sub_mem K _ _).1 ?_, fun ξ => (map_quotient_eq_iff_sub_mem K _ _).1 ?_⟩
  · have := ProSigmaSurfaceGroups.map_surfaceRel (GeneralLinearGroup.map (Ideal.Quotient.mk K)) α' β'
    rw [a, b, ← ProSigmaSurfaceGroups.map_surfaceRel] at this
    exact congrArg Units.val this
  · rw [← (lk A n g α β).2.2.1 _ _ _ _ (vl_map_comp₂ _ α β), ← (lk A n g α' β').2.2.1 _ _ _ _ (vl_map_comp₂ _ α' β'), a, b]
omit [Fintype n] [DecidableEq n] in
theorem exists_eq_smul_of_mem_span_singleton_mul {K : Ideal A} {J : A} {M : Matrix n n A} (h : ∀ k l, M k l ∈ Ideal.span {J} * K) : ∃ c : Matrix n n A, (∀ k l, c k l ∈ K) ∧ M = J • c := by
  choose c h1 h2 using fun k l => Ideal.mem_span_singleton_mul.1 (h k l)
  exact ⟨of c, h1, Matrix.ext fun k l => (h2 k l).symm⟩
theorem hd_of_sub_mem_ideal_mul (lk : LinearisedRelationProperties) {K J o ξ} (H : IsGeneratorCorrectionData α β K J o ξ) (h : ∀ i k l, (vl α' β' i - vl α β i) k l ∈ Ideal.span {J} * K) : IsGeneratorCorrectionData α' β' K J o ξ := by
  refine ⟨H.1, fun x hx => ?_⟩
  obtain ⟨S, a, b⟩ := H.2 x hx
  obtain ⟨c, d, e⟩ := exists_eq_smul_of_mem_span_singleton_mul ((surfaceRelation_congr_mod_ideal lk _ h).2 (ξ x))
  refine ⟨c + S, by rw [smul_add, ← e, ← a, sub_add_cancel], fun y hy => ?_⟩
  rw [add_sub_assoc]
  exact K.add_mem (d _ _) (b y hy)
theorem isGeneratorCorrectionData_map (lk : LinearisedRelationProperties) {K J o ξ} (H : IsGeneratorCorrectionData α β K J o ξ) (f : A →+* B) {K' : Ideal B} (h : ∀ x ∈ K, f x ∈ K') (j : f J ∈ nonZeroDivisors B) :
    IsGeneratorCorrectionData (GeneralLinearGroup.map f ∘ α) (GeneralLinearGroup.map f ∘ β) K' (f J) o fun x i => (ξ x i).map f := by
  refine ⟨j, fun x hx => ?_⟩
  obtain ⟨S, a, b⟩ := H.2 x hx
  refine ⟨S.map f, ?_, fun y hy => ?_⟩
  · rw [(lk A n g α β).2.2.1 _ _ _ _ (vl_map_comp₂ _ α β), a]
    ext; simp
  · convert h _ (b y hy)
    simp [single, apply_ite f]
theorem exists_universal_correction (lk : LinearisedRelationProperties) (hr : RelationHenselLemma) {O σ : Type} [CommRing O] [Finite σ] {α β : Fin g → GL n (MvPowerSeries σ O)} {J o ξ}
    (H : IsGeneratorCorrectionData α β (RingHom.ker MvPowerSeries.constantCoeff) J o ξ) (r : rel α β = 1) (ε : Fin g ⊕ Fin g → Matrix n n (MvPowerSeries σ O))
    (e : ∀ i k l, MvPowerSeries.constantCoeff (ε i k l) = 0) : ∃ α' β' : Fin g → GL n (MvPowerSeries σ O), rel α' β' = 1 ∧
      (∀ i k l, vl α' β' i k l 0 = vl α β i k l 0) ∧ ∀ (B : Type) [CommRing B] (f : MvPowerSeries σ O →+* B) (a b : Fin g → GL n B),
        (∀ x, MvPowerSeries.constantCoeff x = 0 → f x ∈ Ideal.jacobson ⊥) → f J ∈ nonZeroDivisors B → rel a b = 1 →
        (∀ i, vl a b i = (vl α β i + J ^ 2 • ε i).map f) → ∀ i, (vl α' β' i).map f = vl a b i := by
  let c : MvPowerSeries σ O →+* O := MvPowerSeries.constantCoeff
  have u : ∀ i, IsUnit (vl α β i + J ^ 2 • ε i) := fun i => by
    rw [isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
    convert (Sum.elim α β i).isUnit.map c.mapMatrix using 1
    ext; simp [e, c, vl]
  have v : ∀ i, vl (fun i => (u (.inl i)).unit) (fun i => (u (.inr i)).unit) i = vl α β i + J ^ 2 • ε i := by rintro (_ | _) <;> rfl
  generalize (fun i => (u (.inl i)).unit) = α1, (fun i => (u (.inr i)).unit) = β1 at v
  have H1 : IsGeneratorCorrectionData α1 β1 (RingHom.ker c) J o ξ := hd_of_sub_mem_ideal_mul lk H fun i k l => by
    rw [v, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, sq, mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self J) (Ideal.mul_mem_left _ _ (e i k l))
  obtain ⟨d, d1, d2⟩ := exists_eq_smul_of_mem_span_singleton_mul (surfaceRelation_congr_mod_ideal lk (Ideal.span {J ^ 2} * RingHom.ker c) (α := α) (β := β) (α' := α1) (β' := β1) fun i k l => by
    rw [v, add_sub_cancel_left]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (e i k l)).1
  obtain ⟨W, α', β', w1, w2, w3, w4⟩ := hr.2 O σ n g α1 β1 J o ξ d H1 (by rw [← d2, r]; simp) d1
  have w5 : ∀ x, c (W x) = 0 := w2
  refine ⟨α', β', w3, fun i k l => ?_, fun B _ f a b f1 f2 f3 f4 i => ?_⟩
  · show c (vl α' β' i k l) = c (vl α β i k l)
    rw [w4]
    simp [v, e, c, Matrix.sum_apply, show ∀ x, MvPowerSeries.constantCoeff (W x) = 0 from w2]
  · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_generatorValues_eq (funext fun i => (f4 i).trans ((congrArg (Matrix.map · f) (v i)).symm.trans (vl_map_comp₂ f α1 β1 i).symm))
    have k : vl (GeneralLinearGroup.map f ∘ α') (GeneralLinearGroup.map f ∘ β') = vl (GeneralLinearGroup.map f ∘ α1) (GeneralLinearGroup.map f ∘ β1) +
        f J • ∑ x, (f ∘ W) x • fun i => (ξ x i).map f := by
      ext i k l
      simp [vl_map_comp₂, w4, Matrix.sum_apply]
    have := hr.1 B n g _ _ _ _ o _ _ _ (f ∘ W) (isGeneratorCorrectionData_map lk H1 f f1 f2) le_rfl f3 (surfaceRelation_map_eq_one f w3) (by simp [w1]) (fun x => f1 _ (w5 x)) k
    rw [← vl_map_comp₂, k, this]
    simp
theorem matrix_eq_of_trace_eq_of_apply_eq {o : n} {M N : Matrix n n A} (t : M.trace = N.trace) (h : ∀ y ≠ (o, o), M y.1 y.2 = N y.1 y.2) : M = N := by
  ext k l
  by_cases e : (k, l) = (o, o)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only [trace, diag_apply] at t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.add_sum_erase _ (fun i => N i i) (Finset.mem_univ l),
      Finset.sum_congr rfl fun i hi => h (i, i) fun z => (Finset.mem_erase.1 hi).1 (Prod.mk.inj z).1] at t
    exact add_right_cancel t
  · exact h _ e
theorem exists_isGeneratorCorrectionData (lk : LinearisedRelationProperties) [NoZeroDivisors A] {F : Type} [Field F] (f : A →+* F) (o : n) (r : rel α β = 1)
    (s : ∀ Z, (∀ i, Z * (vl α β i).map f = (vl α β i).map f * Z) → ∃ s, Z = scalar n s)
    (d : ∀ a : (n × n) × (Fin g ⊕ Fin g) × n × n → F, ∃ c ≠ (0 : F), ∀ i, ∃ x, f x = c * a i) : ∃ J ξ, f J ≠ 0 ∧ IsGeneratorCorrectionData α β ⊥ J o ξ := by
  have w : ∀ (R : Type) [CommRing R] (x : n × n), ∃ W : Matrix n n R, W.trace = 0 ∧ ∀ y ≠ (o, o), W y.1 y.2 = single x.1 x.2 (1 : R) y.1 y.2 := fun R _ x =>
    ⟨single x.1 x.2 1 - single o o (single x.1 x.2 (1 : R)).trace, by simp, fun y hy => by
      rw [Matrix.sub_apply, single_apply_of_ne _ _ _ _ _ fun z => hy (Prod.ext z.1.symm z.2.symm), sub_zero]⟩
  choose W w1 w2 using w
  have L := lk F n g (GeneralLinearGroup.map f ∘ α) (GeneralLinearGroup.map f ∘ β)
  have L0 := lk A n g α β
  choose ζ hζ using fun x => (L.2.2.2.2.2 (surfaceRelation_map_eq_one f r)).2 (Field.toIsField F) (by simpa only [vl_map_comp₂] using s) _ (w1 F x)
  obtain ⟨c, c0, hc⟩ := d fun i => ζ i.1 i.2.1 i.2.2.1 i.2.2.2
  choose ξ0 h0 using hc
  let ξ1 : n × n → Fin g ⊕ Fin g → Matrix n n A := fun x i => of fun k l => ξ0 (x, i, k, l)
  have h1 : ∀ x, (RelationDerivative α β (ξ1 x)).map f = c • W F x := fun x => by
    rw [← L0.2.2.1 _ _ _ _ (vl_map_comp₂ f α β), ← hζ, ← L.1.map_smul]
    congr 1
    ext i k l
    exact h0 _
  let M : Matrix {x // x ≠ (o, o)} {x // x ≠ (o, o)} A := of fun y x => RelationDerivative α β (ξ1 x) y.1.1 y.1.2
  have sg : ∀ (R : Type) [CommRing R] (x y : {x // x ≠ (o, o)}), W R x y.1.1 y.1.2 = (1 : Matrix _ _ R) y x := fun R _ x y => by
    rw [w2 R x y y.2, Matrix.one_apply, Matrix.single_apply]
    exact if_congr ⟨fun z => Subtype.ext (Prod.ext z.1.symm z.2.symm), fun z => by simp [z]⟩ rfl rfl
  have h2 : f.mapMatrix M = c • 1 := by
    ext y x
    rw [Matrix.smul_apply, ← sg]
    exact congrFun (congrFun (h1 x) _) _
  have h3 : f M.det ≠ 0 := by
    rw [RingHom.map_det, h2]
    simp [c0]
  refine ⟨M.det, fun x => if h : x ≠ (o, o) then ∑ v, M.adjugate v ⟨x, h⟩ • ξ1 v else 0, h3, mem_nonZeroDivisors_of_ne_zero fun z => h3 (by rw [z, map_zero]),
    fun x hx => ⟨W A x, matrix_eq_of_trace_eq_of_apply_eq (o := o) (by rw [L0.2.1, trace_smul, w1, smul_zero]) fun y hy => ?_, fun y hy => by rw [Matrix.sub_apply, w2 A x y hy, sub_self]; rfl⟩⟩
  have h4 := congrFun (congrFun (mul_adjugate M) ⟨y, hy⟩) ⟨x, hx⟩
  rw [Matrix.smul_apply, ← sg] at h4
  simp only [dif_pos hx]
  rw [Matrix.smul_apply, ← h4, ← L0.1.mk'_apply, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.B
