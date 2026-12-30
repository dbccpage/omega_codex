import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open MvPolynomial ProPGrothendieck.SenTheoryCharts
open scoped IntermediateField Pointwise
section
variable {k L Ω ι : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]
def adjoinInclusion (t : L) (F : IntermediateField k Ω) (h : algebraMap L Ω t ∈ F) : k⟮t⟯ →+* F :=
  ((algebraMap L Ω).comp (algebraMap k⟮t⟯ L)).codRestrict F fun a => by
    have : k⟮t⟯ ≤ F.comap (IsScalarTower.toAlgHom k L Ω) := IntermediateField.adjoin_simple_le_iff.2 h
    exact this a.2
theorem exists_restriction_hom_to_function_field [IsAlgClosed L] (t : L) [Algebra.IsAlgebraic k⟮t⟯ L] (F : IntermediateField k Ω) (h : algebraMap L Ω t ∈ F) :
    ∃ ρ : (Ω ≃ₐ[F] Ω) →* (L ≃ₐ[k] L), ∀ s z, algebraMap L Ω (ρ s z) = s (algebraMap L Ω z) := by
  let _ := (adjoinInclusion t F h).toAlgebra
  have : IsScalarTower k⟮t⟯ F Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure k⟮t⟯ L := ⟨inferInstance, inferInstance⟩
  have e : ∀ s : Ω ≃ₐ[F] Ω, ∃ r : L ≃ₐ[k] L, ∀ z, algebraMap L Ω (r z) = s (algebraMap L Ω z) := fun s =>
    ⟨((s.restrictScalars k⟮t⟯).restrictNormal L).restrictScalars k, fun z => (s.restrictScalars k⟮t⟯).restrictNormal_commutes L z⟩
  choose r e using e
  exact ⟨.mk' r fun a b => AlgEquiv.ext fun z => (algebraMap L Ω).injective (by simp only [AlgEquiv.mul_apply, e]), e⟩
theorem exists_algEquiv_adjoin_of_fixes₄ {A : Set Ω} (s : Ω ≃+* Ω) (h : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω c) (a : ∀ x ∈ A, s x = x) :
    ∃ s' : Ω ≃ₐ[IntermediateField.adjoin k A] Ω, ∀ z, s' z = s z := by
  refine ⟨AlgEquiv.ofRingEquiv (f := s) fun x => ?_, fun _ => rfl⟩
  obtain ⟨x, m⟩ := x
  change s x = x
  induction m using IntermediateField.adjoin_induction with
  | mem x m => exact a x m
  | algebraMap c => exact h c
  | add x y _ _ u v => rw [map_add, u, v]
  | inv x _ u => rw [map_inv₀, u]
  | mul x y _ _ u v => rw [map_mul, u, v]
theorem mem_valuationSubring_of_mem_integralClosure {R : Subalgebra k Ω} (W : ValuationSubring Ω) (h : ∀ x ∈ R, x ∈ W) {y : Ω} (m : y ∈ integralClosure R Ω) : y ∈ W := by
  have := IsIntegral.map_of_comp_eq (T := W) (R.val.toRingHom.codRestrict W fun x => h x x.2) (RingHom.id Ω) rfl m
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (show z.1 = y from e) ▸ z.2
variable [Algebra (MvPolynomial ι L) Ω] [IsScalarTower L (MvPolynomial ι L) Ω] [FaithfulSMul (MvPolynomial ι L) Ω]
omit [FaithfulSMul (MvPolynomial ι L) Ω] in
theorem algebraMap_mvPolynomial_C (z : L) : algebraMap (MvPolynomial ι L) Ω (C z) = algebraMap L Ω z := (IsScalarTower.algebraMap_apply L (MvPolynomial ι L) Ω z).symm
theorem exists_valuationSubring_extending_with_X_mem (V : ValuationSubring L) : ∃ W : ValuationSubring Ω, (∀ j, algebraMap (MvPolynomial ι L) Ω (X j) ∈ W) ∧ (∀ z ∈ V, algebraMap L Ω z ∈ W) ∧
    ∀ z ∈ V.nonunits, algebraMap L Ω z ∈ W.nonunits := by
  let S : Subring (MvPolynomial ι L) := V.toSubring.comap constantCoeff
  let e := S.equivMapOfInjective _ (FaithfulSMul.algebraMap_injective (MvPolynomial ι L) Ω)
  let g : S →+* V := (constantCoeff.comp S.subtype).codRestrict V fun x => x.2
  obtain ⟨W, a, b⟩ := ((IsLocalRing.maximalIdeal V).comap (g.comp e.symm.toRingHom)).image_subset_nonunits_valuationSubring (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
  have c : ∀ z ∈ V, C z ∈ S := fun z m => by simpa [S] using m
  refine ⟨W, fun j => a ⟨_, by simp [S], rfl⟩, fun z m => a ⟨_, c z m, algebraMap_mvPolynomial_C z⟩, fun z m => b ⟨e ⟨_, c z (V.nonunits_subset m)⟩, ?_, algebraMap_mvPolynomial_C z⟩⟩
  change g (e.symm (e _)) ∈ IsLocalRing.maximalIdeal V
  rw [e.symm_apply_apply, ← ValuationSubring.coe_mem_nonunits_iff]
  change constantCoeff (C z : MvPolynomial ι L) ∈ _
  rwa [constantCoeff_C]
variable [Algebra.IsAlgebraic (MvPolynomial ι L) Ω]
theorem exists_ringEquiv_extending_fixing_X [IsAlgClosed Ω] (r : L ≃+* L) : ∃ s : Ω ≃+* Ω, (∀ z, s (algebraMap L Ω z) = algebraMap L Ω (r z)) ∧
    ∀ j, s (algebraMap (MvPolynomial ι L) Ω (X j)) = algebraMap (MvPolynomial ι L) Ω (X j) := by
  have : IsAlgClosure (MvPolynomial ι L) Ω := ⟨inferInstance, inferInstance⟩
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (mapEquiv ι r), fun z => ?_, fun j => ?_⟩
  · rw [← algebraMap_mvPolynomial_C (ι := ι), ← algebraMap_mvPolynomial_C (ι := ι), IsAlgClosure.equivOfEquiv_algebraMap]; simp
  · rw [IsAlgClosure.equivOfEquiv_algebraMap]; simp
theorem isAlgebraic_of_X_mem_intermediateField (t : L) [Algebra.IsAlgebraic k⟮t⟯ L] (F : IntermediateField k Ω) (h : algebraMap L Ω t ∈ F) (x : ∀ j, algebraMap (MvPolynomial ι L) Ω (X j) ∈ F) :
    Algebra.IsAlgebraic F Ω := by
  have m : ∀ f, algebraMap (MvPolynomial ι L) Ω f ∈ algebraicClosure F Ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C z => rw [algebraMap_mvPolynomial_C]; exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic z).ringHom_of_comp_eq (adjoinInclusion t F h) (algebraMap L Ω) (RingHom.injective _) rfl)
    | add f g u v => rw [map_add]; exact add_mem u v
    | mul_X f j u => rw [map_mul]; exact mul_mem u ((algebraicClosure F Ω).algebraMap_mem ⟨_, x j⟩)
  have : Algebra.IsAlgebraic (algebraicClosure F Ω) Ω := .ringHom_of_comp_eq ((algebraMap (MvPolynomial ι L) Ω).codRestrict _ m) (RingHom.id Ω)
    (fun a b e => FaithfulSMul.algebraMap_injective (MvPolynomial ι L) Ω (congrArg Subtype.val e)) Function.surjective_id rfl
  exact .trans F (algebraicClosure F Ω) Ω
variable (ι L) in
theorem trdeg_eq_trdeg_add_card (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω] : Algebra.trdeg k F = Algebra.trdeg k L + Cardinal.mk ι := by
  have a := trdeg_add_eq k F (A := Ω)
  have b := trdeg_add_eq k L (A := Ω)
  have c := trdeg_add_eq L (MvPolynomial ι L) (A := Ω)
  rw [trdeg_eq_zero (A := Ω), add_zero] at a c
  rw [a, ← b, ← c, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
end
section
variable {p : ℕ} [Fact p.Prime] {Y : SenTheoryCharts.ClosedCurveField p} {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra Y.Ω Ω] [IsScalarTower ℚ_[p] Y.Ω Ω] {R : Subalgebra ℚ_[p] Ω} {t : Y.Ω}
theorem constant_mem_integral (t : Y.Ω) (a : Qb p) : Y.c a ∈ CoordinateIntegralClosure (Qb p) ![t] := Subalgebra.algebraMap_mem _ a
theorem generator_mem_integral (t : Y.Ω) : t ∈ CoordinateIntegralClosure (Qb p) ![t] := (tA (Qb p) ![t] 0).2
theorem algebraMap_mem_integralClosure_of_coordinate (h : algebraMap Y.Ω Ω t ∈ R) {z : Y.Ω} (m : z ∈ CoordinateIntegralClosure (Qb p) ![t]) : algebraMap Y.Ω Ω z ∈ integralClosure R Ω := by
  have a : ∀ y ∈ Algebra.adjoin (Qb p) (Set.range ![t]), algebraMap Y.Ω Ω y ∈ integralClosure R Ω := fun y m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      obtain ⟨j, rfl⟩ := m
      rw [Subsingleton.elim j 0]
      exact (integralClosure R Ω).algebraMap_mem ⟨_, h⟩
    | algebraMap c => exact ((isAlgebraic_padic_iff_mem_Cs.2 ⟨c, rfl⟩).isIntegral.algebraMap (B := Ω)).tower_top
    | add x y _ _ u v => rw [map_add]; exact add_mem u v
    | mul x y _ _ u v => rw [map_mul]; exact mul_mem u v
  have := IsIntegral.map_of_comp_eq (T := integralClosure R Ω) (((algebraMap Y.Ω Ω).comp (algebraMap (Algebra.adjoin (Qb p) (Set.range ![t])) Y.Ω)).codRestrict _ fun x => a x x.2)
    (algebraMap Y.Ω Ω) rfl m
  exact isIntegral_trans _ this
variable (t) in
def liesOverPlace (m : Ideal (integralClosure R Ω)) (V : Y.ValuationRings) : Prop :=
  V ∈ Y.PP t Set.univ ∧ ∀ z ∈ CoordinateIntegralClosure (Qb p) ![t], ∀ y : integralClosure R Ω, y.1 = algebraMap Y.Ω Ω z → (y ∈ m ↔ Y.ev V z = 0)
theorem exists_liesOverPlace_of_isMaximal (cl : ∀ x : RationalPoints₂ (Qb p) ![t], ∃ V ∈ Y.PP t Set.univ, ∀ a, x a = Y.ev V a) (no : BaseNormalisation) (A : Finset Ω) [Algebra.IsAlgebraic (IntermediateField.adjoin ℚ_[p] (A : Set Ω)) Ω]
    (h : algebraMap Y.Ω Ω t ∈ Algebra.adjoin ℚ_[p] (A : Set Ω)) (m : Ideal (integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω)) Ω)) (hm : m.IsMaximal) : ∃ V, liesOverPlace t m V := by
  let _ : Algebra (Qb p) Ω := ((algebraMap Y.Ω Ω).comp Y.c).toAlgebra
  have : IsScalarTower (Qb p) Y.Ω Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨d, u, -, -, a, b⟩ := no ℚ_[p] ℚ_[p] (Qb p) Ω A fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) Y.Ω Ω, ← IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Y.Ω, ← IsScalarTower.algebraMap_apply ℚ_[p] Y.Ω Ω]; rfl
  obtain ⟨x, e⟩ := (b m).1 hm
  let φ : CoordinateIntegralClosure (Qb p) ![t] →ₐ[Qb p] CoordinateIntegralClosure (Qb p) u := ((IsScalarTower.toAlgHom (Qb p) Y.Ω Ω).comp (CoordinateIntegralClosure (Qb p) ![t]).val).codRestrict _ fun z => (a _).2 (algebraMap_mem_integralClosure_of_coordinate h z.2)
  obtain ⟨V, v, w⟩ := cl (x.comp φ)
  exact ⟨V, v, fun z n y f => by rw [e y (φ ⟨z, n⟩) f, ← w ⟨z, n⟩]; rfl⟩
theorem smul_mem_pp_univ_of_fixes {V : Y.ValuationRings} (v : V ∈ Y.PP t Set.univ) {s : Y.Au} (e : s t = t) : s • V ∈ Y.PP t Set.univ := ⟨Pl_smul_valuationSubring v.1 s, e ▸ apply_mem_smul_valuationSubring_iff.2 v.2.1, trivial⟩
theorem liesOverPlace_smul (cl : ∀ z, z ∈ CoordinateIntegralClosure (Qb p) ![t] ↔ ∀ V ∈ Y.PP t Set.univ, z ∈ V) (h : algebraMap Y.Ω Ω t ∈ R) {m : Ideal (integralClosure R Ω)} {V : Y.ValuationRings} (v : liesOverPlace t m V)
    {r : Y.Au} (e : r t = t) {s : Ω → Ω} (f : ∀ z, algebraMap Y.Ω Ω (r z) = s (algebraMap Y.Ω Ω z)) (q : StabilisesPoint m s) : liesOverPlace t m (r • V) := by
  refine ⟨smul_mem_pp_univ_of_fixes v.1 e, fun z n y g => ?_⟩
  obtain ⟨z, rfl⟩ := r.surjective z
  have n' := (cl z).2 fun W w => apply_mem_smul_valuationSubring_iff.1 ((cl _).1 n _ (smul_mem_pp_univ_of_fixes w e))
  rw [ev_smul_apply_eq_res_ev v.1.1 r ((cl z).1 n' V v.1), map_eq_zero, ← v.2 z n' ⟨_, algebraMap_mem_integralClosure_of_coordinate h n'⟩ rfl]
  exact q _ _ (g.trans (f z))
theorem mem_fixing_constants_of_sub_mem_ideal (h : algebraMap Y.Ω Ω t ∈ R) {m : Ideal (integralClosure R Ω)} {V : Y.ValuationRings} (v : liesOverPlace t m V)
    {r : Y.Au} {s : Ω → Ω} (f : ∀ z, algebraMap Y.Ω Ω (r z) = s (algebraMap Y.Ω Ω z)) (q : ∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) : r ∈ Y.PointwiseFixingSubgroup Y.ConstantField₃ := by
  refine mem_Fx_iff_forall_apply_eq.2 ?_
  rintro _ ⟨a, rfl⟩
  have := (v.2 _ (constant_mem_integral t (Y.res r a - a)) _ (by rw [map_sub, map_sub]; rfl)).1
    (q ⟨_, algebraMap_mem_integralClosure_of_coordinate h (constant_mem_integral t a)⟩ ⟨_, algebraMap_mem_integralClosure_of_coordinate h (constant_mem_integral t (Y.res r a))⟩ (by rw [← f, ← c_res_eq_apply_c]))
  rw [placeValue_const v.1.1, sub_eq_zero] at this
  rw [← c_res_eq_apply_c, this]
omit [IsScalarTower ℚ_[p] Y.Ω Ω] in
theorem notMem_ideal_of_inv_mem_integralClosure {m : Ideal (integralClosure R Ω)} (hm : m ≠ ⊤) {z : Y.Ω} (n : z ≠ 0) {y : integralClosure R Ω} (e : y.1 = algebraMap Y.Ω Ω z)
    (a : algebraMap Y.Ω Ω z⁻¹ ∈ integralClosure R Ω) : y ∉ m := fun b =>
  hm (m.eq_top_of_isUnit_mem b (.of_mul_eq_one ⟨_, a⟩ (Subtype.ext (by change y.1 * _ = 1; rw [e, ← map_mul, mul_inv_cancel₀ n, map_one]))))
theorem eval_ne_of_liesOverPlace_of_inv_mem (ht : Transcendental (Qb p) t) (h : algebraMap Y.Ω Ω t ∈ R) {m : Ideal (integralClosure R Ω)} (hm : m ≠ ⊤) {V : Y.ValuationRings} (v : liesOverPlace t m V)
    {b : Qb p} (a : algebraMap Y.Ω Ω (t - Y.c b)⁻¹ ∈ R) : Y.ev V t ≠ b := fun e => by
  have n := sub_mem (generator_mem_integral t) (constant_mem_integral t b)
  refine notMem_ideal_of_inv_mem_integralClosure hm (fun z => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨b, (sub_eq_zero.1 z).symm⟩)) (y := ⟨_, algebraMap_mem_integralClosure_of_coordinate h n⟩) rfl ((integralClosure R Ω).algebraMap_mem ⟨_, a⟩) ((v.2 _ n _ rfl).2 ?_)
  rw [place_ev_sub v.1.1 v.1.2.1 (c_mem_valuationSubring v.1.1 b), placeValue_const v.1.1, e, sub_self]
theorem exists_isMaximal_liesOverPlace (cl : ∀ z ∈ CoordinateIntegralClosure (Qb p) ![t], ∀ V ∈ Y.PP t Set.univ, z ∈ V) (h : algebraMap Y.Ω Ω t ∈ R) {V : Y.ValuationRings} (v : V ∈ Y.PP t Set.univ) (W : ValuationSubring Ω) (a : ∀ x ∈ R, x ∈ W)
    (b : ∀ z ∈ V.nonunits, algebraMap Y.Ω Ω z ∈ W.nonunits) : ∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ liesOverPlace t m V := by
  let g : integralClosure R Ω →+* W := (integralClosure R Ω).val.toRingHom.codRestrict W fun y => mem_valuationSubring_of_mem_integralClosure W a y.2
  obtain ⟨m, hm, l⟩ := ((IsLocalRing.maximalIdeal W).comap g).exists_le_maximal (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal W).ne_top)
  have c : ∀ z ∈ V, Y.ev V z = 0 → ∀ y : integralClosure R Ω, y.1 = algebraMap Y.Ω Ω z → y ∈ m := fun z n e y f => l (by
    change g y ∈ IsLocalRing.maximalIdeal W
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    change y.1 ∈ W.nonunits
    exact f ▸ b z (V.mem_nonunits_iff.2 ((ev_eq_zero_iff_valuation_lt_one v.1 n).1 e)))
  refine ⟨m, hm, v, fun z n y f => ⟨fun u => by_contra fun o => ?_, fun e => c z (cl z n V v) e y f⟩⟩
  let y' : integralClosure R Ω := ⟨_, algebraMap_mem_integralClosure_of_coordinate h (constant_mem_integral t (Y.ev V z))⟩
  have := c _ (sub_mem (cl z n V v) (c_mem_valuationSubring v.1 (Y.ev V z))) (by rw [place_ev_sub v.1 (cl z n V v) (c_mem_valuationSubring v.1 _), placeValue_const v.1, sub_self]) (y - y') (by rw [map_sub, ← f]; rfl)
  refine notMem_ideal_of_inv_mem_integralClosure hm.ne_top ((map_ne_zero Y.c).2 o) (y := y') rfl (by rw [← map_inv₀]; exact algebraMap_mem_integralClosure_of_coordinate h (constant_mem_integral t _)) ?_
  simpa using sub_mem u this
end
theorem puncturedLineTimesAffine_of_inputs : CurveIntegralElementsPointsPlaces → BaseNormalisation → PuncturedLineTimesAffine := fun cl no p _ Y hp t B d ht hd => by
  classical
  obtain ⟨c1, c2, c3⟩ := cl p Y hp t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨Ω, _, _, _, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : Algebra Y.Ω Ω) (_ : Algebra (MvPolynomial (Fin n) Y.Ω) Ω), IsAlgClosed Ω ∧ IsScalarTower ℚ_[p] Y.Ω Ω ∧
      IsScalarTower Y.Ω (MvPolynomial (Fin n) Y.Ω) Ω ∧ FaithfulSMul (MvPolynomial (Fin n) Y.Ω) Ω ∧ Algebra.IsAlgebraic (MvPolynomial (Fin n) Y.Ω) Ω :=
    ⟨AlgebraicClosure (FractionRing (MvPolynomial (Fin n) Y.Ω)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      .trans _ (FractionRing (MvPolynomial (Fin n) Y.Ω)) _, (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (MvPolynomial (Fin n) Y.Ω))).2 inferInstance⟩
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  obtain ⟨A, hA⟩ : ∃ A : Finset Ω, ∀ x, x ∈ (A : Set Ω) ↔ x = algebraMap Y.Ω Ω t ∨ (∃ b ∈ B, algebraMap Y.Ω Ω (t - Y.c (algebraMap _ _ b))⁻¹ = x) ∨ ∃ j, algebraMap (MvPolynomial (Fin n) Y.Ω) Ω (X j) = x :=
    ⟨insert (algebraMap Y.Ω Ω t) (B.image (fun b => algebraMap Y.Ω Ω (t - Y.c (algebraMap _ _ b))⁻¹) ∪ Finset.univ.image fun j => algebraMap (MvPolynomial (Fin n) Y.Ω) Ω (X j)), fun x => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]⟩
  have tm := (hA _).2 (.inl rfl)
  have tF := IntermediateField.subset_adjoin ℚ_[p] _ tm
  have tR : _ ∈ Algebra.adjoin ℚ_[p] (A : Set Ω) := Algebra.subset_adjoin tm
  have al := isAlgebraic_of_X_mem_intermediateField (ι := Fin n) t _ tF fun j => IntermediateField.subset_adjoin ℚ_[p] _ ((hA _).2 (.inr (.inr ⟨j, rfl⟩)))
  obtain ⟨ρ, e⟩ := exists_restriction_hom_to_function_field t _ tF
  have et : ∀ s, ρ s t = t := fun s => (algebraMap Y.Ω Ω).injective ((e s t).trans (s.commutes ⟨_, tF⟩))
  have cq : ∀ b : ℚ_[p], Y.c (algebraMap _ _ b) = algebraMap _ _ b := fun b => (IsScalarTower.algebraMap_apply _ _ _ b).symm
  have uq : ∀ (m : Ideal (integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω)) Ω)) V W, liesOverPlace t m V → liesOverPlace t m W → V = W := fun m V W v w =>
    c3 V v.1 W w.1 fun z n => (v.2 z n ⟨_, algebraMap_mem_integralClosure_of_coordinate tR n⟩ rfl).symm.trans (w.2 z n _ rfl)
  choose! v hv using exists_liesOverPlace_of_isMaximal c2 no A tR
  refine ⟨Ω, _, _, ‹_›, IsScalarTower.toAlgHom ℚ_[p] Y.Ω Ω, A, _, ρ, rfl, al, ?_, ?_, e, v, ?_, fun m hm s => ⟨fun q => uq m _ _ (liesOverPlace_smul c1 tR (hv m hm) (et s) (e s) q) (hv m hm), mem_fixing_constants_of_sub_mem_ideal tR (hv m hm) (e s)⟩⟩
  · rw [trdeg_eq_trdeg_add_card Y.Ω (Fin n), ← trdeg_add_eq ℚ_[p] (Qb p), Y.dim, trdeg_eq_zero]; simp
  · ext r
    simp only [mem_Fx_iff_forall_apply_eq, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun ⟨s, f⟩ => f ▸ et s, fun f => ?_⟩
    obtain ⟨s, a, b⟩ := exists_ringEquiv_extending_fixing_X (Ω := Ω) (ι := Fin n) r.toRingEquiv
    obtain ⟨s', c⟩ := exists_algEquiv_adjoin_of_fixes₄ (k := ℚ_[p]) (A := A) s (fun c => by rw [IsScalarTower.algebraMap_apply ℚ_[p] Y.Ω Ω, a]; exact congrArg _ (r.commutes c)) fun x m => by
      obtain rfl | ⟨b, -, rfl⟩ | ⟨j, rfl⟩ := (hA x).1 m
      · rw [a]; exact congrArg _ f
      · rw [a]; congr 1; change r _ = _; rw [map_inv₀, map_sub, f, cq, r.commutes]
      · exact b j
    exact ⟨s', AlgEquiv.ext fun z => (algebraMap Y.Ω Ω).injective (by rw [e, c, a]; rfl)⟩
  · ext V
    refine ⟨?_, fun w => ?_⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(hv m hm).1.1, (hv m hm).1.2.1, fun ⟨b, o, f⟩ => ?_⟩
      exact eval_ne_of_liesOverPlace_of_inv_mem ht tR hm.ne_top (hv m hm) (Algebra.subset_adjoin ((hA _).2 (.inr (.inl ⟨b, o, rfl⟩)))) f.symm
    · obtain ⟨W, a, b, c⟩ := exists_valuationSubring_extending_with_X_mem (Ω := Ω) (ι := Fin n) V
      obtain ⟨m, hm, f⟩ := exists_isMaximal_liesOverPlace (fun z => (c1 z).1) tR ⟨w.1, w.2.1, trivial⟩ W (fun x m => by
        induction m using Algebra.adjoin_induction with
        | mem x m =>
          obtain rfl | ⟨u, o, rfl⟩ | ⟨j, rfl⟩ := (hA x).1 m
          · exact b _ w.2.1
          · refine b _ (inv_mem_and_ev_inv w.1 (sub_mem w.2.1 (c_mem_valuationSubring w.1 _)) ?_).1
            rw [place_ev_sub w.1 w.2.1 (c_mem_valuationSubring w.1 _), placeValue_const w.1, sub_ne_zero]
            exact fun f => w.2.2 ⟨u, o, f.symm⟩
          · exact a j
        | algebraMap u => rw [IsScalarTower.algebraMap_apply ℚ_[p] Y.Ω Ω, ← cq]; exact b _ (c_mem_valuationSubring w.1 _)
        | add x y _ _ u v => exact add_mem u v
        | mul x y _ _ u v => exact mul_mem u v) c
      exact ⟨m, hm, uq m _ _ (hv m hm) f⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
