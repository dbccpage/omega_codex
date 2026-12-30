import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem u2_ext {E F : Type} [Field E] [Field F] (i : E →+* F) (V : ValuationSubring E) : ∃ W : ValuationSubring F, ∀ a, i a ∈ W ↔ a ∈ V := by
  let e := V.toSubring.equivMapOfInjective i i.injective
  obtain ⟨W, a, b⟩ := Ideal.image_subset_nonunits_valuationSubring ((IsLocalRing.maximalIdeal V).comap e.symm) (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
  refine ⟨W, fun x => ⟨fun m => by_contra fun n => ?_, fun m => a ⟨x, m, rfl⟩⟩⟩
  have o := (V.mem_or_inv_mem x).resolve_left n
  have := b ⟨e ⟨_, o⟩, by
    rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.symm_apply_apply]; exact ValuationSubring.coe_mem_nonunits_iff.1 (V.inv_mem_nonunits_iff.2 (.inr n)), rfl⟩
  change i x⁻¹ ∈ W.nonunits at this
  rw [map_inv₀, W.inv_mem_nonunits_iff, map_eq_zero] at this
  exact this.elim (fun e => n (e ▸ zero_mem _)) (· m)
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E} {W : ValuationSubring F} {V : Place k E} {a s y : F}
theorem u2_den (h : ∀ W : ValuationSubring F, (∀ c : Qb p, algebraMap _ F c ∈ W) → y ∈ W → a ∈ W) : ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (integralPolynomialRing p y) (c • a) := by
  let _ : Algebra (Qb p)[X] F := (aeval y).toRingHom.toAlgebra
  let _ : Algebra (unitBallValuationSubring₂ p)[X] F := (aeval y).toRingHom.toAlgebra
  let _ := Polynomial.algebra (unitBallValuationSubring₂ p) (Qb p)
  have : IsScalarTower (unitBallValuationSubring₂ p)[X] (Qb p)[X] F := .of_algebraMap_eq fun q => (aeval_map_algebraMap (Qb p) y q).symm
  have := Polynomial.isLocalization (nonZeroDivisors (unitBallValuationSubring₂ p)) (Qb p)
  have i : IsIntegral (Qb p)[X] a := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure (Qb p)[X] F).toSubring F := Subring.isIntegrallyClosedIn_iff.2 fun x i => isIntegral_trans (A := integralClosure (Qb p)[X] F) x i
    obtain ⟨W, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure (Qb p)[X] F).toSubring) (x := a) n
    exact m (h W (fun c => aeval_C y c ▸ l (isIntegral_algebraMap (x := C c))) (aeval_X (R := Qb p) y ▸ l (isIntegral_algebraMap (x := X))))
  obtain ⟨⟨_, c, m, rfl⟩, j⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors (unitBallValuationSubring₂ p)).map C)
  refine ⟨c, by simpa using nonZeroDivisors.ne_zero m, ?_⟩
  have := j.map_of_comp_eq ((algebraMap _ F).codRestrict (integralPolynomialRing p y) fun q => mem_integralPolynomialRing_iff.2 ⟨q, rfl⟩) (RingHom.id F) (RingHom.ext fun _ => rfl)
  rwa [show c.1 • a = aeval y (C c) * a by rw [aeval_C, Algebra.smul_def]; rfl]
variable (hv : IsNonarchimedean v)
include hv
theorem isIntegral_integralPolynomialRing_of_abs_conj_le_one [IsGalois L F] (yL : y ∈ L) (g : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) (h : ∀ W : ValuationSubring F, (∀ c : Qb p, algebraMap _ F c ∈ W) → y ∈ W → a ∈ W)
    (b : ∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) : IsIntegral (integralPolynomialRing p y) a := by
  have i := Algebra.IsIntegral.isIntegral (R := L) a
  have mo := (minpoly.monic i).map (algebraMap L F)
  have k : ∀ W : ValuationSubring F, (∀ σ : F ≃ₐ[L] F, σ a ∈ W) → ∀ j, ((minpoly L a).coeff j).1 ∈ W := fun W w j => by
    obtain ⟨z, e⟩ := (lifts_iff_coeff_lifts _).1 ((Normal.splits inferInstance a).mem_lift_of_roots_mem_range mo W.subtype fun z m => by
      obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (mem_aroots.1 m).2
      exact ⟨⟨_, w σ⟩, rfl⟩) j
    rw [coeff_map] at e
    exact (show z.1 = ((minpoly L a).coeff j).1 from e) ▸ z.2
  obtain ⟨q, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure (integralPolynomialRing p y) F) F) ((lifts_iff_coeff_lifts _).2 fun j => by
    obtain ⟨c, c0, u⟩ := u2_den (p := p) (y := y) fun W w m => k W (fun σ => h (W.comap (σ : F →+* F)) (fun c => show σ _ ∈ W from (σ.commutes (algebraMap _ L c)).symm ▸ w c) (show σ y ∈ W from (σ.commutes ⟨y, yL⟩).symm ▸ m)) j
    have := g _ ⟨L.smul_mem (Subtype.prop _), u⟩ c⁻¹
    rw [inv_smul_smul₀ c0] at this
    exact ⟨⟨_, (this (k (abvValuationSubring v hv) b j)).2⟩, by rw [coeff_map]; rfl⟩) mo
  exact isIntegral_trans (A := integralClosure (integralPolynomialRing p y) F) a ⟨q, m, by rw [← eval_map, e, eval_map_algebraMap, minpoly.aeval]⟩
variable (h : IsResidueFieldOf v D L ρ d r)
include h
def integerInfResidueHom : ↥(L.toSubring ⊓ (abvValuationSubring v hv).toSubring) →+* E where
  toFun a := r a
  map_one' := by
    have := h.1 1 (one_mem _) 1 (one_mem _) (by simp) (by simp)
    exact mul_left_cancel₀ (by simpa using this.2.2.1.not) (by simpa using this.2.1.symm)
  map_zero' := (h.1 0 (zero_mem _) 0 (zero_mem _) (by simp) (by simp)).2.2.1.2 (by simp)
  map_mul' a b := (h.1 a a.2.1 b b.2.1 a.2.2 b.2.2).2.1
  map_add' a b := (h.1 a a.2.1 b b.2.1 a.2.2 b.2.2).1
theorem u2_lift {κ : Type} [Field κ] (φ : ↥(L.toSubring ⊓ (abvValuationSubring v hv).toSubring) →+* κ) (z : ∀ a, v a.1 < 1 → φ a = 0) : ∃ i : E →+* κ, ∀ a, i (r a.1) = φ a :=
  have s : Function.Surjective (integerInfResidueHom hv h) := fun x => let ⟨a, m, l, e⟩ := h.2.2 x; ⟨⟨a, m, l⟩, e⟩
  ⟨(integerInfResidueHom hv h).liftOfSurjective s ⟨φ, fun a m => z a ((h.1 a a.2.1 a a.2.1 a.2.2 a.2.2).2.2.1.1 m)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
omit hv in
theorem u2_z (m : a ∈ L) (l : v a ≤ 1) : r a = 0 ↔ v a < 1 := (h.1 a m a m l l).2.2.1
theorem u2_sub (m : a ∈ L) (l : v a ≤ 1) (n : s ∈ L) (o : v s ≤ 1) : r a = r s ↔ v (a - s) < 1 := by
  rw [← u2_z h (sub_mem m n) (sub_mem (H := abvValuationSubring v hv) l o), ← sub_eq_zero]
  exact (map_sub (integerInfResidueHom hv h) ⟨a, m, l⟩ ⟨s, n, o⟩).symm.congr_left
omit hv in
theorem u2_div (m : a ∈ L) (l : v a ≤ 1) (n : s ∈ L) (o : v s = 1) : r s ≠ 0 ∧ r (a / s) = r a / r s := by
  have : r s ≠ 0 := (u2_z h n o.le).not.2 o.not_lt
  rw [eq_div_iff this, ← (h.1 _ (div_mem m n) s n (by simpa [o]) o.le).2.1, div_mul_cancel₀ _ (by rintro rfl; simp at o)]
  exact ⟨this, rfl⟩
theorem u2_inv (n : s ∈ L) (o : v s = 1) : r s⁻¹ = (r s)⁻¹ := by
  simpa [show r 1 = 1 from map_one (integerInfResidueHom hv h)] using (u2_div h (one_mem _) (by simp) n o).2
theorem u2_up (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (V : Place k E) : ∃ W, ValuationLiesOverPlace v L r W V := by
  let q := IsLocalRing.residue (abvValuationSubring v hv)
  have q0 : ∀ a : abvValuationSubring v hv, v a < 1 → q a = 0 := fun a l => (IsLocalRing.residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff _ _).2 ((abvValuationSubring_valuation_lt_one_iff hv _).2 l))
  obtain ⟨i, e⟩ := u2_lift hv h (q.comp (Subring.inclusion inf_le_right)) fun a => q0 ⟨a, a.2.2⟩
  obtain ⟨U, u⟩ := u2_ext i V.1
  have k : ∀ a (l : v a ≤ 1), a ∈ (U.toSubring.comap q).map (abvValuationSubring v hv).subtype ↔ q ⟨a, l⟩ ∈ U := fun a l => ⟨by rintro ⟨b, m, rfl⟩; exact m, fun m => ⟨_, m, rfl⟩⟩
  have k0 : ∀ a, v a < 1 → a ∈ (U.toSubring.comap q).map (abvValuationSubring v hv).subtype := fun a l => (k a l.le).2 (q0 ⟨a, l.le⟩ l ▸ zero_mem _)
  have k1 : ∀ a ∈ L, v a ≤ 1 → (a ∈ (U.toSubring.comap q).map (abvValuationSubring v hv).subtype ↔ r a ∈ V.1) := fun a m l => by rw [k a l, ← u, e ⟨a, m, l⟩]; rfl
  refine ⟨⟨_, fun a => ?_⟩, ⟨by rintro _ ⟨b, -, rfl⟩; exact b.2, k0, fun c l => (k1 _ (L.algebraMap_mem c) (vc c ▸ l)).2 (h.2.1 c l ▸ V.2.1 _), ?_⟩, k1⟩
  · rcases lt_trichotomy (v a) 1 with l | l | l
    · exact .inl (k0 a l)
    · have l' : v a⁻¹ ≤ 1 := by simp [l]
      refine (U.mem_or_inv_mem (q ⟨a, l.le⟩)).imp (k a l.le).2 fun o => (k _ l').2 ?_
      rwa [eq_inv_of_mul_eq_one_left (show q ⟨_, l'⟩ * q ⟨a, l.le⟩ = 1 by rw [← map_mul, ← q.map_one]; exact congrArg q (Subtype.ext (inv_mul_cancel₀ (by rintro rfl; simp at l))))]
    · exact .inr (k0 _ (by simpa using inv_lt_one_of_one_lt₀ l))
  · by_contra! o
    exact V.2.2 (top_unique fun z _ => let ⟨a, m, l, e⟩ := h.2.2 z; e ▸ (k1 a m l).1 (o a l))
theorem u2_dn [Algebra.IsAlgebraic L F] (rc : IsConstantResidueMap ρ) (P : IsSpecialFibrePoint₂ p v W) : ∃ V : Place k E, ValuationLiesOverPlace v L r W V := by
  have k1 : ∀ a ∈ L, v a ≤ 1 → (a ∈ W ↔ r a ∈ (W.toSubring.comap (Subring.subtype _)).map (integerInfResidueHom hv h)) := fun a m l => ⟨fun o => ⟨⟨a, m, l⟩, o, rfl⟩, fun ⟨b, o, e⟩ => by
    simpa using add_mem (P.2.1 _ ((u2_sub hv h m l b.2.1 b.2.2).1 e.symm)) o⟩
  refine ⟨⟨⟨_, fun z => ?_⟩, fun z => ?_, fun o => ?_⟩, P, k1⟩
  · obtain ⟨a, m, l, rfl⟩ := h.2.2 z
    rcases l.eq_or_lt with e | e
    · exact (W.mem_or_inv_mem a).imp (k1 a m l).1 fun o => u2_inv hv h m e ▸ (k1 _ (inv_mem m) (P.1 _ o)).1 o
    · exact .inl ((k1 a m l).1 (P.2.1 a e))
  · obtain ⟨c, l, rfl⟩ := rc.2 z
    exact h.2.1 c l ▸ (k1 _ (L.algebraMap_mem c) (P.1 _ (P.2.2.1 c l))).1 (P.2.2.1 c l)
  · obtain ⟨a, l, n⟩ := P.2.2.2
    exact n (valuationSubring_le_of_le_of_isAlgebraic (K := L) (U' := abvValuationSubring v hv) P.1 (fun b l => (k1 b b.2 l).2 (o.ge trivial)) l)
variable (O : ValuationLiesOverPlace v L r W V)
include O
omit hv in
theorem u2_le (m : a ∈ L) (l : v a ≤ 1) (n : s ∈ L) (o : v s = 1) : W.valuation a ≤ W.valuation s ↔ V.1.valuation (r a) ≤ V.1.valuation (r s) := by
  obtain ⟨z, e⟩ := u2_div h m l n o
  rw [← div_le_one₀ (zero_lt_iff.2 (V.1.valuation.ne_zero_iff.2 z)), ← div_le_one₀ (zero_lt_iff.2 (W.valuation.ne_zero_iff.2 (show s ≠ 0 by rintro rfl; simp at o))), ← map_div₀, ← map_div₀, ← e,
    W.valuation_le_one_iff, V.1.valuation_le_one_iff, O.2 _ (div_mem m n) (by simpa [o])]
theorem u2_lt (m : a ∈ L) (l : v a ≤ 1) : W.valuation a < 1 ↔ V.1.valuation (r a) < 1 := by
  rcases l.eq_or_lt with e | e
  · simpa [show r 1 = 1 from map_one (integerInfResidueHom hv h)] using (u2_le h O (one_mem _) (by simp) m e).not
  · rw [(u2_z h m l).2 e, map_zero, iff_true_intro zero_lt_one, iff_true, valuation_lt_one_iff_eq_zero_or_inv_notMem, or_iff_not_imp_left]
    exact fun o n => (O.1.1 _ n).not_gt (by simpa using (one_lt_inv₀ (v.pos o)).2 e)
theorem uniformizer_iff_isUnif_residue (x : ∃ u, IsUnif V u) : IsParameterAt L W s ↔ s ∈ L ∧ v s = 1 ∧ IsUnif V (r s) := by
  have lf : ∀ {a}, W.valuation a < 1 → v a ≤ 1 := fun l => O.1.1 _ ((W.valuation_le_one_iff _).1 l.le)
  refine ⟨fun ⟨n, l, u⟩ => ?_, fun ⟨n, o, u⟩ => ⟨n, (u2_lt hv h O n o.le).2 u.2.1, fun a m l => (u2_le h O m (lf l) n o).2 (u.2.2 _ ((u2_lt hv h O m (lf l)).1 l))⟩⟩
  obtain ⟨t, x⟩ := x
  obtain ⟨b, m, j, rfl⟩ := h.2.2 t
  obtain ⟨c, e⟩ := (W.valuation_le_iff _ _).1 (u b m ((u2_lt hv h O m j).2 x.2.1))
  have o : v s = 1 := (lf l).eq_of_not_lt fun o => x.1 ((u2_z h m j).2 (by rw [← e, map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (O.1.1 _ c.2) (v.nonneg _) o))
  refine ⟨n, o, (u2_div h n o.le n o).1, (u2_lt hv h O n o.le).1 l, fun z i => ?_⟩
  obtain ⟨a, m, j, rfl⟩ := h.2.2 z
  exact (u2_le h O m j n o).1 (u a m ((u2_lt hv h O m j).2 i))
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
