import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LiftOfSeedRepresentation

section rings
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem jac_loc {R : Type} [CommRing R] [IsLocalRing R] : Ring.jacobson R = maximalIdeal R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_antisymm (sInf_le (maximalIdeal.isMaximal R)) (le_sInf fun I hI => ?_)
  exact (IsLocalRing.eq_maximalIdeal hI).ge

theorem rs0 (o : OE E) [IsLocalRing (OE E)] : rs E o = 0 ↔ o ∈ maximalIdeal (OE E) := by
  rw [residue_eq_zero_iff_norm_lt_one₃, mem_lam]

theorem p_mem [IsLocalRing (OE E)] : (p : OE E) ∈ maximalIdeal (OE E) := by
  rw [mem_lam]
  exact_mod_cast norm_natCast_coefficientRing_lt_one (l := p) (E := E)

theorem isComplete_integers_of_finiteDimensional (fd : FiniteDimensional ℚ_[p] E) : IsCompleteNoetherianLocal₅ p (OE E) := by
  refine ⟨noethO fd, inferInstance, ?_, ?_, ?_⟩
  · rw [jac_loc]; exact complO' fd
  · rw [jac_loc]
    have hfin := (oEx (l := p) E fd).1
    have := hfin
    refine Finite.of_injective (Ideal.Quotient.lift _ (rs E).rangeRestrict (fun a ha => Subtype.ext ((rs0 a).2 ha))) ?_
    apply RingHom.lift_injective_of_ker_le_ideal
    intro a ha
    exact (rs0 a).1 (congrArg Subtype.val ha)
  · rw [jac_loc]; exact p_mem

theorem modEq_iff {R : Type} [CommRing R] (I : Ideal R) (x y : R) :
    x ≡ y [SMOD (I • ⊤ : Submodule R R)] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem mem_fiberProduct_iff_residue_eq {x : OE E × OE E} : x ∈ OO E ↔ rs E x.1 = rs E x.2 := Iff.rfl

def pr (a b : maximalIdeal (OE E)) : OO E := ⟨(a, b), by rw [mem_fiberProduct_iff_residue_eq, (rs0 _).2 a.2, (rs0 _).2 b.2]⟩

theorem fiberProduct_ext {x y : OO E} (h0 : p0 E x = p0 E y) (h1 : p1 E x = p1 E y) : x = y := Subtype.ext (Prod.ext h0 h1)

theorem fiberProduct_isUnit_of_residue_ne_zero {x : OO E} (h : rs E (p0 E x) ≠ 0) : IsUnit x := by
  obtain ⟨⟨a, b⟩, hx⟩ := x
  have h' : rs E b ≠ 0 := fun e => h ((mem_fiberProduct_iff_residue_eq.1 hx).trans e)
  have ua : IsUnit a := by_contra fun e => h ((rs0 a).2 e)
  have ub : IsUnit b := by_contra fun e => h' ((rs0 b).2 e)
  obtain ⟨u, rfl⟩ := ua
  obtain ⟨v, rfl⟩ := ub
  refine IsUnit.of_mul_eq_one (⟨((↑u⁻¹ : OE E), (↑v⁻¹ : OE E)), ?_⟩ : OO E) ?_
  · rw [mem_fiberProduct_iff_residue_eq]
    have hx' : rs E u = rs E v := hx
    have h1 : rs E (↑u⁻¹ : OE E) * rs E u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : rs E (↑v⁻¹ : OE E) * rs E v = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rw [← hx'] at h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  · exact Subtype.ext (Prod.ext (by simp) (by simp))

theorem fiberProduct_mem_nonunits_iff {x : OO E} : x ∈ nonunits (OO E) ↔ rs E (p0 E x) = 0 := by
  refine ⟨fun h => by_contra fun e => h (fiberProduct_isUnit_of_residue_ne_zero e), fun h hu => ?_⟩
  exact (hu.map ((rs E).comp (p0 E))).ne_zero h

instance isLocalRing_integerModel : IsLocalRing (OO E) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  rw [fiberProduct_mem_nonunits_iff] at *
  simp [ha, hb]

theorem fiberProduct_mem_maximalIdeal_iff {x : OO E} : x ∈ maximalIdeal (OO E) ↔ p0 E x ∈ maximalIdeal (OE E) ∧ p1 E x ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, fiberProduct_mem_nonunits_iff, ← rs0, ← rs0]
  exact ⟨fun h => ⟨h, (mem_fiberProduct_iff_residue_eq.1 x.2).symm.trans h⟩, And.left⟩

theorem map_max (π : OO E →+* OE E) (h : ∀ x ∈ maximalIdeal (OO E), π x ∈ maximalIdeal (OE E)) {k : ℕ} {x : OO E}
    (hx : x ∈ maximalIdeal (OO E) ^ k) : π x ∈ maximalIdeal (OE E) ^ k := by
  have := Ideal.mem_map_of_mem π hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 h) k this

theorem inl_pow : ∀ (k : ℕ) (a : OE E), a ∈ maximalIdeal (OE E) ^ (k + 1) →
    ∃ x ∈ maximalIdeal (OO E) ^ (k + 1), p0 E x = a ∧ p1 E x = 0 := by
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [zero_add, pow_one] at ha
    refine ⟨pr ⟨a, ha⟩ 0, ?_, rfl, rfl⟩
    rw [zero_add, pow_one, fiberProduct_mem_maximalIdeal_iff]
    exact ⟨ha, zero_mem _⟩
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨w, hw, e0, e1⟩ := ih y hy
      refine ⟨w * pr ⟨z, hz⟩ 0, ?_, ?_, ?_⟩
      · rw [pow_succ _ (k + 1)]
        exact Ideal.mul_mem_mul hw (fiberProduct_mem_maximalIdeal_iff.2 ⟨hz, zero_mem _⟩)
      · rw [map_mul, e0]; rfl
      · rw [map_mul, e1, zero_mul]
    · obtain ⟨v, hv, a0, a1⟩ := hy
      obtain ⟨w, hw, b0, b1⟩ := hz
      exact ⟨v + w, add_mem hv hw, by rw [map_add, a0, b0], by rw [map_add, a1, b1, add_zero]⟩

theorem inr_pow : ∀ (k : ℕ) (a : OE E), a ∈ maximalIdeal (OE E) ^ (k + 1) →
    ∃ x ∈ maximalIdeal (OO E) ^ (k + 1), p0 E x = 0 ∧ p1 E x = a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [zero_add, pow_one] at ha
    refine ⟨pr 0 ⟨a, ha⟩, ?_, rfl, rfl⟩
    rw [zero_add, pow_one, fiberProduct_mem_maximalIdeal_iff]
    exact ⟨zero_mem _, ha⟩
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨w, hw, e0, e1⟩ := ih y hy
      refine ⟨w * pr 0 ⟨z, hz⟩, ?_, ?_, ?_⟩
      · rw [pow_succ _ (k + 1)]
        exact Ideal.mul_mem_mul hw (fiberProduct_mem_maximalIdeal_iff.2 ⟨zero_mem _, hz⟩)
      · rw [map_mul, e0, zero_mul]
      · rw [map_mul, e1]; rfl
    · obtain ⟨v, hv, a0, a1⟩ := hy
      obtain ⟨w, hw, b0, b1⟩ := hz
      exact ⟨v + w, add_mem hv hw, by rw [map_add, a0, b0, add_zero], by rw [map_add, a1, b1]⟩

theorem fiberProduct_mem_maximalIdeal_pow {k : ℕ} {x : OO E} (h0 : p0 E x ∈ maximalIdeal (OE E) ^ k)
    (h1 : p1 E x ∈ maximalIdeal (OE E) ^ k) : x ∈ maximalIdeal (OO E) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨v, hv, a0, a1⟩ := inl_pow k _ h0
    obtain ⟨w, hw, b0, b1⟩ := inr_pow k _ h1
    rw [fiberProduct_ext (x := x) (y := v + w) (by rw [map_add, a0, b0, add_zero]) (by rw [map_add, a1, b1, zero_add])]
    exact add_mem hv hw

theorem isAdicComplete_integerModel (fd : FiniteDimensional ℚ_[p] E) : IsAdicComplete (maximalIdeal (OO E)) (OO E) := by
  have hc := complO' fd
  have g0 : ∀ x ∈ maximalIdeal (OO E), p0 E x ∈ maximalIdeal (OE E) := fun x hx => (fiberProduct_mem_maximalIdeal_iff.1 hx).1
  have g1 : ∀ x ∈ maximalIdeal (OO E), p1 E x ∈ maximalIdeal (OE E) := fun x hx => (fiberProduct_mem_maximalIdeal_iff.1 hx).2
  have hh : IsHausdorff (maximalIdeal (OO E)) (OO E) := ⟨fun x hx => by
    have h : ∀ n, x ∈ maximalIdeal (OO E) ^ n := fun n => by
      have := hx n
      rwa [modEq_iff, sub_zero] at this
    apply fiberProduct_ext <;> rw [map_zero] <;> refine IsHausdorff.haus hc.toIsHausdorff _ fun n => ?_
    · simpa [SModEq.zero] using map_max _ g0 (h n)
    · simpa [SModEq.zero] using map_max _ g1 (h n)⟩
  have hp : IsPrecomplete (maximalIdeal (OO E)) (OO E) := ⟨fun f hf => by
    have hf' : ∀ {m n}, m ≤ n → f m - f n ∈ maximalIdeal (OO E) ^ m := fun h => by
      have := hf h
      rwa [modEq_iff] at this
    obtain ⟨L0, hL0⟩ := hc.toIsPrecomplete.prec (f := fun n => p0 E (f n)) (fun {m n} h => by
      simpa [SModEq.sub_mem] using map_max _ g0 (hf' h))
    obtain ⟨L1, hL1⟩ := hc.toIsPrecomplete.prec (f := fun n => p1 E (f n)) (fun {m n} h => by
      simpa [SModEq.sub_mem] using map_max _ g1 (hf' h))
    have k0 : ∀ n, p0 E (f n) - L0 ∈ maximalIdeal (OE E) ^ n := fun n => by simpa [SModEq.sub_mem] using hL0 n
    have k1 : ∀ n, p1 E (f n) - L1 ∈ maximalIdeal (OE E) ^ n := fun n => by simpa [SModEq.sub_mem] using hL1 n
    have hL : (L0, L1) ∈ OO E := by
      have a := (rs0 _).2 (pow_one (maximalIdeal (OE E)) ▸ k0 1)
      have b := (rs0 _).2 (pow_one (maximalIdeal (OE E)) ▸ k1 1)
      rw [map_sub, sub_eq_zero] at a b
      rw [mem_fiberProduct_iff_residue_eq, ← a, ← b]
      exact mem_fiberProduct_iff_residue_eq.1 (f 1).2
    refine ⟨⟨(L0, L1), hL⟩, fun n => ?_⟩
    rw [modEq_iff]
    exact fiberProduct_mem_maximalIdeal_pow (by rw [map_sub]; exact k0 n) (by rw [map_sub]; exact k1 n)⟩
  exact { }

theorem isNoetherianRing_integerModel (fd : FiniteDimensional ℚ_[p] E) : IsNoetherianRing (OO E) := by
  have := noethO fd
  let i : OE E →+* OO E := ((RingHom.id (OE E)).prod (RingHom.id (OE E))).codRestrict _ fun o => mem_fiberProduct_iff_residue_eq.2 rfl
  let _ : Algebra (OE E) (OO E) := i.toAlgebra
  let f : OO E →ₗ[OE E] OE E × OE E :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun o x => rfl }
  have : IsNoetherian (OE E) (OO E) := isNoetherian_of_injective f Subtype.val_injective
  exact isNoetherian_of_tower (OE E) this

theorem isComplete_integerModel (fd : FiniteDimensional ℚ_[p] E) : IsCompleteNoetherianLocal₅ p (OO E) := by
  refine ⟨isNoetherianRing_integerModel fd, inferInstance, ?_, ?_, ?_⟩
  · rw [jac_loc]; exact isAdicComplete_integerModel fd
  · rw [jac_loc]
    have hfin := (oEx (l := p) E fd).1
    have : Finite ((rs E).comp (p0 E)).range := Finite.of_injective
      (fun x : ((rs E).comp (p0 E)).range => (⟨x.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨p0 E y, hy⟩⟩ : (rs E).range))
      fun x y h => Subtype.ext (by simpa using h)
    refine Finite.of_injective (Ideal.Quotient.lift _ ((rs E).comp (p0 E)).rangeRestrict
      (fun a ha => Subtype.ext ((rs0 _).2 (fiberProduct_mem_maximalIdeal_iff.1 ha).1))) ?_
    apply RingHom.lift_injective_of_ker_le_ideal
    intro a ha
    rw [mem_maximalIdeal, fiberProduct_mem_nonunits_iff]
    exact congrArg Subtype.val ha
  · rw [jac_loc, fiberProduct_mem_maximalIdeal_iff, map_natCast, map_natCast]
    exact ⟨p_mem, p_mem⟩

end rings

section push
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem push_val (ρ : Rep n A) (g : G) : (push f ρ g).val = (ρ g).val.map f := rfl

theorem map_th (u : ℤˣ) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th
  split
  · rfl
  · apply Units.ext
    show (X⁻¹).valᵀ.map f = ((Matrix.GeneralLinearGroup.map f X)⁻¹).valᵀ
    rw [← map_inv]
    rfl

theorem isLift_push {δ s : Qb} {F : Fld} {ρ : Rep n A} (hf : ∀ a ∈ Ring.jacobson A, f a ∈ Ring.jacobson B)
    (h : IsLift δ s F ρ) : IsLift δ s F (push f ρ) := by
  refine ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩
  · show Matrix.GeneralLinearGroup.map f (ρ (a * b)) = _
    rw [h.hom a ha b hb, map_mul, map_th]
    rfl
  · obtain ⟨U, hU, hUc⟩ := h.cont N
    refine ⟨U, hU, fun g hg hgH i j => ?_⟩
    have h1 := Ideal.mem_map_of_mem f (hUc g hg hgH i j)
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono ((Ideal.map_le_iff_le_comap (f := f) (K := Ring.jacobson B)).2 fun a ha => hf a ha) N h1
    rw [push_val]
    simpa [Matrix.sub_apply, Matrix.one_apply, apply_ite f] using h2
  · have h1 := hf _ (h.red g hg i j)
    rw [push_val]
    simp only [map_sub, sg, Matrix.map_apply, Matrix.diagonal_apply] at h1 ⊢
    split_ifs at h1 ⊢ <;> simpa using h1

end push

section res
variable {n : ℕ} {A : Type} [CommRing A] {δ s : Qb} {F : Fld} {r : Rep n A}

theorem mem_gal_adjoin_iff_fixes {g : G} : g ∈ Gal (kF δ F) ↔ g ∈ Gal F ∧ g δ = δ := by
  constructor
  · intro h
    refine ⟨IntermediateField.fixingSubgroup_antitone le_sup_left h, ?_⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h δ
      ((le_sup_right : _ ≤ kF δ F) (IntermediateField.mem_adjoin_simple_self ℚ δ))
  · rintro ⟨hF, hd⟩
    show g ∈ (F ⊔ IntermediateField.adjoin ℚ {δ}).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨hF, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hd
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem r_mul (h : IsLift δ s F r) {a b : G} (ha : a ∈ Gal (kF δ F)) (hb : b ∈ Gal (kF δ F)) :
    r (a * b) = r a * r b := by
  rw [h.hom a (mem_gal_adjoin_iff_fixes.1 ha).1 b (mem_gal_adjoin_iff_fixes.1 hb).1]
  simp [th, chi, (mem_gal_adjoin_iff_fixes.1 ha).2]

theorem r_inv (h : IsLift δ s F r) {a : G} (ha : a ∈ Gal (kF δ F)) : r a⁻¹ = (r a)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := r_mul h (one_mem (Gal (kF δ F))) (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← r_mul h ha (inv_mem ha), mul_inv_cancel, h1]

theorem projs_conj (h : IsLift δ s F r) {g : G} (hg : g ∈ Gal (kF δ F)) {e : Matrix (Fin n) (Fin n) A}
    (he : e ∈ InvolutionProjectors (Gal (kF δ F)) r) : (r g).val * e * (r g)⁻¹.val ∈ InvolutionProjectors (Gal (kF δ F)) r := by
  obtain ⟨x, hx, h1, h2, h3⟩ := he
  have hr : r (g * x * g⁻¹) = r g * r x * (r g)⁻¹ := by
    rw [r_mul h (mul_mem hg hx) (inv_mem hg), r_mul h hg hx, r_inv h hg]
  refine ⟨g * x * g⁻¹, mul_mem (mul_mem hg hx) (inv_mem hg), ?_, ?_, ?_⟩
  · rw [hr, show r g * r x * (r g)⁻¹ * (r g * r x * (r g)⁻¹) = r g * (r x * r x) * (r g)⁻¹ by group, h1]
    group
  · rw [hr]
    intro e'
    apply h2
    have := congrArg (fun y => (r g)⁻¹ * y * r g) e'
    simpa [mul_assoc] using this
  · rw [hr, ← smul_mul_assoc, ← mul_smul_comm, h3, mul_sub, mul_one, sub_mul, Units.mul_inv]
    simp

theorem exists_neg (h : Ok δ s F) : ∃ g ∈ Gal (kF δ F), g s ≠ s := by
  obtain ⟨d, hd, hd2⟩ := h.im
  obtain ⟨l, hl, hl2⟩ := h.re
  have : FiniteDimensional ℚ F := h.tr.1
  have : NumberField F := ⟨⟩
  have : NumberField.IsTotallyReal F := h.tr.2
  have key : ∀ x : Qb, ∀ c : ℚ, 0 < c → x ^ 2 = -(c : Qb) → ∃ g ∈ Gal F, g x ≠ x := by
    intro x c hc hx
    by_contra hne
    push Not at hne
    have hxF : x ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F]
      exact fun g => hne g.1 g.2
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have hr : (NumberField.InfinitePlace.mk φ).IsReal := NumberField.IsTotallyReal.isReal _
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.InfinitePlace.embedding_mk_eq_of_isReal] at hr
    · have e : (⟨x, hxF⟩ : F) ^ 2 = -(c : F) := Subtype.ext (by simpa using hx)
      have e' := congrArg φ e
      rw [map_pow, map_neg, map_ratCast] at e'
      obtain ⟨y, hy⟩ : ∃ y : ℝ, φ ⟨x, hxF⟩ = (y : ℂ) := ⟨hr.embedding ⟨x, hxF⟩, (hr.coe_embedding_apply _).symm⟩
      rw [hy] at e'
      have : y ^ 2 = -(c : ℝ) := by exact_mod_cast e'
      nlinarith [sq_nonneg y, (Rat.cast_pos (K := ℝ)).2 hc]
    · rcases NumberField.InfinitePlace.embedding_mk_eq φ with e | e <;> rw [e] at hr
      · exact hr
      · exact NumberField.ComplexEmbedding.isReal_conjugate_iff.1 hr
  have hd0 : δ ≠ 0 := by rintro rfl; simp at hd2; exact hd.ne' hd2
  have hs0 : s ≠ 0 := by rintro rfl; simp at hl2; first | exact hl.ne' hl2 | exact hl.ne' hl2.symm | exact hl.ne' (by exact_mod_cast hl2.symm)
  have sd : ∀ g : G, g δ = δ ∨ g δ = -δ := fun g => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hd2]; simp)
  have ss : ∀ g : G, g s = s ∨ g s = -s := fun g => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hl2]; simp)
  obtain ⟨g1, h1, h1'⟩ : ∃ g ∈ Gal F, g s ≠ s := by
    by_contra hne
    push Not at hne
    refine h.out ?_
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    exact fun g => hne g.1 g.2
  obtain ⟨g3, h3, h3'⟩ := key (δ * s) (d * l) (mul_pos hd hl) (by rw [mul_pow, hd2, hl2]; push_cast; ring)
  rcases sd g3 with a | a
  · exact ⟨g3, mem_gal_adjoin_iff_fixes.2 ⟨h3, a⟩, fun e => h3' (by rw [map_mul, a, e])⟩
  rcases sd g1 with b | b
  · exact ⟨g1, mem_gal_adjoin_iff_fixes.2 ⟨h1, b⟩, h1'⟩
  refine ⟨g1 * g3, mem_gal_adjoin_iff_fixes.2 ⟨mul_mem h1 h3, by simp [a, b]⟩, ?_⟩
  have c : g3 s = s := (ss g3).resolve_right fun e => h3' (by rw [map_mul, a, e, neg_mul_neg])
  simpa [c] using h1'

end res
end ArtinGaloisProofs.LiftOfSeedRepresentation
