import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Affine
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Rigidity Moduli Series WithZero

variable {G A : Type} [Group G] [CommRing A] {n g k l : ℕ} (W : Cover G n A) (e : Bool) {f w : Series G n A}

def filtration (k : ℕ) : Submodule A (Series G n A) := W.ring.toSubmodule ⊓ degreeLE G n A k

def denominator : Series G n A := bif e then coord else 1

omit [Group G] in
theorem isUnit_denominator : IsUnit (denominator e : Series G n A) := e.rec isUnit_one isUnit_coord

theorem filtration_mono : Monotone (filtration W) := fun _ _ h =>
  inf_le_inf_left _ (degreeLE_mono (Nat.cast_le.2 h))

variable {W} in
theorem mul_mem_filtration (hf : f ∈ filtration W k) (hw : w ∈ filtration W l) : f * w ∈ filtration W (k + l) :=
  ⟨W.ring.mul_mem hf.1 hw.1, mul_mem_degreeLE hf.2 hw.2⟩

theorem poly_mem_filtration {q : Polynomial A} (h : q.natDegree ≤ k) : poly q ∈ filtration W k :=
  filtration_mono W h ⟨Algebra.adjoin_le (Set.singleton_subset_iff.2 W.coord_mem)
    (Polynomial.aeval_mem_adjoin_singleton A _), poly_mem_degreeLE q⟩

theorem denominator_pow_mem (k : ℕ) : denominator e ^ k ∈ filtration W k := by
  cases e
  · simpa [denominator] using poly_mem_filtration W (k := k) (q := 1) (by simp)
  · simpa [denominator] using poly_mem_filtration W (Polynomial.natDegree_X_pow_le k)

variable {W e} in
theorem eventually_mem_filtration (h : ∃ k, denominator e ^ k * f ∈ filtration W k) :
    ∀ᶠ k in atTop, denominator e ^ k * f ∈ filtration W k := by
  refine eventually_atTop.2 (h.imp fun k h l hl => ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [pow_add, mul_assoc]
  exact mul_mem_filtration (denominator_pow_mem W e m) h

def piece : Subalgebra A (Series G n A) where
  carrier := {f | ∃ k, denominator e ^ k * f ∈ filtration W k}
  mul_mem' := fun ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, by convert mul_mem_filtration h h' using 1; ring⟩
  add_mem' h h' := ((eventually_mem_filtration h).and (eventually_mem_filtration h')).exists.imp
    fun _ h => by rw [mul_add]; exact add_mem h.1 h.2
  algebraMap_mem' a := ⟨0, by simpa using poly_mem_filtration W (Polynomial.natDegree_C a).le⟩

def dehomogenise (k : ℕ) : filtration W k →ₗ[A] piece W e where
  toFun w := ⟨Ring.inverse (denominator e ^ k) * w.1, k, by
    rw [Ring.mul_inverse_cancel_left _ _ ((isUnit_denominator e).pow k)]; exact w.2⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

variable {W} in
theorem mul_dehomogenise (w : filtration W k) :
    (denominator e : Series G n A) ^ k * (dehomogenise W e k w).1 = w.1 :=
  Ring.mul_inverse_cancel_left _ _ ((isUnit_denominator e).pow k)

variable {W e} in
theorem dehomogenise_eq {w : filtration W k} {b : piece W e} (h : w.1 = denominator e ^ k * b.1) :
    dehomogenise W e k w = b :=
  Subtype.ext (((isUnit_denominator e).pow k).mul_left_cancel ((mul_dehomogenise e w).trans h))

def coordinate : piece W e := dehomogenise W e 1 ⟨_, denominator_pow_mem W (!e) 1⟩

theorem mul_coordinate : denominator e * (coordinate W e).1 = denominator (!e) := by
  simpa only [pow_one, coordinate] using mul_dehomogenise e ⟨_, denominator_pow_mem W (!e) 1⟩

theorem piece_le_fractions : piece W e ≤ W.fractions := fun f ⟨k, h, _⟩ => by
  cases e
  · exact ⟨1, Polynomial.monic_one, by simpa [denominator] using h⟩
  · exact ⟨_, Polynomial.monic_X_pow k, by simpa [denominator] using h⟩

theorem eventually_filtration_succ : ∀ᶠ k in atTop, ∀ w ∈ filtration W (k + 1),
    ∃ a b : filtration W k, w = denominator e * a.1 + denominator (!e) * b.1 := by
  obtain ⟨ρ, m, hρ, -, hm⟩ := W.exists_projection
  filter_upwards [eventually_gt_atTop m.toNat] with k hk w hw
  obtain ⟨f, rfl⟩ : coord ^ 1 ∣ w := (isUnit_coord.pow 1).dvd
  have hf : f ∈ degreeLE G n A k := by simpa using coord_pow_mul_mem_degreeLE.1 hw.2
  have ha : ρ f ∈ filtration W k :=
    ⟨hρ.1 f, by simpa using sub_mem hf (degreeLE_mono (b := k) (by omega) (hm f))⟩
  have hb : coord ^ 1 * (f - ρ f) ∈ filtration W k :=
    ⟨by rw [mul_sub]; exact W.ring.sub_mem hw.1 (mul_mem (pow_mem W.coord_mem 1) ha.1),
      coord_pow_mul_mem_degreeLE.2 (degreeLE_mono (by omega) (hm f))⟩
  cases e
  · exact ⟨⟨_, hb⟩, ⟨_, ha⟩, by simp [denominator]; ring⟩
  · exact ⟨⟨_, ha⟩, ⟨_, hb⟩, by simp [denominator]; ring⟩

variable [Fintype G]

theorem piece_false : piece W false = W.ring := by
  ext f
  exact ⟨fun ⟨k, h, _⟩ => by simpa [denominator] using h, fun h => (exists_mem_degreeLE f).imp fun k hk => by
    simpa [denominator, filtration] using ⟨h, hk⟩⟩

theorem eventually_exists_generators : ∀ᶠ k in atTop, ∃ (s : Finset ((G × Fin n) × ℤ)) (v : s → filtration W k),
    (∀ w : filtration W k, ∑ q : s, coeff q.1.1 q.1.2 w.1 • v q = w) ∧ ∀ t : A →+* ℂ,
      ∀ w ∈ filtration (W.map t) k, ∑ q : s, coeff q.1.1 q.1.2 w • Series.map t (v q) = w := by
  obtain ⟨ρ, m, hρ, h₀, hm⟩ := W.exists_projection
  filter_upwards [eventually_ge_atTop m.toNat] with k hk
  let s : Finset ((G × Fin n) × ℤ) := .univ ×ˢ .Ico (-k) (- -1)
  refine ⟨s, fun q => ⟨ρ (monomialAt q.1.1 q.1.2), hρ.1 _, ?_⟩, fun w => Subtype.ext ?_, fun t w hw => ?_⟩
  · simpa using sub_mem (monomialAt_mem_degreeLE q.1.1 (Finset.mem_Ico.1 (Finset.mem_product.1 q.2).2).1)
      (degreeLE_mono (b := k) (by omega) (hm (monomialAt q.1.1 q.1.2)))
  · refine Eq.trans ?_ (hρ.2 _ w.2.1)
    rw [apply_eq_sum ρ h₀ w.2.2, ← Finset.sum_product', Submodule.coe_sum, ← Finset.sum_coe_sort s]
    rfl
  obtain ⟨ρ', hρ', h₀', h, -⟩ := exists_isProj_map hρ h₀ t
  refine Eq.trans ?_ (hρ'.2 _ ((W.ring_map t).eq_span.le hw.1))
  rw [apply_eq_sum ρ' h₀' hw.2, ← Finset.sum_product', ← Finset.sum_coe_sort s]
  simp only [← h, map_monomialAt, RingHom.id_apply]

theorem finite_piece : (Polynomial.aeval (R := A) (coordinate W e)).Finite := by
  obtain ⟨m, hm, s, v, hv, -⟩ :=
    ((eventually_forall_ge_atTop.2 (eventually_filtration_succ W e)).and (eventually_exists_generators W)).exists
  let _ := (Polynomial.aeval (R := A) (coordinate W e)).toRingHom.toAlgebra
  let N := Submodule.span (Polynomial A) (Set.range fun q => dehomogenise W e m (v q))
  have hN (q : Polynomial A) {b} (hb : b ∈ N) : q.aeval (coordinate W e) * b ∈ N := N.smul_mem q hb
  have key (k) (hk : m ≤ k) (w) : dehomogenise W e k w ∈ N := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [← hv w, map_sum]
      refine sum_mem fun q _ => ?_
      rw [map_smul, Algebra.smul_def, ← Polynomial.aeval_C (coordinate W e)]
      exact hN _ (Submodule.subset_span ⟨q, rfl⟩)
    | succ k hk ih =>
      obtain ⟨a, b, h⟩ := hm k hk w w.2
      convert add_mem (ih a) (hN .X (ih b)) using 1
      refine dehomogenise_eq ?_
      rw [h, Polynomial.aeval_X, ← mul_dehomogenise e a, ← mul_dehomogenise e b, ← mul_coordinate W e]
      push_cast
      ring
  refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, (Submodule.eq_top_iff' (p := N)).2 fun b => ?_⟩⟩
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop m).and (eventually_mem_filtration b.2)).exists
  exact dehomogenise_eq (w := ⟨_, h⟩) (b := b) rfl ▸ key k hk _

variable {W}

theorem map_mem_fractions {B : Type} [CommRing B] (t : A →+* B) (h : f ∈ W.fractions) :
    Series.map t f ∈ (W.map t).fractions :=
  let ⟨q, hq, h⟩ := h; ⟨_, hq.map t, by simpa only [map_mul, map_poly] using W.map_mem t h⟩

variable (W g) in
structure SmoothFibre (t : A →+* ℂ) (C : GaloisCurve ℂ g G) extends C.Presentation (W.map t) where
  isSmooth : (W.map t).IsSmooth g

namespace SmoothFibre
variable {t : A →+* ℂ} {C : GaloisCurve ℂ g G} (j : SmoothFibre g W t C)

theorem injective : Function.Injective j.expand :=
  let ⟨_, h, _⟩ := j.isSmooth
  .of_comp (f := sheet (1, ⟨0, h.pos⟩)) ((sheet _).comp j.expand.toRingHom).injective

def restrict (f : Series G n A) : C.F := Function.invFun j.expand (Series.map t f)

theorem expand_restrict (h : f ∈ W.fractions) : j.expand (j.restrict f) = Series.map t f :=
  Function.invFun_eq (j.range_eq.ge (map_mem_fractions t h))

theorem restrict_eq {a : C.F} (h : Series.map t f = j.expand a) : j.restrict f = a := by
  rw [restrict, h, Function.leftInverse_invFun j.injective]

theorem expand_restrict_ring (h : f ∈ W.ring) : j.expand (j.restrict f) = Series.map t f :=
  j.expand_restrict (piece_le_fractions W false ((piece_false W).ge h))

@[simp] theorem expand_restrict_piece (b : piece W e) : j.expand (j.restrict b) = Series.map t b :=
  j.expand_restrict (piece_le_fractions W e b.2)

theorem restrict_ne_zero (h : f ∈ W.fractions) (hf : IsUnit f) : j.restrict f ≠ 0 := fun e =>
  have := j.injective.nontrivial
  (hf.map (Series.map t)).ne_zero (by rw [← j.expand_restrict h, e, map_zero])

theorem restrict_smul (γ : G) (h : f ∈ W.ring) : j.restrict (γ • f) = γ • j.restrict f :=
  j.restrict_eq (by rw [j.expand_smul, j.expand_restrict_ring h, map_group_smul])

@[simps] def restrictHom : piece W e →+* C.F where
  toFun b := j.restrict b
  map_one' := j.restrict_eq (by simp)
  map_zero' := j.restrict_eq (by simp)
  map_mul' _ _ := j.restrict_eq (by simp)
  map_add' _ _ := j.restrict_eq (by simp)

def x : C.F := j.restrict coord

@[simp] theorem expand_x : j.expand j.x = coord := (j.expand_restrict_ring W.coord_mem).trans (map_coord t)

theorem transcendental : Transcendental ℂ j.x := transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ => by
  obtain ⟨_, h, _⟩ := j.isSmooth
  simpa using congr((sheet (1, ⟨0, h.pos⟩) (j.expand $hc)).coeff (-1))

theorem x_ne_zero : j.x ≠ 0 := fun h => j.transcendental (h ▸ isAlgebraic_zero)

theorem map_denominator : Series.map t (denominator e) = j.expand (bif e then j.x else 1) := by
  cases e <;> simp [denominator]

theorem restrict_coordinate : j.restrictHom e (coordinate W e) = bif e then j.x⁻¹ else j.x := by
  have h := congrArg (Series.map t) (mul_coordinate W e)
  rw [map_mul, j.map_denominator, j.map_denominator, ← j.expand_restrict_piece, ← map_mul, j.injective.eq_iff] at h
  cases e
  · simpa using h
  · exact eq_inv_of_mul_eq_one_right h

theorem expand_mem_degreeLE {a : C.F} (h : ∀ P : Place ℂ C.F, j.x ∉ P.ring → a ∈ P.ring) :
    j.expand a ∈ degreeLE G n ℂ 0 := fun i => by
  let V := (Valued.v (R := LaurentSeries ℂ)).valuationSubring.comap ((sheet i).comp j.expand.toRingHom)
  have hV (a) : a ∈ V ↔ ∀ l < 0, coeff i l (j.expand a) = 0 :=
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ (D := 0)
  have hx : j.x ∉ V := fun h => by simpa [coeff_apply] using (hV _).1 h (-1)
  exact (hV a).1 (h ⟨V, fun e => hx (e ▸ trivial), fun c => (hV _).2 fun l hl => by simp [coeff_apply, hl.ne]⟩ hx)

theorem eventually_expand_mem {a : C.F}
    (h : ∀ P : Place ℂ C.F, (bif e then j.x⁻¹ else j.x) ∈ P.ring → a ∈ P.ring) :
    ∀ᶠ k in atTop, denominator e ^ k * j.expand a ∈ filtration (W.map t) k := by
  have hr {a} := (j.isSmooth.mem_ring j.toPresentation (f := a) j.expand_x).2
  refine eventually_mem_filtration ?_
  cases e
  · exact (piece_false _).ge (hr h)
  obtain ⟨k, hk⟩ := ((Place.finite_ord_ne_zero ℂ a).image fun P => (P.ord a).natAbs).bddAbove
  refine ⟨k, ?_, coord_pow_mul_mem_degreeLE.2 ?_⟩
  swap
  · simpa using j.expand_mem_degreeLE fun P hP => h P ((P.ring.mem_or_inv_mem _).resolve_left hP)
  suffices j.expand (j.x ^ k * a) ∈ (W.map t).ring by simpa [denominator] using this
  refine hr fun P hP => (em (a ∈ P.ring)).elim (mul_mem (pow_mem hP k)) fun ha => ?_
  have hx : j.x⁻¹ ∉ P.ring := mt (h P) ha
  simp only [← P.ord_nonneg_iff, not_le, Place.ord_inv] at ha hx ⊢
  have : (P.ord a).natAbs ≤ k := hk ⟨P, ha.ne, rfl⟩
  have : -P.ord a ≤ k := by omega
  rw [P.ord_mul (pow_ne_zero _ j.x_ne_zero) (P.ne_zero_of_ord_ne_zero ha.ne), Place.ord_pow]
  nlinarith

theorem isAffineModel (ht : Function.Surjective t) : IsAffineModel t (j.restrictHom e) (coordinate W e) where
  surjective := ht
  finite := finite_piece W e
  map_algebraMap a := j.restrict_eq (by simp)
  transcendental := by
    rw [restrict_coordinate]
    exact e.rec j.transcendental (mt IsAlgebraic.inv_iff.1 j.transcendental)
  exists_eq a h := by
    rw [restrict_coordinate] at h
    obtain ⟨k, h, s, v, -, hv⟩ := ((j.eventually_expand_mem e h).and (eventually_exists_generators W)).exists
    choose σ hσ using ht
    have hd : Series.map t (denominator e) = (denominator e : Series G n ℂ) := by cases e <;> simp [denominator]
    refine ⟨dehomogenise W e k (∑ q : s, σ (coeff q.1.1 q.1.2 (denominator e ^ k * j.expand a)) • v q),
      j.restrict_eq (((isUnit_denominator e).pow k).mul_left_cancel (Eq.trans ?_ (hv t _ h)))⟩
    rw [← hd, ← map_pow, ← map_mul, mul_dehomogenise]
    simp [hσ]
  ker_le b (hb : j.restrict b = 0) := by
    obtain ⟨k, h, s, v, hv, -⟩ := ((eventually_mem_filtration b.2).and (eventually_exists_generators W)).exists
    rw [← dehomogenise_eq (w := ⟨_, h⟩) (b := b) rfl, ← hv ⟨_, h⟩, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker, ← coeff_map]
    simp only [map_mul, ← j.expand_restrict_piece e b, hb, map_zero, mul_zero]

end SmoothFibre

theorem exists_mul_eq (hf : f ∈ W.fractions) : ∃ a s : piece W e, IsUnit s.1 ∧ f * s = a := by
  obtain ⟨q, hq, h⟩ := hf
  obtain ⟨k, hk⟩ := exists_mem_degreeLE (poly q * f)
  refine ⟨dehomogenise W e (max k q.natDegree) ⟨_, filtration_mono W (le_max_left ..) ⟨h, hk⟩⟩,
    dehomogenise W e (max k q.natDegree) ⟨_, poly_mem_filtration W (le_max_right ..)⟩,
    ((isUnit_denominator e).pow _).ringInverse.mul (isUnit_poly hq), (mul_comm ..).trans (mul_assoc ..)⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
