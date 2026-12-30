import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.IntegrallyClosedSubrings
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.InvertingTwo

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open MvPowerSeries NormalisedTower
open Filter hiding map

variable {A B J F : Type} [CommRing A] [CommRing B] [Field F]

def contracted (S : Subring B) : Subring (MvPowerSeries J B) :=
  ((rescale fun _ => 2).comp (map S.subtype)).range

theorem mem_contracted {S : Subring B} {P : MvPowerSeries J B} :
    P ∈ contracted S ↔ ∀ β, ∃ s : S, coeff β P = 2 ^ β.degree * s := by
  have e (Q : MvPowerSeries J S) β :
      coeff β (rescale (fun _ => 2) (map S.subtype Q)) = 2 ^ β.degree * (coeff β Q).1 := by
    rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    rfl
  refine ⟨fun ⟨Q, h⟩ β => ⟨_, h ▸ e Q β⟩, fun h => ?_⟩
  choose Q h using h
  exact ⟨Q, ext fun β => (e Q β).trans (h β).symm⟩

theorem coeff_two_pow_mul (k : ℕ) (P : MvPowerSeries J B) (β) :
    coeff β (2 ^ k * P) = 2 ^ k * coeff β P := by
  rw [← coeff_C_mul, map_pow, map_ofNat]

theorem exists_eval_eq {S : Subring B} {p : MvPolynomial J B} {x : J → B} (hx : ∀ i, x i ∈ S) {N : ℕ}
    (hp : (p : MvPowerSeries J B) ∈ contracted S) (low : ∀ β, β.degree < N → p.coeff β = 0) :
    ∃ s : S, p.eval x = 2 ^ N * s := by
  choose s hs using mem_contracted.1 hp
  refine ⟨∑ β ∈ p.support, 2 ^ (β.degree - N) * s β * ∏ i ∈ β.support, ⟨x i, hx i⟩ ^ β i, ?_⟩
  rw [← S.subtype_apply, map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  simp only [map_mul, map_pow, map_ofNat, map_prod, ← mul_assoc]
  rw [pow_mul_pow_sub _ (not_lt.1 (mt (low β) (MvPolynomial.mem_support_iff.1 hβ)))]
  exact congrArg (· * _) (hs β)

theorem eventually_gt (k : ℕ) : ∀ᶠ N in hyperfilter ℕ, k < N :=
  Nat.hyperfilter_le_atTop (eventually_gt_atTop k)

structure Summation (A B J : Type) [CommRing A] [CommRing B] where
  ring : Subring B
  series : A →+* MvPowerSeries J B
  point : J → B
  isUnit_two : IsUnit (2 : B)
  point_mem : ∀ i, point i ∈ ring
  series_mem : ∀ f, series f ∈ saturation (contracted ring)

namespace Summation

variable (D : Summation A B J)

def graph : Subring (A × (ℕ → B)) where
  carrier := {z | ∀ N, ∃ p : MvPolynomial J B,
    MvPolynomial.coeToMvPowerSeries.ringHom p ∈ contracted D.ring ∧
      (∀ β, β.degree < N → coeff β (MvPolynomial.coeToMvPowerSeries.ringHom p) = coeff β (D.series z.1)) ∧
      p.eval D.point = z.2 N}
  zero_mem' _ := ⟨0, by simp⟩
  one_mem' _ := ⟨1, by simp⟩
  neg_mem' h N := let ⟨p, m, c, e⟩ := h N
    ⟨-p, by rw [map_neg]; exact neg_mem m, fun β hβ => by simp only [Prod.fst_neg, map_neg, c β hβ],
      by simp [e]⟩
  add_mem' h h' N := let ⟨p, m, c, e⟩ := h N; let ⟨p', m', c', e'⟩ := h' N
    ⟨p + p', by rw [map_add]; exact add_mem m m',
      fun β hβ => by simp only [Prod.fst_add, map_add, c β hβ, c' β hβ], by simp [e, e']⟩
  mul_mem' h h' N := by
    classical
    obtain ⟨⟨p, m, c, e⟩, p', m', c', e'⟩ := And.intro (h N) (h' N)
    refine ⟨p * p', by rw [map_mul]; exact mul_mem m m', fun β hβ => ?_, by simp [e, e']⟩
    simp only [Prod.fst_mul, map_mul, coeff_mul]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hγ, map_add] at hβ
    rw [c _ (by omega), c' _ (by omega)]

variable [Finite J]

def sum (N : ℕ) : A →+ B :=
  .mk' (fun f => (truncTotal N (D.series f)).eval D.point) (by simp)

theorem sum_apply (N : ℕ) (f : A) : D.sum N f = (truncTotal N (D.series f)).eval D.point := rfl

theorem sum_mem_graph (f : A) : (f, fun N => D.sum N f) ∈ saturation D.graph := by
  refine (D.series_mem f).imp fun k hk N => ⟨truncTotal N (D.series (2 ^ k * f)),
    mem_contracted.2 fun β => ?_, fun β => coeff_truncTotal _, ?_⟩
  · rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite,
      map_mul, map_pow, map_ofNat]
    split_ifs
    exacts [mem_contracted.1 hk β, ⟨0, by simp⟩]
  · simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using! map_nsmul (D.sum N) (2 ^ k) f

theorem eventually_sum_eq {z : A × (ℕ → B)} (hz : z ∈ saturation D.graph) :
    ∀ᶠ N in hyperfilter ℕ, ∃ s : D.ring, D.sum N z.1 = z.2 N + 2 * s := by
  obtain ⟨k, hk⟩ := sub_mem (D.sum_mem_graph z.1) hz
  filter_upwards [eventually_gt k] with N hN
  obtain ⟨p, m, c, e⟩ := hk N
  obtain ⟨s, hs⟩ := exists_eval_eq D.point_mem (N := k + 1) m fun β hβ => by simpa using c β (by omega)
  have e : p.eval D.point = 2 ^ k * (D.sum N z.1 - z.2 N) := e
  exact ⟨s, (D.isUnit_two.pow k).mul_left_cancel (by linear_combination hs - e)⟩

theorem sum_mul (f f' : A) :
    ∀ᶠ N in hyperfilter ℕ, ∃ s : D.ring, D.sum N (f * f') = D.sum N f * D.sum N f' + 2 * s :=
  D.eventually_sum_eq (z := (f, fun N => D.sum N f) * (f', fun N => D.sum N f'))
    (mul_mem (D.sum_mem_graph f) (D.sum_mem_graph f'))

theorem sum_polynomial {f : A} (p : MvPolynomial J B) (h : D.series f = p) :
    ∀ᶠ N in hyperfilter ℕ, D.sum N f = p.eval D.point := by
  filter_upwards [eventually_gt p.totalDegree] with N hN
  rw [sum_apply, h, (truncTotal_coe_eq_self_iff p (by omega)).2 hN]

theorem sum_one : ∀ᶠ N in hyperfilter ℕ, D.sum N 1 = 1 := by
  simpa using D.sum_polynomial (f := 1) 1 (by simp)

theorem sum_contracted {f : A} (h : D.series f ∈ contracted D.ring) :
    ∀ᶠ N in hyperfilter ℕ, ∃ s : D.ring, D.sum N f = constantCoeff (D.series f) + 2 * s := by
  classical
  filter_upwards [eventually_gt 0] with N hN
  obtain ⟨s, e⟩ := exists_eval_eq D.point_mem (N := 1)
    (p := truncTotal N (D.series f) - .C (constantCoeff (D.series f)))
    (mem_contracted.2 fun β => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, coeff_truncTotal_eq_ite]
      obtain rfl | ne := eq_or_ne 0 β
      · exact ⟨0, by simp [hN]⟩
      simp only [ne, ↓reduceIte, sub_zero]
      split_ifs
      exacts [mem_contracted.1 h β, ⟨0, by simp⟩])
    fun β hβ => by
      simp [(Finsupp.degree_eq_zero_iff β).1 (by omega), coeff_truncTotal_eq_ite, hN]
  exact ⟨s, by rwa [map_sub, MvPolynomial.eval_C, pow_one, sub_eq_iff_eq_add'] at e⟩

def integers : Subring A where
  carrier := {f | ∀ᶠ N in hyperfilter ℕ, D.sum N f ∈ D.ring}
  zero_mem' := by simp
  one_mem' := D.sum_one.mono fun _ e => e ▸ one_mem _
  neg_mem' := by simp
  add_mem' h h' := (Eventually.and h h').mono fun _ m => by rw [map_add]; exact add_mem m.1 m.2
  mul_mem' {f f'} h h' := ((D.sum_mul f f').and (Eventually.and h h')).mono fun _ ⟨⟨s, e⟩, m⟩ =>
    e ▸ add_mem (mul_mem m.1 m.2) (2 * s).2

theorem mem_integers {f : A} : f ∈ D.integers ↔ ∀ᶠ N in hyperfilter ℕ, D.sum N f ∈ D.ring := .rfl

theorem isIntegrallyClosedIn (closed : IsIntegrallyClosedIn D.ring B) :
    IsIntegrallyClosedIn D.integers A := by
  refine Subring.isIntegrallyClosedIn_iff.2 fun f ⟨p, monic, root⟩ => D.mem_integers.2 ?_
  have zero : f ^ (p.natDegree + 1) + ∑ i : Fin p.natDegree, (p.coeff i).1 * f ^ (i + 1 : ℕ) = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, monic.coeff_natDegree, map_one,
      one_mul, Finset.sum_range] at root
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, ← add_mul]
    exact mul_eq_zero_of_left root f
  have near := D.eventually_sum_eq (add_mem (pow_mem (D.sum_mem_graph f) (p.natDegree + 1))
    (sum_mem (t := .univ) fun (i : Fin p.natDegree) _ =>
      mul_mem (D.sum_mem_graph (p.coeff i)) (pow_mem (D.sum_mem_graph f) (i + 1))))
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.pow_mk, Prod.mk_mul_mk, zero,
    map_zero, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply] at near
  filter_upwards [near, eventually_all.2 fun i : Fin p.natDegree => D.mem_integers.1 (p.coeff i).2]
    with N ⟨s, e⟩ m
  exact mem_of_monic_mem closed .univ _ (fun i => i.1 + 1) m (fun i _ => i.2)
    (eq_neg_of_add_eq_zero_left e.symm ▸ neg_mem (2 * s).2)

theorem exists_residue (φ : D.ring →+* F) (two : (2 : F) = 0) :
    ∃ ψ : D.integers →+* Germ (hyperfilter ℕ : Filter ℕ) F, ∀ f : D.integers,
      (∀ᶠ N in hyperfilter ℕ, ∃ s, φ s = 0 ∧ D.sum N f = s) → ψ f = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : B → F, ∀ s : D.ring, r s = φ s :=
    ⟨Function.extend Subtype.val φ 0, Subtype.val_injective.extend_apply _ _⟩
  refine ⟨.mk' ⟨⟨fun f => ↑(fun N => r (D.sum N f)), Germ.coe_eq.2 ?_⟩, fun f f' => Germ.coe_eq.2 ?_⟩
    fun f f' => Germ.coe_eq.2 ?_, fun f h => Germ.coe_eq.2 ?_⟩
  · exact D.sum_one.mono fun N e => (congrArg r e).trans ((hr 1).trans φ.map_one)
  · filter_upwards [D.sum_mul f f', D.mem_integers.1 f.2, D.mem_integers.1 f'.2] with N ⟨s, e⟩ m m'
    refine (congrArg r e).trans ((hr (⟨_, m⟩ * ⟨_, m'⟩ + 2 * s)).trans ?_)
    rw [map_add, map_mul, map_mul, map_ofNat, two, zero_mul, add_zero, ← hr, ← hr]
  · filter_upwards [D.mem_integers.1 f.2, D.mem_integers.1 f'.2] with N m m'
    refine (congrArg r (map_add _ _ _)).trans ((hr (⟨_, m⟩ + ⟨_, m'⟩)).trans ?_)
    rw [map_add, ← hr, ← hr]
  · exact h.mono fun N ⟨s, zero, e⟩ => (congrArg r e).trans ((hr s).trans zero)

end Summation

theorem mem_range_map {S : Subring B} {P : MvPowerSeries J B} :
    P ∈ (map S.subtype).range ↔ ∀ β, coeff β P ∈ S :=
  ⟨fun ⟨Q, h⟩ β => h ▸ (coeff β Q).2, fun h => ⟨fun β => ⟨_, h β⟩, rfl⟩⟩

theorem isIntegrallyClosedIn_comap [Finite J] {S : Subring B} (closed : IsIntegrallyClosedIn S B)
    (two : IsUnit (2 : B)) (T : A →+* MvPowerSeries J B) (hT : ∀ f, T f ∈ saturation (contracted S)) :
    IsIntegrallyClosedIn ((map S.subtype).range.comap T) A := by
  let := MvPolynomial.algebraMvPolynomial (σ := J) (R := S) (S := B)
  let O := integralClosure (MvPolynomial J S) (MvPolynomial J B)
  have mem (p : MvPolynomial J S) : p.map S.subtype ∈ O := O.algebraMap_mem p
  let D : Summation A (MvPolynomial J B) J :=
    { ring := O.toSubring
      series := (map MvPolynomial.C).comp T
      point := .X
      isUnit_two := two.map MvPolynomial.C
      point_mem := fun i => by simpa using mem (.X i)
      series_mem := fun f => (hT f).imp fun k hk => mem_contracted.2 fun β => by
        obtain ⟨s, e⟩ := mem_contracted.1 hk β
        refine ⟨⟨_, mem (.C s)⟩, ?_⟩
        rw [coeff_two_pow_mul] at e ⊢
        simpa [map_ofNat] using congrArg (MvPolynomial.C (σ := J)) e }
  have sum N f : D.sum N f ∈ D.ring ↔ ∀ β, (truncTotal N (T f)).coeff β ∈ S := by
    have e : D.sum N f = truncTotal N (T f) := by
      simp only [Summation.sum_apply, D, RingHom.comp_apply, truncTotal, truncFinset_map,
        MvPolynomial.eval_map, MvPolynomial.eval₂_eta]
    rw [e]
    exact MvPolynomial.isIntegral_iff_isIntegral_coeff.trans (forall_congr' fun β =>
      ⟨fun h => Subring.isIntegrallyClosedIn_iff.1 closed h, fun h => isIntegral_algebraMap (x := (⟨_, h⟩ : S))⟩)
  suffices e : (map S.subtype).range.comap T = D.integers from
    e ▸ D.isIntegrallyClosedIn (isIntegrallyClosedIn_integralClosure _ _)
  ext f
  simp only [Subring.mem_comap, mem_range_map, D.mem_integers, sum, coeff_truncTotal_eq_ite]
  refine ⟨fun h => .of_forall fun N β => by split_ifs; exacts [h β, zero_mem _], fun h β => ?_⟩
  obtain ⟨N, m, lt⟩ := (h.and (eventually_gt β.degree)).exists
  simpa only [lt, ↓reduceIte] using m β

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
