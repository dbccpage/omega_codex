import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Roots
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Filter Topology Set Polynomial IntermediateField

variable {K M N : Type} [Field K] [Algebra K ℂ] [TopologicalSpace M] [TopologicalSpace N] {p f : M → ℂ}
  {Z : Finset ℂ} {z c : ℂ} {x y : M}

variable (K) in
def closureAt (z : ℂ) : IntermediateField K ℂ := (algebraicClosure K⟮z⟯ ℂ).restrictScalars K

theorem mem_closureAt : c ∈ closureAt K z ↔ IsAlgebraic K⟮z⟯ c := mem_algebraicClosure_iff

theorem self_mem_closureAt : z ∈ closureAt K z := mem_closureAt.2 (isAlgebraic_algebraMap (AdjoinSimple.gen K z))

theorem mem_closureAt_of_root {q : ℂ[X]} (hq : ∀ i, q.coeff i ∈ closureAt K z) (hc : c ∈ q.roots) :
    c ∈ closureAt K z := by
  obtain ⟨P, rfl⟩ := (mem_lifts q).1 ((lifts_iff_coeff_lifts (f := algebraMap (algebraicClosure K⟮z⟯ ℂ) ℂ) q).2
    fun i => ⟨⟨_, hq i⟩, rfl⟩)
  exact mem_closureAt.2 (IsAlgebraic.restrictScalars _ ⟨P, fun h => by simp [h] at hc, (mem_aroots'.1 hc).2⟩)

theorem aeval_mem_closureAt (r : K[X]) : aeval z r ∈ closureAt K z :=
  Algebra.adjoin_le (S := (closureAt K z).toSubalgebra) (singleton_subset_iff.2 self_mem_closureAt)
    (aeval_mem_adjoin_singleton K z)

theorem isAlgebraic_of_mem_closureAt (hz : IsAlgebraic K z) (hc : c ∈ closureAt K z) : IsAlgebraic K c :=
  have := isAlgebraic_adjoin_simple hz.isIntegral
  (mem_closureAt.1 hc).restrictScalars K

theorem exists_equation_of_mem (hc : c ∈ closureAt K z) : ∃ Q : K[X][X], Q ≠ 0 ∧ (equationAt Q z).eval c = 0 := by
  obtain ⟨P, h0, hP⟩ := isAlgebraic_adjoin_iff.1 (mem_closureAt.1 hc)
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := (aeval (R := K) z).toRingHom)
    (P.map (algebraMap _ ℂ))).2 fun i => by
      rw [coeff_map]
      exact (Algebra.adjoin_singleton_eq_range_aeval K z).le (P.coeff i).2)
  refine ⟨Q, fun h => h0 ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective _ ℂ)).1 ?_), ?_⟩
  · rw [← hQ, h, Polynomial.map_zero]
  · rwa [equationAt, hQ, eval_map_algebraMap]

variable (K) in
def algebraicFunctions (p : M → ℂ) : Subalgebra K (M → ℂ) where
  carrier := {f | IsHolomorphic p f ∧ ∀ x, f x ∈ closureAt K (p x)}
  mul_mem' h k := ⟨(h.1.prod k.1).comp fun _ => analyticAt_fst.mul analyticAt_snd, fun x => mul_mem (h.2 x) (k.2 x)⟩
  add_mem' h k := ⟨(h.1.prod k.1).comp fun _ => analyticAt_fst.add analyticAt_snd, fun x => add_mem (h.2 x) (k.2 x)⟩
  algebraMap_mem' c := ⟨isHolomorphic_self.comp fun _ => analyticAt_const, fun _ => _root_.algebraMap_mem _ c⟩

theorem self_mem_algebraicFunctions : p ∈ algebraicFunctions K p := ⟨isHolomorphic_self, fun _ => self_mem_closureAt⟩

theorem const_mem_algebraicFunctions (hc : IsAlgebraic K c) : (fun _ => c) ∈ algebraicFunctions K p :=
  ⟨isHolomorphic_self.comp fun _ => analyticAt_const, fun _ => mem_closureAt.2 (hc.tower_top _)⟩

theorem comp_mem_algebraicFunctions (hf : f ∈ algebraicFunctions K p) {π : N → M} (hπ : Continuous π) :
    (fun y => f (π y)) ∈ algebraicFunctions K fun y => p (π y) := ⟨hf.1.comp_right hπ, fun _ => hf.2 _⟩

theorem eval_mem_algebraicFunctions (hf : f ∈ algebraicFunctions K p) (Q : K[X][X]) :
    (fun x => (equationAt Q (p x)).eval (f x)) ∈ algebraicFunctions K p := by
  refine ⟨(isHolomorphic_self.prod hf.1).comp fun _ => analyticAt_equationAt Q _, fun x => ?_⟩
  simp only [equationAt, eval_map, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aeval_mem_closureAt _) (pow_mem (hf.2 x) i)

namespace IsUnbranched
variable (hp : IsUnbranched Z p)
include hp

theorem isAlgebraic_of_const [CharZero K] (hf : f ∈ algebraicFunctions K p) (h : ∀ y, f y = f x) :
    IsAlgebraic K (f x) := by
  obtain ⟨_, hy, y, rfl⟩ := dense_isAlgebraic.inter_nhds_nonempty (hp.map_nhds x ▸ range_mem_map)
  exact h y ▸ isAlgebraic_of_mem_closureAt (IsAlgebraic.tower_top K hy) (hf.2 y)

variable [Countable K] [T2Space M] [ConnectedSpace M]

theorem exists_equation (hf : f ∈ algebraicFunctions K p) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ ∀ x, (equationAt Q (p x)).eval (f x) = 0 := by
  have c (R : Type) [CommRing R] [Countable R] : Countable R[X] := (basisMonomials R).repr.injective.countable
  obtain ⟨Q, h⟩ := hp.exists_eq_zero (fun Q : {Q : K[X][X] // Q ≠ 0} => (eval_mem_algebraicFunctions hf Q).1)
    fun x => let ⟨Q, h0, h⟩ := exists_equation_of_mem (hf.2 x); ⟨⟨Q, h0⟩, h⟩
  exact ⟨Q, Q.2, h⟩

theorem exists_polynomial_zeros (hf : f ∈ algebraicFunctions K p) (hy : f y ≠ 0) :
    ∃ r : K[X], r ≠ 0 ∧ ∀ x, f x = 0 → aeval (p x) r = 0 := by
  obtain ⟨Q, h0, h⟩ := hp.exists_equation hf
  obtain ⟨P, e, hP⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q h0 0
  rw [e] at h
  have := (eval_mem_algebraicFunctions hf P).1.eq_zero hp
    (((hf.1.continuous hp.continuous).continuousAt.eventually_ne hy).mono fun x hx => by
      simpa [equationAt, hx] using h x)
  exact ⟨P.coeff 0, by simpa [X_dvd_iff] using hP, fun x hx => by
    simpa [equationAt, hx, ← coeff_zero_eq_eval_zero] using this x⟩

theorem eq_zero_of_transcendental (hf : f ∈ algebraicFunctions K p) (hx : Transcendental K (p x)) (h : f x = 0)
    (y : M) : f y = 0 := by_contra fun hy =>
  let ⟨r, h0, hr⟩ := hp.exists_polynomial_zeros hf hy
  hx ⟨r, h0, hr x h⟩

theorem eq_of_transcendental {f'} (hf : f ∈ algebraicFunctions K p) (hf' : f' ∈ algebraicFunctions K p)
    (hx : Transcendental K (p x)) (h : f x = f' x) (y : M) : f y = f' y :=
  sub_eq_zero.1 (hp.eq_zero_of_transcendental (sub_mem hf hf') hx (sub_eq_zero.2 h) y)

theorem exists_ringEquiv (hx : Transcendental K (p x)) (hy : Transcendental K (p y)) :
    ∃ σ : ℂ ≃+* ℂ, ∀ f ∈ algebraicFunctions K p, σ (f x) = f y := by
  let ev (x : M) := (Pi.evalRingHom _ x).comp (algebraicFunctions K p).val.toRingHom
  have inj {x} (hx : Transcendental K (p x)) : Function.Injective (ev x) := fun f f' h =>
    Subtype.ext (funext (hp.eq_of_transcendental f.2 f'.2 hx h))
  have : Countable K⟮p x⟯ := Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le K _).trans (by simp))
  have : Countable (algebraicFunctions K p) := countable_univ_iff.1
    (((Algebraic.countable K⟮p x⟯ ℂ).preimage (inj hx)).mono fun f _ => mem_closureAt.1 (f.2.2 x))
  obtain ⟨σ, h⟩ := Forms.Prym.Embeddings.exists_conj _ _ (inj hx) (inj hy)
  exact ⟨σ, fun f hf => h ⟨f, hf⟩⟩

theorem exists_simple_equation [CharZero K] (hf : f ∈ algebraicFunctions K p) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ (∀ x, (equationAt Q (p x)).eval (f x) = 0) ∧
      ∃ r : K[X], r ≠ 0 ∧ ∀ x, (equationAt Q (p x)).derivative.eval (f x) = 0 → aeval (p x) r = 0 := by
  obtain ⟨Q, ⟨h0, h⟩, min⟩ := degree_lt_wf.has_min _ (hp.exists_equation hf)
  refine ⟨Q, h0, h, ?_⟩
  by_cases d : Q.derivative = 0
  · rw [eq_C_of_derivative_eq_zero d] at h h0
    exact ⟨_, C_ne_zero.1 h0, fun x _ => by simpa [equationAt] using h x⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun k => min _ ⟨d, k⟩ (degree_derivative_lt h0)
  simpa only [equationAt, derivative_map] using
    hp.exists_polynomial_zeros (eval_mem_algebraicFunctions hf Q.derivative) hy

end IsUnbranched

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
