import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Rigidity Module
open Transfer (Point)
open scoped IntermediateField Polynomial

section algebra
variable {k F ι : Type} [Field k] [Field F] [Algebra k F] {x : F}
open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_forall_div_mem (O : ValuationSubring k) {s : Finset ι} {c : ι → k} {i : ι} (hi : i ∈ s)
    (hc : c i ≠ 0) : ∃ j ∈ s, c j ≠ 0 ∧ ∀ i ∈ s, c i / c j ∈ O := by
  obtain ⟨j, hj, h⟩ := s.exists_max_image (O.valuation ∘ c) ⟨i, hi⟩
  refine ⟨j, hj, fun h0 => hc (by simpa [h0] using h i hi), fun i hi => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (h i hi) zero_le

theorem linearIndependent_pow_of_transcendental (hx : Transcendental k x) :
    LinearIndependent k fun n : ℕ => x ^ n := by
  simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))

theorem linearIndependent_adjoin_of_pow_mul {e : ι → F}
    (h : LinearIndependent k fun i : ℕ × ι => x ^ i.1 * e i.2) : LinearIndependent k⟮x⟯ e := by
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}), linearIndependent_iff']
  intro s c hc i hi
  choose p hp using fun i => Algebra.adjoin_mem_exists_aeval k x (c i).2
  set n := s.sup (fun i => (p i).natDegree) + 1
  have hn (i) (hi : i ∈ s) : (c i).1 = ∑ m ∈ .range n, (p i).coeff m • x ^ m := (hp i).symm.trans
    (Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (s.le_sup (f := fun i => (p i).natDegree) hi)) x)
  have := linearIndependent_iff'.1 h (.range n ×ˢ s) (fun i => (p i.2).coeff i.1) (by
    rw [Finset.sum_product_right, ← hc]
    exact Finset.sum_congr rfl fun i hi => by simp [Subalgebra.smul_def, hn i hi, Finset.sum_mul])
  exact Subtype.ext ((hn i hi).trans (Finset.sum_eq_zero fun m hm => by
    rw [this (m, i) (Finset.mk_mem_product hm hi), zero_smul]))

theorem exists_smul_derivation_eq_zero [CharZero k] [IsFunctionField k F] {R B M : Type} [CommRing R]
    [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M] [Module R M] (δ : Derivation R B M)
    (j : B →+* F) (c : k →+* B) (hj : ∀ a, j (c a) = algebraMap k F a) (hc : ∀ a, δ (c a) = 0)
    (hker : ∀ b, j b = 0 → δ b = 0) {x : B} (hx : Transcendental k (j x)) (hδ : δ x = 0) (b : B) :
    ∃ s, j s ≠ 0 ∧ s • δ b = 0 := by
  have chain {S : Type} [CommRing S] (φ : S →+* B) (hφ : ∀ a, δ (φ a) = 0) (b) (p : S[X]) :
      δ (p.eval₂ φ b) = p.derivative.eval₂ φ b • δ b := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n a => simp [Polynomial.derivative_monomial, hφ, mul_smul, Nat.cast_smul_eq_nsmul]
  let e := Polynomial.algEquivOfTranscendental k (j x) hx
  let φ := (Polynomial.eval₂RingHom c x).comp e.symm.toRingEquiv.toRingHom
  have hφ : j.comp φ = algebraMap _ F := RingHom.ext <| e.surjective.forall.2 fun p => by
    change j ((e.symm (e p)).eval₂ c x) = _
    rw [e.symm_apply_apply, Polynomial.hom_eval₂, show j.comp c = algebraMap k F from RingHom.ext hj]
    simp [e, ← Polynomial.aeval_def]
  have := IsFunctionField.finiteDimensional_adjoin hx
  have : CharZero (Algebra.adjoin k {j x}) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨p, hp, hb⟩ : IsAlgebraic (Algebra.adjoin k {j x}) (j b) :=
    (IsFractionRing.isAlgebraic_iff _ k⟮j x⟯ F).2 (.of_finite _ _)
  have hev (p : Polynomial _) : j (p.eval₂ φ b) = p.aeval (j b) := by rw [Polynomial.hom_eval₂, hφ]; rfl
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih
  have hpos := (Polynomial.natDegree_pos_of_aeval_root hp hb fun _ h => Subtype.ext h).ne'
  by_cases h : p.derivative.aeval (j b) = 0
  · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hpos) _ (by simpa using hpos) h rfl
  · refine ⟨_, (hev _).trans_ne h, ?_⟩
    rw [← chain φ fun a => (chain c hc x _).trans (by rw [hδ, smul_zero]), hker _ ((hev _).trans hb)]

end algebra

variable {L : Type} [Field L] [Algebra Qbar L]

structure ConstantReduction (w : Point L) (F F₀ : Type) [Field F] [Algebra L F] [Field F₀]
    [Algebra Qbar F₀] where
  graph : Subring (F × F₀)
  eq_zero : ∀ f₀, (0, f₀) ∈ graph → f₀ = 0
  total : ∀ f, (∃ f₀, (f, f₀) ∈ graph) ∨ (f⁻¹, 0) ∈ graph
  const : ∀ a ∈ w.ring, (algebraMap L F a, algebraMap Qbar F₀ (w a)) ∈ graph

namespace ConstantReduction
variable {w : Point L} {F F₀ ι : Type} [Field F] [Algebra L F] [Field F₀] [Algebra Qbar F₀]
  (r : ConstantReduction w F F₀) {f h x : F} {f₀ h₀ x₀ : F₀} {u : ι → F} {u₀ : ι → F₀}

def Maps (f : F) (f₀ : F₀) : Prop := (f, f₀) ∈ r.graph

def ring : ValuationSubring F where
  carrier := {f | ∃ f₀, r.Maps f f₀}
  mul_mem' | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, r.graph.mul_mem h h'⟩
  add_mem' | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, r.graph.add_mem h h'⟩
  neg_mem' | ⟨_, h⟩ => ⟨_, r.graph.neg_mem h⟩
  one_mem' := ⟨1, r.graph.one_mem⟩
  zero_mem' := ⟨0, r.graph.zero_mem⟩
  mem_or_inv_mem' f := (r.total f).imp id fun h => ⟨0, h⟩

def value (f : F) : F₀ := Classical.epsilon (r.Maps f)

instance instCoeFunForall : CoeFun (ConstantReduction w F F₀) fun _ => F → F₀ := ⟨value⟩

theorem maps (hf : f ∈ r.ring) : r.Maps f (r f) := Classical.epsilon_spec hf

theorem maps_zero : r.Maps 0 0 := r.graph.zero_mem

theorem maps_one : r.Maps 1 1 := r.graph.one_mem

theorem maps_const {a : L} (ha : a ∈ w.ring) : r.Maps (algebraMap L F a) (algebraMap Qbar F₀ (w a)) :=
  r.const a ha

theorem maps_algebraMap (c : Qbar) : r.Maps (algebraMap L F (algebraMap Qbar L c)) (algebraMap Qbar F₀ c) := by
  simpa using r.maps_const (w.algebraMap_mem c)

theorem maps_sum {s : Finset ι} (h : ∀ i ∈ s, r.Maps (u i) (u₀ i)) : r.Maps (∑ i ∈ s, u i) (∑ i ∈ s, u₀ i) := by
  rw [Maps, prod_mk_sum]; exact sum_mem h

namespace Maps
variable {r} (hf : r.Maps f f₀) (hh : r.Maps h h₀)
include hf

theorem mem : f ∈ r.ring := ⟨_, hf⟩

include hh in
theorem add : r.Maps (f + h) (f₀ + h₀) := r.graph.add_mem hf hh

include hh in
theorem sub : r.Maps (f - h) (f₀ - h₀) := r.graph.sub_mem hf hh

include hh in
theorem mul : r.Maps (f * h) (f₀ * h₀) := r.graph.mul_mem hf hh

theorem neg : r.Maps (-f) (-f₀) := r.graph.neg_mem hf

theorem pow (n : ℕ) : r.Maps (f ^ n) (f₀ ^ n) := r.graph.pow_mem hf n

theorem smul {a : L} (ha : a ∈ w.ring) : r.Maps (a • f) (w a • f₀) := by
  simpa only [Algebra.smul_def] using (r.maps_const ha).mul hf

theorem unique (hh : r.Maps f h₀) : f₀ = h₀ := sub_eq_zero.1 (r.eq_zero _ (sub_self f ▸ hf.sub hh))

theorem eq : r f = f₀ := (r.maps hf.mem).unique hf

theorem ne_zero (h0 : f₀ ≠ 0) : f ≠ 0 := fun h => h0 (r.eq_zero _ (h ▸ hf))

theorem mul_eq_one (h0 : f ≠ 0) (hh : r.Maps f⁻¹ h₀) : f₀ * h₀ = 1 :=
  (mul_inv_cancel₀ h0 ▸ hf.mul hh).unique r.maps_one

theorem inv (h0 : f₀ ≠ 0) : r.Maps f⁻¹ f₀⁻¹ := by
  obtain ⟨a, h⟩ | h := r.total f⁻¹
  · rwa [inv_eq_of_mul_eq_one_right (hf.mul_eq_one (hf.ne_zero h0) h)]
  · exact (h0 (hf.unique (inv_inv f ▸ h))).elim

include hh in
theorem div (h0 : h₀ ≠ 0) : r.Maps (f / h) (f₀ / h₀) := by
  simpa only [div_eq_mul_inv] using hf.mul (hh.inv h0)

theorem valuation_eq_one (h0 : f₀ ≠ 0) : r.ring.valuation f = 1 :=
  (r.ring.valuation_eq_one_iff ⟨f, hf.mem⟩).1 <| .of_mul_eq_one ⟨_, (hf.inv h0).mem⟩ <|
    Subtype.ext (mul_inv_cancel₀ (hf.ne_zero h0))

end Maps

def reduce : r.ring →+* F₀ where
  toFun f := r f
  map_one' := r.maps_one.eq
  map_zero' := r.maps_zero.eq
  map_mul' f h := ((r.maps f.2).mul (r.maps h.2)).eq
  map_add' f h := ((r.maps f.2).add (r.maps h.2)).eq

theorem mem_of_algebraMap_mem {a : L} (ha : algebraMap L F a ∈ r.ring) : a ∈ w.ring := by
  by_contra h
  have h0 : a ≠ 0 := fun e => h (e ▸ zero_mem _)
  have := r.maps_const ((w.ring.mem_or_inv_mem a).resolve_left h)
  rw [map_inv₀] at this
  simpa [w.value_of_notMem h] using (r.maps ha).mul_eq_one ((map_ne_zero _).2 h0) this

variable {r}

theorem exists_maps_inv_smul (hu : ∀ i, r.Maps (u i) (u₀ i)) (h : LinearIndependent Qbar u₀) {s : Finset ι}
    {c : ι → L} {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) :
    ∃ a ≠ 0, c i / a ∈ w.ring ∧ ∃ f₀ ≠ 0, r.Maps (a⁻¹ • ∑ i ∈ s, c i • u i) f₀ := by
  obtain ⟨j, hj, h0, hm⟩ := exists_forall_div_mem w.ring hi hc
  refine ⟨c j, h0, hm i hi, ∑ i ∈ s, w (c i / c j) • u₀ i, fun e => ?_, ?_⟩
  · simpa [h0] using linearIndependent_iff'.1 h _ _ e j hj
  · simpa only [Finset.smul_sum, smul_smul, inv_mul_eq_div] using r.maps_sum fun i hi => (hu i).smul (hm i hi)

theorem linearIndependent (hu : ∀ i, r.Maps (u i) (u₀ i)) (h : LinearIndependent Qbar u₀) :
    LinearIndependent L u := linearIndependent_iff'.2 fun s c e i hi => by_contra fun hc => by
  obtain ⟨a, -, -, f₀, h0, hf⟩ := exists_maps_inv_smul hu h hi hc
  exact hf.ne_zero h0 (by rw [e, smul_zero])

theorem mem_of_sum_mem [Fintype ι] (hu : ∀ i, r.Maps (u i) (u₀ i)) (h : LinearIndependent Qbar u₀) {c : ι → L}
    (hs : ∑ i, c i • u i ∈ r.ring) (i) : c i ∈ w.ring := by
  by_cases hc : c i = 0
  · exact hc ▸ zero_mem _
  obtain ⟨a, ha, hi, f₀, h0, hf⟩ := exists_maps_inv_smul hu h (Finset.mem_univ i) hc
  refine div_mul_cancel₀ (c i) ha ▸ mul_mem hi (r.mem_of_algebraMap_mem ?_)
  have := ((r.maps hs).div hf h0).mem
  rwa [Algebra.smul_def, div_mul_cancel_right₀ (right_ne_zero_of_smul (hf.ne_zero h0)), map_inv₀, inv_inv] at this

theorem Maps.transcendental [IsAlgClosed L] (hx : r.Maps x x₀) (h : Transcendental Qbar x₀) :
    Transcendental L x := transcendental_iff_notMem_range.2 <| by
  rintro ⟨a, rfl⟩
  exact transcendental_iff_notMem_range.1 h ⟨_, (r.maps_const (r.mem_of_algebraMap_mem hx.mem)).unique hx⟩

theorem Maps.isGauss (hx : r.Maps x x₀) (h : Transcendental Qbar x₀) :
    StableReduction.IsGauss L r.ring.valuation x := fun a => by
  have h0 (c) : x₀ ≠ algebraMap Qbar F₀ c := fun e => h (e ▸ isAlgebraic_algebraMap c)
  obtain ha | ha := le_or_gt (r.ring.valuation (algebraMap L F a)) 1
  · rw [max_eq_left ha]
    exact (hx.sub (r.maps_const (r.mem_of_algebraMap_mem (r.ring.mem_of_valuation_le_one _ ha)))).valuation_eq_one
      (sub_ne_zero.2 (h0 _))
  · rw [max_eq_right ha.le]
    exact Valuation.map_sub_eq_of_lt_right _ (((r.ring.valuation_le_one_iff _).2 hx.mem).trans_lt ha)

variable [IsAlgClosed L] [IsFunctionField L F] [IsFunctionField Qbar F₀]

theorem Maps.finrank_le (hx : r.Maps x x₀) (h : Transcendental Qbar x₀) (hr : ∀ f₀, ∃ f, r.Maps f f₀) :
    finrank Qbar⟮x₀⟯ F₀ ≤ finrank L⟮x⟯ F := by
  have := IsFunctionField.finiteDimensional_adjoin h
  have := IsFunctionField.finiteDimensional_adjoin (hx.transcendental h)
  let b := finBasis Qbar⟮x₀⟯ F₀
  choose e he using fun i => hr (b i)
  have hb := linearIndependent_smul (linearIndependent_pow_of_transcendental (k := Qbar)
    (x := IntermediateField.AdjoinSimple.gen Qbar x₀) fun h' => h h'.algebraMap) b.linearIndependent
  simpa using (linearIndependent_adjoin_of_pow_mul
    (linearIndependent (fun i : ℕ × _ => (hx.pow i.1).mul (he i.2)) hb)).fintype_card_le_finrank

theorem Maps.derivative [CharZero L] (hf : r.Maps f f₀) (hx : r.Maps x x₀) (h : Transcendental Qbar x₀) :
    r.Maps (derivative L x f) (derivative Qbar x₀ f₀) := by
  have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  have hle (f : F) : ∃ a : r.ring, a * f = Rigidity.derivative L x f := (r.ring.valuation_le_iff _ _).1 <|
    (hx.isGauss h).derivative_le (fun m hm => Maps.valuation_eq_one (f₀ := (m : F₀)) (natCast_mem r.graph m)
      (Nat.cast_ne_zero.2 hm)) f
  have hD (f : r.ring) := r.maps (f := Rigidity.derivative L x f) (let ⟨a, e⟩ := hle f; e ▸ mul_mem a.2 f.2)
  let _ := r.reduce.toAlgebra
  let δ : Derivation ℤ r.ring F₀ := .mk' (AddMonoidHom.mk'
    (fun f : r.ring => r (Rigidity.derivative L x f) - Rigidity.derivative Qbar x₀ (r.reduce f)) fun a b => by
      simp only [AddMemClass.coe_add, map_add, ((hD a).add (hD b)).eq]; ring).toIntLinearMap fun a b => by
    change r (Rigidity.derivative L x (a.1 * b.1)) - Rigidity.derivative Qbar x₀ (r.reduce (a * b)) =
      r a * (_ - _) + r b * (_ - _)
    rw [map_mul r.reduce]
    simp only [Derivation.leibniz, smul_eq_mul,
      (((r.maps a.2).mul (hD b)).add ((r.maps b.2).mul (hD a))).eq, show ∀ a, r.reduce a = r a from fun _ => rfl]
    ring
  have hδ (f : r.ring) : δ f = r (Rigidity.derivative L x f) - Rigidity.derivative Qbar x₀ (r f) := rfl
  obtain ⟨s, hs, e⟩ := exists_smul_derivation_eq_zero δ r.reduce
    (((algebraMap L F).comp (algebraMap Qbar L)).codRestrict r.ring fun c => (r.maps_algebraMap c).mem)
    (fun c => (r.maps_algebraMap c).eq) (fun c => by simp [hδ, (r.maps_algebraMap c).eq, r.maps_zero.eq])
    (fun b (hb : r b = 0) => by
      obtain ⟨a, e⟩ := hle b
      simp [hδ, ← e, ((r.maps a.2).mul (r.maps b.2)).eq, hb])
    (x := ⟨x, hx.mem⟩) (show Transcendental Qbar (r x) by rwa [hx.eq])
    (by simp [hδ, hx.eq, derivative_self h, derivative_self (hx.transcendental h), r.maps_one.eq]) ⟨f, hf.mem⟩
  rw [← hf.eq, ← sub_eq_zero.1 ((hδ _).symm.trans ((mul_eq_zero.1 e).resolve_left hs))]
  exact hD ⟨f, hf.mem⟩

end ConstantReduction
end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
