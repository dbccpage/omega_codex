import Gln.GaussianModel.FiniteCovers.Companions.Representations.UnitaryCharacters
import Gln.GaussianModel.FiniteCovers.Companions.Representations.InducedTrace

noncomputable section
namespace FiniteCoverTheory.Converse.Sides
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter Topology Module
open scoped ComplexConjugate

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) {w w' : ℕ} {u v : GalQ → ℂ} {φ ψ : Z → ℂ}

attribute [-simp] Ground.tower_toFrobenius

def emb : ℚ_[2] →+* ℂ := Classical.ofNonempty

variable (Z) in
def colours : Subsemiring (Z → ℂ) where
  carrier := {φ | ∃ d, Automorphic.IsChar d φ ∧ ∀ t, φ (Z.real t) = d}
  zero_mem' := ⟨0, (Automorphic.isChar_const 0).of_eq rfl (by simp), by simp⟩
  one_mem' := ⟨1, Automorphic.isChar_one, by simp⟩
  add_mem' := fun ⟨_, h, e⟩ ⟨_, k, e'⟩ => ⟨_, h.add k, by simp [e, e']⟩
  mul_mem' := fun ⟨_, h, e⟩ ⟨_, k, e'⟩ => ⟨_, h.mul k, by simp [e, e']⟩

theorem trace_mem_colours {d} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (h : ∀ t, (π (Z.real t)).1.trace = d) :
    (fun z => (π z).1.trace) ∈ colours Z := ⟨d, ⟨matrices π, continuous_subtype_val.comp π.continuous, fun z => (π z).2, fun _ => rfl⟩, h⟩

theorem exists_unitary : φ ∈ colours Z →
    ∃ (d : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), (∀ t, π (Z.real t) = 1) ∧ φ = fun z => (π z).1.trace :=
  fun ⟨d, ⟨ρ, c, m, e⟩, r⟩ =>
    ⟨d, ⟨ρ.codRestrict _ m, c.subtype_mk _⟩, fun t => Join.eq_one_of_trace ((e _).trans (r t)), funext fun z => (e z).symm⟩

theorem isChar_of_mem : φ ∈ colours Z → IsChar ⊤ φ := fun ⟨_, ⟨ρ, _, _, e⟩, _⟩ => isChar_of (ρ ·.1) (by simp) (by simp) (by simp) fun _ => e _

theorem periodic_of_mem (h : φ ∈ colours Z) : φ ∈ periodic Z :=
  FrobeniusIntegralMatrices.Reps.periodic_of_isChar (isChar_of_mem h) (let ⟨_, c, _⟩ := h; ⟨c.continuous, _, c.norm_le⟩)

def scale (w : ℕ) : Z →* ℂ := ⟨⟨fun z => size w z, by simp [size]⟩, by simp [size_mul]⟩

theorem scale_apply (z : Z) : scale w z = size w z := rfl

theorem scale_add (z : Z) : scale (w + w') z = scale w z * scale w' z := by simp [scale_apply, size, add_mul, add_div, Complex.exp_add]

theorem scale_sq {p : Nat.Primes} {z : Z} (h : Z.pos z = Real.log p) : scale w z ^ 2 = p ^ w := by
  rw [scale_apply, size, ← Complex.ofReal_pow, sq, ← Real.exp_add, add_halves, Int.cast_natCast, Real.exp_nat_mul, h, Real.exp_log (mod_cast p.2.pos)]; simp

theorem exists_rep (h : φ ∈ colours Z) (w : ℕ) : ∃ R : Rep Z, R.a = w ∧ R.tr = ⇑(scale w) * φ := by
  obtain ⟨d, π, real, rfl⟩ := exists_unitary h
  exact ⟨⟨⊤, d, π.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩, fun t _ => real t, w⟩, rfl, funext fun z => Join.tr_of_mem _ (OpenSubgroup.mem_top z)⟩

structure IsPair (w : ℕ) (u : GalQ → ℂ) (φ : Z → ℂ) : Prop where
  system : IsSystem emb ⊤ u
  weight : OfWeight u w
  colour : φ ∈ colours Z
  agrees : Matches S.T w u φ

inductive Twin : (GalQ → ℂ) × (Z → ℂ) → Prop
  | mk {u ψ : _} {w : ℕ} : IsMotive emb ⊤ u → OfWeight u w → ψ ∈ colours Z → IsIrr ⊤ ψ → Matches S.T w u ψ → Twin (u, ⇑(scale w) * ψ)

def sums : AddSubmonoid ((GalQ → ℂ) × (Z → ℂ)) := .closure {x | Twin S x}

theorem exists_side (s : Multiset (GalQ → ℂ)) (h : ∀ u ∈ s, IsMotive emb ⊤ u ∧ OfWeight u w) :
    ∃ φ ∈ colours Z, Matches S.T w s.sum φ ∧ (s.sum, ⇑(scale w) * φ) ∈ sums S := by
  obtain ⟨i, _, _⟩ := S.ground.sections
  have := i.facts
  induction s using Multiset.induction with
  | empty => exact ⟨0, zero_mem _, .zero, by rw [mul_zero]; exact zero_mem _⟩
  | cons u s ih =>
    obtain ⟨⟨mot, wt⟩, h⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨φ, c, agree, m⟩ := ih h
    obtain ⟨ψ, p⟩ := exists_isPartner S.T mot wt
    have k : ψ ∈ colours Z := by
      obtain ⟨d, π, -, e⟩ := p.unitary
      replace e (z) : ψ z = (π ⟨z, trivial⟩).1.trace := e ▸ char_of_mem _ _
      rw [funext e]
      refine trace_mem_colours (π.comp ⟨(MonoidHom.id Z).codRestrict _ fun _ => trivial, continuous_id.subtype_mk _⟩) fun t => (e _).symm.trans ?_
      exact (congrArg ψ (mul_one _).symm).trans ((p.real_mul t 1).trans ((e 1).trans (show (π 1).1.trace = _ by simp)))
    refine ⟨ψ + φ, add_mem k c, by simpa using p.agrees.add agree, ?_⟩
    rw [Multiset.sum_cons, mul_add]
    exact add_mem (AddSubmonoid.subset_closure (Twin.mk mot wt k p.unitary.isIrr p.agrees)) m

variable {S}

theorem Twin.eq_iff {x y} (h : Twin S x) (k : Twin S y) : x.1 = y.1 ↔ x.2 = y.2 := by
  obtain @⟨u, φ, w, mot, wt, c, -, agree⟩ := h
  obtain @⟨v, ψ, w', mot', wt', c', -, agree'⟩ := k
  refine ⟨fun (e : u = v) => ?_, fun e => agree.inj (agree'.mono fun z h j => (h j).trans (congrFun e _).symm) mot.mem_adic mot'.mem_adic⟩
  subst e
  obtain rfl : w = w' := mod_cast wt.unique wt' mot.isIrr
  rw [agree.unique agree' (periodic_of_mem c) (periodic_of_mem c')]

theorem Twin.isIrr {x} : Twin S x → IsIrr ⊤ x.1 ∧ IsIrr ⊤ x.2 | .mk mot _ _ irr _ => ⟨mot.isIrr, irr.twist _⟩

theorem Twin.dim_eq {x} : Twin S x → dim x.1 = dim x.2 | .mk _ _ _ _ agree => agree.dim_eq.trans (by simp [dim])

open Classical in
theorem finrank_sum {X G : Type} [Group G] (s : Multiset X) (f : X → G → ℂ) (irr : ∀ x ∈ s, IsIrr ⊤ (f x)) (inj : Set.InjOn f {x | x ∈ s}) :
    finrank ℂ (translates ⊤ (s.map f).sum) = ∑ x ∈ s.toFinset, dim (f x) ^ 2 := by
  rw [(Characters.finrank_translates (.multiset_sum (Multiset.forall_mem_map_iff.2 fun x m => (irr x m).isChar)) le_rfl (by simp)).2,
    parts, Characters.pieces_sum (Multiset.forall_mem_map_iff.2 irr), Multiset.toFinset_map, Finset.sum_image (by simpa [Set.InjOn] using inj)]
  simp

theorem finrank_eq {x} (mem : x ∈ sums S) : finrank ℂ (translates ⊤ x.1) = finrank ℂ (translates ⊤ x.2) := by
  obtain ⟨s, h : ∀ x ∈ s, Twin S x, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure mem
  rw [Multiset.fst_sum, Multiset.snd_sum,
    finrank_sum s _ (fun x m => (h x m).isIrr.1) fun x m y n e => Prod.ext e (((h x m).eq_iff (h y n)).1 e),
    finrank_sum s _ (fun x m => (h x m).isIrr.2) fun x m y n e => Prod.ext (((h x m).eq_iff (h y n)).2 e) e]
  exact Finset.sum_congr rfl fun x m => by rw [(h x (by simpa using m)).dim_eq]

namespace IsPair

theorem zero : IsPair S w 0 0 := ⟨Operations.zero isOpen_univ, .zero, zero_mem _, .zero⟩

theorem add (h : IsPair S w u φ) (k : IsPair S w v ψ) : IsPair S w (u + v) (φ + ψ) := ⟨h.1.add k.1, h.2.add k.2, add_mem h.3 k.3, h.4.add k.4⟩

theorem mul (h : IsPair S w u φ) (k : IsPair S w' v ψ) : IsPair S (w + w') (u * v) (φ * ψ) := by
  refine ⟨h.1.mul k.1, Nat.cast_add (R := ℤ) w w' ▸ h.2.mul k.2, mul_mem h.3 k.3, ?_⟩
  filter_upwards [h.4, k.4] with z h k j
  simp only [Pi.mul_apply, h, k, ← scale_apply, scale_add]; ring

theorem odd : ∀ᶠ p : Nat.Primes in cofinite, p.1 ≠ 2 := Nat.Primes.coe_nat_injective.tendsto_cofinite (eventually_cofinite_ne 2)

variable (S) in
theorem tate (n : ℕ) : IsPair S (2 * n) (cycloPow emb n) 1 := by
  refine ⟨by simpa using (Operations.one (ι := emb)).twist n, .cycloPow emb n, one_mem _, eventually_frobs.2 <| odd.mono fun p o z c j => ?_⟩
  rw [← scale_apply, map_pow, map_pow, map_pow, two_mul, scale_add, ← sq, scale_sq (pos_of_inClass c)]
  simp [Operations.cyclo_frob p.2 o (isFrobMod_of_inClass c)]

variable (h : IsPair S w u φ)
include h

theorem mem_sums : (u, ⇑(scale w) * φ) ∈ sums S := by
  obtain ⟨ψ, c, agree, m⟩ := exists_side S (pieces ⊤ u) fun _ m => ⟨⟨u, h.1, m⟩, h.2.of_mem h.1.isChar m⟩
  rw [h.1.isChar.sum_pieces] at agree m
  rwa [h.4.unique agree (periodic_of_mem h.3) (periodic_of_mem c)]

theorem int : ∀ᶠ p in cofinite, ∀ θ, S.T.InClass p θ → ∃ k : ℤ, u (S.T.galois θ) = k ∧ scale w θ * φ θ = k ∧
    p ^ w * u (S.T.galois θ)⁻¹ = k ∧ p ^ w * (scale w θ⁻¹ * φ θ⁻¹) = k := by
  obtain ⟨i, _, _⟩ := S.ground.sections
  obtain ⟨V, rfl⟩ := h.1.exists_rational
  obtain ⟨d, char, -⟩ := h.3
  filter_upwards [eventually_frobs.1 h.4, Nat.Primes.coe_nat_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ Links.eventually_good (S := V))]
    with p agree good θ c
  replace good : V.Good p := good p.2
  have frob := isFrobMod_of_inClass c
  obtain ⟨k, e, -⟩ := i.facts.f_pow good frob 1
  replace e : V.char emb (S.T.galois θ) = k := by simpa [System.char] using congrArg emb e
  replace agree : scale w θ * φ θ = k := by simpa [e, scale_apply] using (agree θ c 1).symm
  refine ⟨k, e, agree, ?_, ?_⟩
  · rw [← map_intCast (starRingEnd ℂ), ← e, ← (V.isChar emb).sum_parts]
    simp only [Finset.sum_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v m => ?_
    rw [mem_parts] at m
    simp [PureSystem.conj_eq m (h.2.of_mem (V.isChar emb) m) (good.frobPow frob), Operations.cyclo_frob p.2 good.ne frob, dual]; ring
  · rw [← map_intCast (starRingEnd ℂ), ← agree, ← scale_sq (pos_of_inClass c), char.map_inv, ← mul_assoc, ← map_pow, ← map_mul]
    simp [sq, scale_apply]

theorem real (z) : (scale w z * φ z).re = scale w z * φ z := by
  obtain ⟨l, le, _, -, t⟩ := exists_approach S.T z
  have : (φ z).im = 0 := (isClosed_eq Complex.continuous_im continuous_const).mem_of_tendsto (t φ (periodic_of_mem h.3)) <| le <|
    eventually_frobs.2 <| h.int.mono fun p k θ c => let ⟨_, _, e, _⟩ := k θ c; by simpa [scale_apply] using congrArg Complex.im e
  simp [Complex.ext_iff, scale_apply, this]

end IsPair

variable (S) in
theorem exists_pair {χ} (c : IsChar ⊤ φ) (per : φ ∈ periodic Z) (mot : χ ∈ FrobeniusIntegralMatrices.motives emb)
    (h : ∀ᶠ z in cofiniteFrobeniusFilter S.T, scale w z * φ z = χ (S.T.galois z)) : ∃ u, ∃ ψ ∈ colours Z, IsPair S w u (φ + ψ) := by
  rw [← c.sum_pieces]
  refine Multiset.sum_induction (fun φ => ∃ u, ∃ ψ ∈ colours Z, IsPair S w u (φ + ψ)) _
    (fun _ _ ⟨_, _, m, h⟩ ⟨_, _, n, k⟩ => ⟨_, _, add_mem m n, by rw [add_add_add_comm]; exact h.add k⟩) ⟨0, 0, zero_mem _, by simpa using .zero⟩ fun x m => ?_
  have key := FrobeniusIntegralMatrices.Reps.exists_motive (S := S) (k := ⊥) (a := w) (φ := φ) (ψ := x) (ι := emb) (χ := χ)
  rw [IntermediateField.fixingSubgroup_bot] at key
  obtain ⟨u, ⟨f, sys, i⟩, wt, agree⟩ := key c per mot (h.mono fun _ e _ => e) m
  obtain ⟨-, _, _⟩ := S.ground.sections
  have part := PureMotives.isSystem_part sys w
  obtain ⟨s, e⟩ := Multiset.exists_cons_of_mem (show u ∈ pieces ⊤ (weightPart ⊤ f w) by simp [pieces_weightPart, i, wt])
  have all (v) (m : v ∈ u ::ₘ s) : IsMotive emb ⊤ v ∧ OfWeight v w := ⟨⟨_, part, e ▸ m⟩, ofWeight_weightPart.of_mem part.isChar (e ▸ m)⟩
  obtain ⟨ψ, k, rest, -⟩ := exists_side S s (Multiset.forall_mem_cons.1 all).2
  obtain ⟨y, k', first, -⟩ := exists_side S {u} (by simpa using (Multiset.forall_mem_cons.1 all).1)
  obtain rfl := agree.unique (by simpa using first) (translates_le_periodic per (c.mem_translates m)) (periodic_of_mem k')
  exact ⟨_, ψ, k, part, ofWeight_weightPart, add_mem k' k, by rw [← part.isChar.sum_pieces, e]; simpa using agree.add rest⟩

end FiniteCoverTheory.Converse.Sides
