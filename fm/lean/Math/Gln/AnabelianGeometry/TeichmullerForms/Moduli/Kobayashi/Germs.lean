import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Brody
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Equations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Series Polynomial Covers

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {A : Type} [CommRing A] (W : Cover G n A)

def functions : Subalgebra A (Series G n A) := W.fractions ⊓ FixedPoints.subalgebra A (Series G n A) G

def abscissa : functions W := ⟨coord, ⟨1, monic_one, by simpa using W.coord_mem⟩, smul_coord⟩

omit [Fintype G] in
@[simp] theorem coe_abscissa : (abscissa W).1 = coord := rfl

omit [Fintype G] in
@[simp] theorem coe_aeval_abscissa (p : A[X]) : (aeval (abscissa W) p).1 = poly p :=
  (aeval_algHom_apply (functions W).val _ p).symm

omit [Fintype G] in
theorem isUnit_aeval_abscissa {p : A[X]} (hp : p.Monic) : IsUnit (aeval (abscissa W) p) := by
  have hu := isUnit_poly (G := G) (n := n) hp
  obtain ⟨f, hf⟩ := hu.exists_right_inv
  refine .of_mul_eq_one ⟨f, ⟨p, hp, hf ▸ one_mem _⟩, fun γ => hu.mul_left_cancel ?_⟩ (Subtype.ext (by simpa))
  simpa [smul_poly, ← hf] using (congrArg (γ • ·) hf).trans (smul_one γ)

variable {W} {Δ : A[X]} {Λ : Type} [Field Λ] {D : Λ →+ Λ} {B : Subring Λ} {ψ : functions W →+* Λ}
  {r : functions W} {m : ℕ}

theorem exists_pow_eq_sum (ψ : functions W →+* Λ) (hr : r.1 ∈ W.ring) {N : ℕ} (hN : r.1 ∈ degreeLE G n A N) :
    ∃ (m : ℕ) (b : Fin m → A[X]), (∀ k, (b k).natDegree ≤ N * (m - k)) ∧
      ψ r ^ m = ∑ k, ψ (aeval (abscissa W) (b k)) * ψ r ^ k.1 := by
  have := ψ.domain_nontrivial
  obtain ⟨p, hp, hd, e⟩ := exists_equation W (Nat.pos_of_ne_zero fun h =>
    zero_ne_one (α := functions W) (Subtype.ext (ext_sheet fun i => (h ▸ i.2).elim0))) hr hN
  refine ⟨p.natDegree, fun k => -p.coeff k, fun k => by simpa using hd k, ?_⟩
  simp only [← map_pow, ← map_mul ψ, ← map_sum]
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_range] at e
  exact congrArg ψ (Subtype.ext (by simpa [hp] using eq_neg_of_add_eq_zero_right e))

theorem poly_pow_mul_mem [Algebra ℚ A] (h : W.IsAdmissible Δ) {f : Series G n A} (hf : f ∈ W.dualizing ^ (2 * m)) :
    poly Δ ^ m * f ∈ W.ring := by
  rw [pow_mul] at hf
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap => simp
  | add _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | mem_mul q hq _ _ _ ih => rw [pow_succ', mul_mul_mul_comm]; exact mul_mem (h.poly_mul_mem hq) ih

theorem IsGermRing.mem_of_pow (H : IsGermRing D B) {a : Λ} (h : a ^ (m + 1) ∈ B) : a ∈ B :=
  H.mem_of_root (m := m + 1) (Fin.cons (a ^ (m + 1)) 0) (Fin.cases h fun _ => zero_mem _) (by simp [Fin.sum_univ_succ])

theorem IsGermRing.map_one (H : IsGermRing D B) : D 1 = 0 := by simpa using H.leibniz 1 1

variable (D B ψ) in
structure IsVertical : Prop extends IsGermRing D B where
  const_mem : ∀ a, ψ (algebraMap A _ a) ∈ B
  map_const : ∀ a, D (ψ (algebraMap A _ a)) = 0

namespace IsVertical
variable (H : IsVertical D B ψ)
include H

omit [Fintype G] in
theorem map_aeval (r : functions W) (p : A[X]) : D (ψ (aeval r p)) = ψ (aeval r p.derivative) * D (ψ r) := by
  induction p using Polynomial.induction_on with
  | C a => simp [H.map_const]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ k = p at *
    simp [H.leibniz, ih]; ring

omit [Fintype G] in
theorem aeval_mem (hr : ψ r ∈ B) (p : A[X]) : ψ (aeval r p) ∈ B := by
  simp only [aeval_eq_sum_range, map_sum, Algebra.smul_def, map_mul, map_pow]
  exact sum_mem fun _ _ => mul_mem (H.const_mem _) (pow_mem hr _)

theorem mem_of_mem_ring (hx : ψ (abscissa W) ∈ B) (hr : r.1 ∈ W.ring) : ψ r ∈ B := by
  obtain ⟨m, b, -, e⟩ := exists_pow_eq_sum ψ hr (exists_mem_degreeLE r.1).choose_spec
  exact H.mem_of_root _ (fun k => H.aeval_mem hx _) e

theorem mem_of_mem_degreeLE (hx : ψ (abscissa W) ∉ B) (hy : (ψ (abscissa W))⁻¹ ∈ B)
    (hr : r.1 ∈ degreeLE G n A (-2 * m)) : ψ r * D (ψ (abscissa W)) ^ m ∈ B := by
  set x := ψ (abscissa W) with ex
  have h0 : x ≠ 0 := fun e => hx (e ▸ zero_mem _)
  have h1 {p : A[X]} {N : ℕ} (h : p.natDegree ≤ N) : ψ (aeval (abscissa W) p) * x⁻¹ ^ N ∈ B := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h), map_sum, Finset.sum_mul]
    refine sum_mem fun k hk => ?_
    convert mul_mem (H.const_mem (p.coeff k)) (pow_mem hy (N - k)) using 1
    rw [inv_pow_sub₀ h0 (Finset.mem_range_succ_iff.1 hk), Algebra.smul_def, map_mul, map_pow]; ring
  have h2 (r : functions W) (hr : r.1 ∈ degreeLE G n A 0) : ψ r ∈ B := by
    obtain ⟨p, hp, h⟩ := r.2.1
    obtain ⟨d, b, hb, e⟩ := exists_pow_eq_sum ψ (r := aeval (abscissa W) p * r) (N := p.natDegree) (by simpa using h)
      (by simpa using mul_mem_degreeLE (poly_mem_degreeLE p) hr)
    have h3 : ψ (aeval (abscissa W) p * r) * x⁻¹ ^ p.natDegree ∈ B := H.mem_of_root _ (fun k => h1 (hb k)) <| by
      rw [mul_pow, e, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [← pow_sub_mul_pow _ k.2.le]; ring
    have h4 := h1 (p := X * (p - X ^ p.natDegree)) (N := p.natDegree) <| natDegree_le_iff_coeff_eq_zero.2 <| by
      rintro (_ | k) hk
      · simp
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
      · simp [hp]
      · simp [hk.ne', coeff_eq_zero_of_natDegree_lt hk]
    have hp0 := ((isUnit_aeval_abscissa W hp).map ψ).ne_zero
    obtain ⟨h5, h6⟩ | h5 := H.isLocal (mul_mem h4 hy)
    · exact (hx (by simpa only [← div_eq_mul_inv _ (_ * x⁻¹), div_mul_cancel_left₀ (left_ne_zero_of_mul h5),
        inv_inv] using mul_mem h4 h6)).elim
    · convert mul_mem h3 h5 using 1
      simp only [map_mul, map_sub, map_pow, aeval_X, ← ex, inv_pow]
      field_simp
      simp [hp0]
  have e : D x = x ^ 2 * -D x⁻¹ := by
    have := H.leibniz x x⁻¹
    rw [mul_inv_cancel₀ h0, H.map_one] at this
    grind
  convert mul_mem (h2 (abscissa W ^ (2 * m) * r) (coord_pow_mul_mem_degreeLE.2 (by simpa using hr)))
    (pow_mem (neg_mem (H.map_mem hy)) m) using 1
  rw [e, map_mul, map_pow, mul_pow]; ring

variable [Algebra ℚ A] {β : A} (hβ : C β ∈ Ideal.span {Δ, Δ.derivative})
include hβ

theorem mem_of_mem_dualizing_pow (hW : W.IsAdmissible Δ) (hb : ∃ b ∈ B, b * ψ (algebraMap A _ β) = 1)
    (hx : ψ (abscissa W) ∈ B) (hr : r.1 ∈ W.dualizing ^ m) : ψ r * D (ψ (abscissa W)) ^ m ∈ B := by
  obtain ⟨h, hh⟩ := exists_isGenerator hW
  lift h to functions W using ⟨W.dualizing_le_fractions hh.mem, hh.invariant⟩
  have hx' := H.map_mem hx
  have h1 : ψ h * D (ψ (abscissa W)) ∈ B := by
    obtain ⟨b, hb, e⟩ := hb
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hβ
    have hy := H.mem_of_mem_ring hx (r := aeval (abscissa W) Δ * h) (by simpa using hh.poly_mul_mem hh.mem)
    have he := H.mem_of_mem_ring hx (r := aeval (abscissa W) Δ * h * h) (by simpa using hh.sq_mem)
    have hv := H.aeval_mem hx v
    refine H.mem_of_root ![_, _] (Fin.forall_fin_two.2
      ⟨mul_mem (mul_mem hb hx') (sub_mem (mul_mem (mul_mem (H.aeval_mem hx u) he) hx') (mul_mem hv (H.map_mem he))),
        mul_mem (mul_mem hb (add_mem hv hv)) (H.map_mem hy)⟩) ?_
    rw [← aeval_C (abscissa W), ← huv] at e
    simp [H.leibniz, H.map_aeval] at e ⊢
    linear_combination -(ψ h * D (ψ (abscissa W))) ^ 2 * e
  suffices ∀ f ∈ W.dualizing ^ m, ∀ w ∈ W.ring, ∃ s : functions W, s.1 = average (w * f) ∧
      ψ s * D (ψ (abscissa W)) ^ m ∈ B by
    obtain ⟨s, e, hs⟩ := this _ hr 1 (one_mem _)
    rw [one_mul, average_eq r.2.2] at e
    rwa [← Subtype.ext e]
  clear hr
  intro f hf
  induction hf using Submodule.pow_induction_on_left' with intro w hw
  | algebraMap a =>
    have := average_mem (mul_mem hw (W.ring.algebraMap_mem a))
    exact ⟨⟨_, W.dualizing_le_fractions (W.ring_le_dualizing this), average_mem_invariants _⟩, rfl,
      mul_mem (H.mem_of_mem_ring hx this) (pow_mem hx' _)⟩
  | add _ _ _ _ _ ih ih' =>
    obtain ⟨s, e, hs⟩ := ih w hw
    obtain ⟨s', e', hs'⟩ := ih' w hw
    exact ⟨s + s', by simp [e, e', mul_add], by simpa [add_mul] using add_mem hs hs'⟩
  | mem_mul q hq _ _ _ ih =>
    obtain ⟨v, hv, hv'⟩ := hh.generates _ (mul_dualizing hw hq)
    obtain ⟨s, e, hs⟩ := ih _ hv
    obtain ⟨s', e', hs'⟩ := ih _ hv'
    refine ⟨s * h + s', ?_, ?_⟩
    · push_cast
      rw [e, e', ← average_mul _ hh.invariant, ← map_add]; congr 1; ring
    · convert add_mem (mul_mem hs h1) (mul_mem hs' hx') using 1
      simp; ring

omit [Fintype G] [Algebra ℚ A] in
theorem pow_mul_mem (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) (hx : ψ (abscissa W) ∈ B)
    (h0 : D (ψ (abscissa W)) ≠ 0) {L η : Λ} (hL : D L = 0) (hη : η ∈ B)
    (e : L * ψ (aeval (abscissa W) Δ) = η * D (ψ (abscissa W)) * D (ψ (abscissa W))) (k : ℕ) :
    L ^ (k + 1) * ψ (algebraMap A _ β) ∈ B := by
  have hx' := H.map_mem hx
  have hD {k : ℕ} {a : Λ} (h : L ^ k * a ∈ B) : L ^ k * D a ∈ B := by
    have : D (L ^ k) = 0 := by clear h; induction k <;> simp [pow_succ, H.leibniz, H.map_one, *]
    simpa [H.leibniz, this] using H.map_mem h
  have e' := congrArg D e
  simp only [H.leibniz, H.map_aeval, hL] at e'
  have step {k : ℕ} (h : L ^ k * D (ψ (abscissa W)) ∈ B) {p} (hp : p ∈ Ideal.span {Δ, Δ.derivative}) :
      L ^ (k + 1) * ψ (aeval (abscissa W) p) ∈ B := by
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hp
    convert add_mem (mul_mem (H.aeval_mem hx u) (mul_mem (mul_mem hη hx') h))
      (mul_mem (H.aeval_mem hx v) (add_mem (mul_mem (H.map_mem hη) h) (mul_mem (add_mem hη hη) (hD h)))) using 1
    refine mul_right_cancel₀ h0 ?_
    simp only [map_add, map_mul]
    linear_combination L ^ k * (ψ (aeval (abscissa W) u) * D (ψ (abscissa W)) * e + ψ (aeval (abscissa W) v) * e')
  rw [← aeval_C (abscissa W)]
  refine step ?_ hβ
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain ⟨u, v, w, h⟩ := Submodule.mem_span_triple.1 ((Ideal.eq_top_iff_one _).1 hΔ)
    convert add_mem (mul_mem (step ih (Ideal.mem_span_pair.2 ⟨u, v, rfl⟩)) hx')
      (mul_mem (H.aeval_mem hx w) (hD (step ih (p := Δ.derivative) (Ideal.subset_span (by simp))))) using 1
    replace h := congrArg (ψ <| aeval (abscissa W) ·) h
    simp [H.map_aeval] at h ⊢
    linear_combination -L ^ (k + 1) * D (ψ (abscissa W)) * h

theorem pow_mul_mem_of_unit {g : ℕ} (hW : W.IsStable g Δ) (hr : r.1 ∈ W.dualizing ^ (2 * (m + 1)))
    (hd : coord * r.1 ∈ degreeLE G n A (-2 * (2 * (m + 1) : ℕ))) {L : Λ} (hL : D L = 0) {u : Fin 2 → Λ}
    (e : ∀ j, u j = ψ (abscissa W ^ j.1 * r) * (D (ψ (abscissa W)) / L) ^ (2 * (m + 1))) (hu : ∀ j, u j ∈ B)
    {j : Fin 2} (h0 : u j ≠ 0) (h1 : (u j)⁻¹ ∈ B) (k : ℕ) : (L ^ 2) ^ k * ψ (algebraMap A _ β) ∈ B := by
  have hx0 : ψ (abscissa W) ≠ 0 := by simpa using ((isUnit_aeval_abscissa W monic_X).map ψ).ne_zero
  obtain ⟨hr0, hD0, hL0⟩ : ψ r ≠ 0 ∧ D (ψ (abscissa W)) ≠ 0 ∧ L ≠ 0 := by simpa [e, hx0] using h0
  by_cases hx : ψ (abscissa W) ∈ B
  · rcases k with _ | k
    · simpa using H.const_mem β
    refine H.pow_mul_mem hβ hW.nodal hx hD0 (η := L ^ 2 * ψ (aeval (abscissa W) Δ) / D (ψ (abscissa W)) ^ 2)
      (by simp [sq, H.leibniz, hL]) (H.mem_of_pow (m := m) ?_) (by field_simp) k
    convert mul_mem (mul_mem h1 (pow_mem hx j)) (H.mem_of_mem_ring hx (r := aeval (abscissa W) Δ ^ (m + 1) * r)
      (by simpa using poly_pow_mul_mem hW.toIsAdmissible hr)) using 1
    simp only [e, map_mul, map_pow, div_pow, mul_pow, pow_mul]
    field_simp
  have e' (i) : ψ (abscissa W) ^ i.1 / ψ (abscissa W) ^ j.1 = u i * (u j)⁻¹ := by
    simp only [e, map_mul, map_pow]; field_simp
  have h2 (i) := (e' i).symm ▸ mul_mem (hu i) h1
  obtain rfl : j = 1 := Fin.eq_one_of_ne_zero _ fun h => hx (by simpa [h] using h2 1)
  refine mul_mem (pow_mem (H.mem_of_pow (m := m) ?_) _) (H.const_mem β)
  convert mul_mem h1 (H.mem_of_mem_degreeLE hx (by simpa using h2 0) (r := abscissa W * r) hd) using 1
  simp only [e, map_mul, div_pow, pow_mul, Fin.val_one, pow_one]
  field_simp

end IsVertical

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
