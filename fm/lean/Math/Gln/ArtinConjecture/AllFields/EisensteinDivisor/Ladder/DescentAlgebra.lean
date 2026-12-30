import Mathlib
namespace ArtinAllFields.EisensteinLadder.Desc
open Polynomial
variable {A Ω ι : Type} [CommRing A] [Field Ω] {p : ℕ}

def RegMod (c : A) (J : Ideal A) : Prop := ∀ b, c * b ∈ J → b ∈ J

theorem regMod_step {I J : Ideal A} {t c : A} (ht : ∀ k : ℕ, RegMod t (J ⊔ I ^ k)) (hc : ∀ k : ℕ, RegMod c (Ideal.span {t} ⊔ (J ⊔ I ^ k))) (k : ℕ) :
    RegMod c (J ⊔ (Ideal.span {t} ⊔ I) ^ k) := by
  set K := Ideal.span {t} ⊔ I
  have pw (k : ℕ) : I ^ k ≤ K ^ k := Ideal.pow_right_mono le_sup_right k
  have le (k : ℕ) : K ^ (k + 1) ≤ I ^ (k + 1) ⊔ Ideal.span {t} * K ^ k := by
    induction k with
    | zero => simp [K]
    | succ k ih =>
      rw [pow_succ' K]; refine (Ideal.sup_mul _ _ _).le.trans (sup_le le_sup_right ((Ideal.mul_mono_right ih).trans ?_))
      rw [Ideal.mul_sup, ← pow_succ', mul_left_comm, pow_succ' K]
      exact sup_le_sup_left (Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)) _
  induction k with
  | zero => simp [RegMod]
  | succ k ih =>
    intro b m
    replace m := sup_le_sup_left (le k) J m
    rw [← sup_assoc] at m
    obtain ⟨u, mu, _, mw, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨z, mz, rfl⟩ := Ideal.mem_span_singleton_mul.1 mw
    obtain ⟨a, v, mv, rfl⟩ := Ideal.mem_span_singleton_sup.1 (hc (k + 1) b (Ideal.mem_span_singleton_sup.2 ⟨z, u, mu, by rw [← e]; ring⟩))
    have := ht (k + 1) (c * a - z) (by convert sub_mem mu (Ideal.mul_mem_left _ c mv) using 1; linear_combination -e)
    have := add_mem (sup_le_sup_left ((Ideal.pow_le_pow_right k.le_succ).trans (pw k)) J this) (Ideal.mem_sup_right mz)
    obtain ⟨j, mj, y, my, rfl⟩ := Submodule.mem_sup.1 (ih a (by simpa using this))
    refine add_mem ?_ (sup_le_sup_left (pw _) J mv)
    rw [add_mul, pow_succ]
    exact Submodule.add_mem_sup (J.mul_mem_right _ mj) (Ideal.mul_mem_mul my (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)))

theorem regMod_pow [Fintype ι] {J : Ideal A} {t : ι → A} (h : ∀ s : Set ι, ∀ i ∉ s, RegMod (t i) (J ⊔ Ideal.span (t '' s))) {c : A}
    (hc : RegMod c (J ⊔ Ideal.span (t '' .univ))) (k : ℕ) : RegMod c (J ⊔ Ideal.span (t '' .univ) ^ k) := by
  classical
  suffices ∀ (s : Finset ι) (u : Set ι), (∀ i ∈ s, i ∉ u) → ∀ c, RegMod c (J ⊔ Ideal.span (t '' (u ∪ s))) →
      ∀ k : ℕ, RegMod c (J ⊔ Ideal.span (t '' u) ⊔ Ideal.span (t '' s) ^ k) by simpa using this .univ ∅ (by simp) c (by simpa using hc) k
  intro s
  induction s using Finset.induction_on with
  | empty => rintro u - c hc (_ | k); simp [RegMod]; simpa using hc
  | insert i s n ih =>
    intro u d c hc
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    refine regMod_step (ih u (by grind) _ (h _ i (by grind))) fun k => ?_
    convert ih (insert i u) (by grind) c (by simpa [Set.insert_union] using hc) k using 1
    rw [Set.image_insert_eq, Ideal.span_insert]; ac_rfl

theorem pow_injective [IsDomain A] [IsNoetherianRing A] (hp : p.Prime) (odd : p ≠ 2) (h : Prime (p : A)) : Function.Injective fun a : A => a ^ p := by
  intro a b (e : a ^ p = b ^ p)
  by_cases z : a = 0; simpa [z, hp.ne_zero, eq_comm] using e
  obtain ⟨k, a, n, rfl⟩ := WfDvdMonoid.max_power_factor z h.irreducible
  clear z
  induction k generalizing b with
  | zero =>
    rw [pow_zero, one_mul] at e ⊢
    have d : (p : A) ∣ a - b := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a - b) b
      rw [sub_add_cancel] at hr
      exact h.dvd_of_dvd_pow (n := p) ⟨-((a - b) * b * r), by linear_combination e - hr⟩
    have := emultiplicity_geom_sum₂_eq_one h (hp.odd_of_ne_two odd) d n
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum₂_mul a b p).trans (sub_eq_zero.2 e))).resolve_left fun z => by simp [z] at this)
  | succ k ih =>
    rw [pow_succ', mul_assoc] at e ⊢
    obtain ⟨b, rfl⟩ : (p : A) ∣ b := h.dvd_of_dvd_pow (e ▸ dvd_pow (dvd_mul_right _ _) hp.ne_zero)
    rw [mul_pow, mul_pow _ b] at e
    rw [ih (mul_left_cancel₀ (pow_ne_zero _ h.ne_zero) e)]

theorem frac_root [IsDomain A] (h : Function.Injective fun a : A => a ^ p) (z : FractionRing A) (e : z ^ p = 1) : z = 1 := by
  obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have n := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing A) m
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ n), ← map_pow, ← map_pow] at e
  rw [h (IsFractionRing.injective A _ e), div_self n]

theorem charZero [IsDomain A] (hp : p.Prime) (h : Prime (p : A)) : CharZero A := by
  refine (CharP.exists' A).resolve_right fun ⟨q, hq, _⟩ => h.not_unit ((CharP.isUnit_natCast_iff hq.1).2 fun d => h.ne_zero ?_)
  exact (CharP.cast_eq_zero_iff A q p).2 d

variable [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι Ω} {d : ι → Ω}

theorem rev_diagonal (d : ι → Ω) : (Matrix.diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [Matrix.charpolyRev, ← Matrix.det_diagonal]; congr 1; ext1 i j
  by_cases e : i = j <;> simp [e]

theorem rev_iff : M.charpolyRev = ∏ i, (1 - C (d i) * X) ↔ M.charpoly = ∏ i, (X - C (d i)) := by
  rw [← rev_diagonal, ← Matrix.charpoly_diagonal]
  simp only [← Matrix.reverse_charpoly, reverse, Matrix.charpoly_natDegree_eq_dim]
  exact ⟨fun e => by simpa using congrArg (reflect (Fintype.card ι)) e, congrArg _⟩

theorem trace_eq (e : M.charpolyRev = N.charpolyRev) : M.trace = N.trace := by simpa using congrArg (coeff · 1) e

theorem eq_zero_of_commute (e : M.charpoly = ∏ i, (X - C (d i))) (inj : Function.Injective d) (c : Commute M N) (nil : IsNilpotent N) : N = 0 := by
  have (i : ι) : Module.End.HasEigenvalue M.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', e, isRoot_prod]; exact ⟨i, by simp⟩
  choose v hv using fun i => (this i).exists_hasEigenvector
  obtain ⟨b, rfl⟩ : ∃ b : Module.Basis ι Ω (ι → Ω), ⇑b = v :=
    ⟨_, coe_basisOfPiSpaceOfLinearIndependent (Module.End.eigenvectors_linearIndependent' _ d inj v hv)⟩
  let φ : Matrix ι ι Ω ≃ₐ[Ω] Matrix ι ι Ω := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have a : φ M = .diagonal d := by
    ext i j
    refine (LinearMap.toMatrixAlgEquiv_apply b M.toLin' i j).trans ?_
    rw [(hv j).apply_eq_smul]; by_cases e : i = j <;> simp [e]
  have a' : φ N = .diagonal fun i => φ N i i := by
    ext i j
    by_cases e : i = j; simp [e]
    have := congrFun₂ (c.map φ).eq i j
    rw [a, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
    simpa [e, inj.eq_iff] using this
  obtain ⟨k, z⟩ := nil.map φ
  rw [a', Matrix.diagonal_pow, Matrix.diagonal_eq_zero] at z
  apply φ.injective
  rw [a', IsNilpotent.eq_zero ⟨k, z⟩]; simp

end ArtinAllFields.EisensteinLadder.Desc
