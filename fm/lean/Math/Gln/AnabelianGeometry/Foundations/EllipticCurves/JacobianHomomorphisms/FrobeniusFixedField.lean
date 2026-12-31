import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical Polynomial
namespace PadicSections.G.JacobianFrobeniusFixedField

variable {κ : Type} [Field κ] {l : ℕ}

theorem frob_apply (hl : l.Prime) [CharP κ l] (e : ℕ) (x : κ) :
    haveI : ExpChar κ l := ExpChar.prime hl
    iterateFrobenius κ l e x = x ^ (l ^ e) := rfl

theorem orbit_fin (hl : l.Prime) [CharP κ l] (x : κ) (hx : IsIntegral ℤ x) : ∃ m > 0, x ^ (l ^ m) = x := by
  haveI : ExpChar κ l := ExpChar.prime hl
  obtain ⟨f, hmon, hf⟩ := hx
  set g := f.map (Int.castRingHom κ)
  have hg0 : g ≠ 0 := (hmon.map _).ne_zero
  have hroot : ∀ k : ℕ, x ^ (l ^ k) ∈ g.roots.toFinset := by
    intro k
    rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot, eval_map]
    have h1 := Polynomial.hom_eval₂ f (Int.castRingHom κ) (iterateFrobenius κ l k) x
    have h2 : (iterateFrobenius κ l k).comp (Int.castRingHom κ) = Int.castRingHom κ := RingHom.ext_int _ _
    rw [h2] at h1
    have h3 : eval₂ (algebraMap ℤ κ) x f = eval₂ (Int.castRingHom κ) x f := rfl
    rw [h3] at hf
    rw [← frob_apply hl, ← h1, hf, map_zero]
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨x ^ (l ^ k), hroot k⟩ : g.roots.toFinset))
  have he' : x ^ (l ^ i) = x ^ (l ^ j) := congrArg Subtype.val he
  have key : ∀ a b : ℕ, a < b → x ^ (l ^ a) = x ^ (l ^ b) → ∃ m > 0, x ^ (l ^ m) = x := by
    intro a b hab h
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    apply (iterateFrobenius κ l a).injective
    rw [frob_apply hl, frob_apply hl, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le]
    exact h.symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h he'
  · exact key j i h he'.symm

theorem pow_iter {x : κ} {Q : ℕ} (h : x ^ Q = x) : ∀ k : ℕ, x ^ (Q ^ k) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

def fixF (hl : l.Prime) [CharP κ l] (e : ℕ) : Subfield κ :=
  haveI : ExpChar κ l := ExpChar.prime hl
  (iterateFrobenius κ l e).eqLocusField (RingHom.id κ)

theorem mem_fixF (hl : l.Prime) [CharP κ l] (e : ℕ) (c : κ) : c ∈ fixF hl e ↔ c ^ (l ^ e) = c := Iff.rfl

theorem fixF_finite (hl : l.Prime) [CharP κ l] (e : ℕ) (he : 0 < e) : Finite (fixF (κ := κ) hl e) := by
  have hQ : 1 < l ^ e := Nat.one_lt_pow he.ne' hl.one_lt
  set P : κ[X] := X ^ (l ^ e) - X
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero κ hQ
  have hsub : ∀ c : fixF (κ := κ) hl e, (c : κ) ∈ P.roots.toFinset := by
    intro c
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, (mem_fixF (κ := κ) hl e c).1 c.2, sub_self]
  exact Finite.of_injective (fun c => (⟨c, hsub c⟩ : P.roots.toFinset)) (by
    intro a b h; apply Subtype.ext; have := congrArg Subtype.val h; simpa using this)

theorem frob_pow (hl : l.Prime) [CharP κ l] (hFb : ∀ x : κ, IsIntegral ℤ x) (e : ℕ) (he : 0 < e)
    (d : κ ≃ₐ[fixF (κ := κ) hl e] κ) (C : Finset κ) : ∃ j : ℕ, ∀ c ∈ C, d c = c ^ ((l ^ e) ^ j) := by
  haveI : ExpChar κ l := ExpChar.prime hl
  choose! mc hmc0 hmc using fun c => orbit_fin hl c (hFb c)
  set m := ∏ c ∈ C, mc c with hm
  have hm0 : 0 < m := Finset.prod_pos fun c hc => hmc0 c
  have hCm : ∀ c ∈ C, c ^ (l ^ m) = c := by
    intro c hc
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mc hc
    rw [← hm] at hk
    rw [hk, pow_mul]
    exact pow_iter (hmc c) k
  set Q := l ^ e
  set N := l ^ m - 1
  have hN1 : N + 1 = l ^ m := Nat.sub_add_cancel (Nat.one_le_pow _ _ hl.pos)
  haveI : NeZero N := ⟨by have := Nat.one_lt_pow hm0.ne' hl.one_lt; omega⟩
  haveI : IsCyclic (rootsOfUnity N κ) := rootsOfUnity.isCyclic κ N
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := rootsOfUnity N κ)
  set z : κ := ((ζ : κˣ) : κ)
  have hzN : z ^ N = 1 := by
    have := ζ.2
    rw [mem_rootsOfUnity] at this
    have h2 := congrArg Units.val this
    simpa [z] using h2
  have hzm : z ^ (l ^ m) = z := by rw [← hN1, pow_succ, hzN, one_mul]
  have hzQ : z ^ (Q ^ m) = z := by
    rw [show Q ^ m = (l ^ m) ^ e by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact pow_iter hzm e
  let h : ℕ → κ[X] := fun i => X - Polynomial.C (z ^ (Q ^ i))
  let g : κ[X] := ∏ i ∈ Finset.range m, h i
  have hgmap : g.map (iterateFrobenius κ l e) = g := by
    have e1 : g.map (iterateFrobenius κ l e) = ∏ i ∈ Finset.range m, h (i + 1) := by
      simp only [g, h, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frob_apply hl]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_succ]
    rw [e1]
    have e2 := Finset.prod_range_succ h m
    have e3 := Finset.prod_range_succ' h m
    have hm0' : h m = h 0 := by simp only [h, hzQ, pow_zero, pow_one]
    rw [e2, hm0'] at e3
    have hne : h 0 ≠ 0 := X_sub_C_ne_zero _
    exact (mul_right_cancel₀ hne e3).symm
  have hcoef : ∀ k, g.coeff k ∈ fixF (κ := κ) hl e := by
    intro k
    have := congrArg (fun q => q.coeff k) hgmap
    simp only [coeff_map] at this
    exact this
  have hdg : g.map d.toAlgHom.toRingHom = g := by
    ext k
    rw [coeff_map]
    have := d.commutes ⟨g.coeff k, hcoef k⟩
    exact this
  have hgz : g.eval z = 0 := by
    rw [eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨0, Finset.mem_range.2 hm0, by simp [h]⟩
  have hgdz : g.eval (d z) = 0 := by
    have h1 := Polynomial.hom_eval₂ g (RingHom.id κ) d.toAlgHom.toRingHom z
    rw [RingHom.comp_id] at h1
    have h2 : g.eval (d z) = eval₂ d.toAlgHom.toRingHom (d.toAlgHom.toRingHom z) g := by
      conv_lhs => rw [← hdg]
      rw [eval_map]; rfl
    rw [h2, ← h1]
    change d (g.eval z) = 0
    rw [hgz, map_zero]
  rw [eval_prod, Finset.prod_eq_zero_iff] at hgdz
  obtain ⟨j, -, hj⟩ := hgdz
  have hdz : d z = z ^ (Q ^ j) := by
    simp only [h, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact hj
  refine ⟨j, fun c hc => ?_⟩
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, zero_pow (pow_ne_zero _ (pow_ne_zero _ hl.ne_zero))]
  · have hcN : c ^ N = 1 := by
      have h1 := hCm c hc
      rw [← hN1, pow_succ] at h1
      exact (mul_eq_right₀ hc0).1 h1
    let uc : κˣ := Units.mk0 c hc0
    have huc : uc ∈ rootsOfUnity N κ := by
      rw [mem_rootsOfUnity]; ext; simp [uc, hcN]
    have hmem := hζ ⟨uc, huc⟩
    rw [← mem_powers_iff_mem_zpowers] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hck : c = z ^ k := by
      have := congrArg (fun y : rootsOfUnity N κ => ((y : κˣ) : κ)) hk
      simpa [uc, z] using this.symm
    rw [hck, map_pow, hdz]; ring

end PadicSections.G.JacobianFrobeniusFixedField
