import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharacterLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
open Filter Matrix Polynomial
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower IsFunctor)
open SteinbergRankThree.Full.Input (Mean mean_const mean_mul)
open Automorphic (IsChar)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {φ ψ χ ξ : Γ → ℂ}
open UnitaryCharacterTheory
namespace Four

theorem ext_cons (k : ℕ) (x : ℂ) (a : Multiset ℂ) : (exterior (k + 1) (x ::ₘ a)).sum = (exterior (k + 1) a).sum + x * (exterior k a).sum := by
  simp [exterior, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
theorem newton (a : Multiset ℂ) : (exterior 1 a).sum = a.sum ∧ (exterior 2 a).sum = (a.sum ^ 2 - (a.map (· ^ 2)).sum) / 2 ∧
    (exterior 3 a).sum = (a.sum ^ 3 - 3 * a.sum * (a.map (· ^ 2)).sum + 2 * (a.map (· ^ 3)).sum) / 6 := by
  induction a using Multiset.induction_on with
  | empty => simp [exterior, Multiset.powersetCard_zero_right 0, Multiset.powersetCard_zero_right 1, Multiset.powersetCard_zero_right 2]
  | cons x a ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h0 : (exterior 0 a).sum = 1 := by simp [exterior]
    rw [ext_cons 0, ext_cons 1, ext_cons 2]
    simp only [Multiset.map_cons, Multiset.sum_cons, zero_add, Nat.reduceAdd, h0, h1, h2, h3]
    exact ⟨by ring, by ring, by ring⟩

def L2 (U : Γ → ℂ) (g : Γ) : ℂ := (U g ^ 2 - U (g ^ 2)) / 2
def L3 (U : Γ → ℂ) (g : Γ) : ℂ := (U g ^ 3 - 3 * U g * U (g ^ 2) + 2 * U (g ^ 3)) / 6
theorem traceCharacter_pow (ρ : Param Γ n) (g : Γ) (j : ℕ) : trc ρ (g ^ j) = ((ρ g).val.charpoly.roots.map (· ^ j)).sum := by rw [uni_pow, trc, map_pow]
theorem pw2 (ρ : Param Γ n) : pw false 2 ρ = L2 (trc ρ) := funext fun g => by
  rw [L2, traceCharacter_pow, traceCharacter_eq_sum_roots]; exact (newton _).2.1
theorem pw3 (ρ : Param Γ n) : pw false 3 ρ = L3 (trc ρ) := funext fun g => by
  rw [L3, traceCharacter_pow, traceCharacter_pow, traceCharacter_eq_sum_roots]; exact (newton _).2.2
theorem eff2 (h : Eff φ) : Eff (L2 φ) := by obtain ⟨_, ρ, rfl⟩ := h.rep; exact pw2 ρ ▸ effective_powerCharacter _ _ ρ
theorem eff3 (h : Eff φ) : Eff (L3 φ) := by obtain ⟨_, ρ, rfl⟩ := h.rep; exact pw3 ρ ▸ effective_powerCharacter _ _ ρ
theorem L2_add : L2 (φ + ψ) = L2 φ + φ * ψ + L2 ψ := funext fun g => by simp only [L2, Pi.add_apply, Pi.mul_apply]; ring
theorem L3_add : L3 (φ + ψ) = L3 φ + ψ * L2 φ + φ * L2 ψ + L3 ψ := funext fun g => by simp only [L2, L3, Pi.add_apply, Pi.mul_apply]; ring
theorem L3_dual (h : IsChar 1 ξ) : L3 (star φ * ξ) = star (L3 φ) * ξ ^ 3 := funext fun g => by
  simp only [L3, Pi.mul_apply, Pi.pow_apply, Pi.star_apply, h.map_pow, RCLike.star_def, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

theorem proj_add : proj true 2 n + proj false 2 n = 1 := by
  have u : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  ext s t
  simp only [proj, Matrix.add_apply, of_apply, u, Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide), Matrix.one_apply]
  simp
  split_ifs <;> norm_num
theorem sym_add_alt (ρ : Param Γ n) : pw true 2 ρ + pw false 2 ρ = trc ρ * trc ρ := funext fun g => by
  rw [Pi.add_apply, Pi.mul_apply, pw, pw, via, via, ← Ten.trace_proj_mul_tensorPower, ← Ten.trace_proj_mul_tensorPower, trc, ← trace_add, ← add_mul, proj_add, one_mul, Ten.tensorPower_eq_kronecker, Ten.trace_kron, Fin.prod_univ_two]

theorem idents (ρ : Param Γ 4) {φ W S ω : Γ → ℂ} (hφ : φ = trc ρ) (hW : W = L2 φ) (hS : S = φ * φ - W) (hω : ω = fun g => (ρ g).val.det) :
    star W * ω = W ∧ L2 W = ω * (φ * star φ - 1) ∧ L3 W = ω * S + ω ^ 2 * star S := by
  simp only [funext_iff, ← forall_and]
  intro g
  obtain ⟨l, c, z, d, r⟩ := exists_eig ρ g
  have p : ∀ j, φ (g ^ j) = l 0 ^ j + l 1 ^ j + l 2 ^ j + l 3 ^ j := fun j => by rw [hφ, traceCharacter_eq_sum_roots, r, ← Fin.sum_univ_four fun i => l i ^ j]; rfl
  have p1 := p 1
  simp only [pow_one] at p1
  have w : ∀ j, W (g ^ j) = (l 0 * l 1) ^ j + (l 0 * l 2) ^ j + (l 0 * l 3) ^ j + (l 1 * l 2) ^ j + (l 1 * l 3) ^ j + (l 2 * l 3) ^ j := fun j => by
    rw [hW, L2, ← pow_mul g, p, p]; ring
  have w1 := w 1
  simp only [pow_one] at w1
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3
  simp only [hS, hω, L2, L3, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.one_apply, Pi.star_apply, RCLike.star_def, w, w1, p1, d, Fin.prod_univ_four,
    map_add, map_sub, map_mul, c]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem core {W S ω : Γ → ℂ} (i : Irred φ) (o : IsChar 1 ω) (dW : IsChar 6 W) (s : Eff S) (q : S + W = φ * φ) (e1 : star W * ω = W) (e2 : L2 W = ω * (φ * star φ - 1))
    (e3 : L3 W = ω * S + ω ^ 2 * star S) (r : ¬ Irred W) (t : ¬ Twists φ) : ∃ χ, IsChar 1 χ ∧ star φ * χ = φ ∧ ω = χ ^ 2 := by
  have w := line_mul_star o
  have eo : Eff ω := ⟨1, o⟩
  have pair : ∀ {χ}, IsChar 1 χ → Eff (φ * φ - χ) → star φ * χ = φ := fun x h => (i.eq_of_le (i.star.twist x) ((irred_line x).flip i i.1 h)).symm
  have dual : ∀ {U}, Eff (W - U) → Eff (W - star U * ω) := fun h => (h.star.mul eo).congr (by rw [star_sub, sub_mul, e1])
  by_cases c1 : ∃ U, IsChar 1 U ∧ Eff (W - U)
  · obtain ⟨U, u, h⟩ := c1
    have a := pair u ((h.add s).congr (by linear_combination q))
    have b := pair (line_mul u.star o) (((dual h).add s).congr (by linear_combination q))
    have v := line_mul_star u
    refine ⟨U, u, a, by_contra fun z => t ⟨_, line_mul (line_mul u.star o) u.star, fun y => z ?_, ?_⟩⟩
    · linear_combination U ^ 2 * y - ω * (U * star U + 1) * v
    · linear_combination b - star U * ω * star U * a + star φ * star U * ω * v
  have c2 : ∀ U, IsChar 2 U → ¬ Eff (W - U) := fun U u h => by
    obtain ⟨U', rfl⟩ : ∃ U', W = U + U' := ⟨W - U, by ring⟩
    rw [add_sub_cancel_left] at h
    have x : IsChar 1 (L2 U) := (eff2 ⟨_, u⟩).isChar (by simp only [L2, one_pow, u.map_one]; norm_num)
    rw [L2_add] at e2
    exact t (i.twists (line_mul x o.star) ((((Eff.mul ⟨_, u⟩ h).add (eff2 h)).mul eo.star).congr (by linear_combination star ω * e2 + (φ * star φ - 1) * w)))
  have c3 : ∀ {U d}, IsChar d U → Irred U → Eff (W - U) → 3 ≤ d := fun {U d} u iU h => by
    have := iU.pos u
    by_contra z
    obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
    exacts [c1 ⟨U, u, h⟩, c2 U u h]
  obtain ⟨U, iU, l⟩ := Eff.exists_le ⟨_, dW⟩ fun z => by have := dW.map_one; rw [z] at this; norm_num at this
  obtain ⟨U', iU', l'⟩ := l.exists_le fun z => r (sub_eq_zero.1 z ▸ iU)
  obtain ⟨d, u⟩ := iU.1
  obtain ⟨d', u'⟩ := iU'.1
  have l2 : Eff (W - (U + U')) := l'.congr (by ring)
  have := dim_le (u.add u') dW l2
  have := c3 u iU l
  have := c3 u' iU' ((l'.add iU.1).congr (by ring))
  obtain rfl : d = 3 := by omega
  obtain rfl : d' = 3 := by omega
  obtain rfl := eq_of_le (u.add u') dW l2
  have j := iU.star.twist o
  rcases j.le_add iU.1 iU'.1 (dual l) with h | h
  · have e := congrArg L3 (j.eq_of_le iU h)
    rw [L3_dual o] at e
    have x : IsChar 1 (L3 U) := (eff3 iU.1).isChar (by simp only [L3, one_pow, u.map_one]; norm_num)
    have v := line_mul_star x
    have y := line_mul x o.star
    refine ⟨_, y, pair y ?_, by linear_combination L3 U * star ω ^ 2 * e - ω ^ 3 * star ω ^ 2 * v - ω * (ω * star ω + 1) * w⟩
    suffices Eff (S - L3 U * star ω) from (this.add ⟨_, dW⟩).congr (by linear_combination q)
    rw [L3_add] at e3
    rcases (irred_line x).le_add (eo.mul s) ((eo.pow 2).mul s.star)
      ((((iU'.1.mul (eff2 iU.1)).add (iU.1.mul (eff2 iU'.1))).add (eff3 iU'.1)).congr (by linear_combination e3)) with k | k
    · exact (k.mul eo.star).congr (by linear_combination S * w)
    · refine (k.star.mul (eo.pow 2)).congr ?_
      rw [star_sub, star_mul', star_pow, star_star]
      linear_combination S * (ω * star ω + 1) * w - star ω * e + star (L3 U) * ω ^ 2 * w
  · have e := j.eq_of_le iU' h
    rw [L2_add] at e2
    refine ((irred_one.le_iff i.eff_ad).1 (((((eff2 iU.1).add (eff2 iU'.1)).mul eo.star).add iU.eff_ad).congr ?_) i.ip_one_mul_star_sub_one).elim
    linear_combination star ω * e2 + (φ * star φ - 1) * w + U * star ω * e - U * star U * w
end Four

theorem s_four (_c : St_char) : St_four := fun Γ _ _ n ρ _ h i r => by
  subst h
  have q := Four.sym_add_alt ρ
  obtain ⟨a, b, c⟩ := Four.idents ρ rfl (Four.pw2 ρ) (eq_sub_of_add_eq q) rfl
  refine or_iff_not_imp_left.2 fun t => ?_
  obtain ⟨χ, x, y, z⟩ := Four.core i (isChar_det ρ) ((effective_powerCharacter false 2 ρ).isChar (by simp only [Four.pw2, Four.L2, one_pow, (isChar_traceCharacter ρ).map_one]; norm_num))
    (effective_powerCharacter true 2 ρ) q a b c r t
  exact ⟨χ, ⟨x, y⟩, congrFun z⟩
end GeneralLinearForms.Cuspidal
