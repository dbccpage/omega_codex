import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CoefficientOperator

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cartierExistsOfUniformizerImplication_holds (q : ℕ) : CartierExistsOfUniformizerImplication.{u} q := by
  intro hFrob hDec hSpan hDt _hChar k F _ _ _ _ _ hq hFF V t ht
  have : CharP F q := charP_of_charP_constants (k := k) q
  have : Fact q.Prime := ⟨hq⟩
  have hq1 : q - 1 < q := Nat.sub_lt hq.pos one_pos
  have hFr := hFrob k F hq hFF V t ht
  have hU := hDec k F hq hFF V t ht
  have hS := hSpan k F hq hFF V t ht
  have hdt := hDt k F hq hFF V t ht
  have key : ∀ (ω : KaehlerDifferential k F) (g : Fin q → F),
      ω = (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) • dd (k := k) t →
      CartierAtUniformizer q hq1 t hFr hS ω = g ⟨q - 1, hq1⟩ • dd (k := k) t :=
    fun ω g h => cartierAtUniformizer_eq q hq1 t hFr hS hU hdt ω _ g h rfl
  have hadd : ∀ ω₁ ω₂, CartierAtUniformizer q hq1 t hFr hS (ω₁ + ω₂) =
      CartierAtUniformizer q hq1 t hFr hS ω₁ + CartierAtUniformizer q hq1 t hFr hS ω₂ := by
    intro ω₁ ω₂
    obtain ⟨h₁, rfl⟩ := hS ω₁
    obtain ⟨h₂, rfl⟩ := hS ω₂
    obtain ⟨g₁, rfl⟩ := hFr h₁
    obtain ⟨g₂, rfl⟩ := hFr h₂
    rw [key _ g₁ rfl, key _ g₂ rfl, key _ (g₁ + g₂), Pi.add_apply, add_smul]
    rw [← add_smul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, add_pow_char, add_mul]
  let C : KaehlerDifferential k F →+ KaehlerDifferential k F :=
    AddMonoidHom.mk' (CartierAtUniformizer q hq1 t hFr hS) hadd
  have keyC : ∀ (ω : KaehlerDifferential k F) (g : Fin q → F),
      ω = (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) • dd (k := k) t → C ω = g ⟨q - 1, hq1⟩ • dd (k := k) t :=
    key
  have hex : ∀ f : F, C (dd (k := k) f) = 0 := by
    intro f
    obtain ⟨g, rfl⟩ := hFr f
    obtain ⟨G, hG, hG0⟩ := exists_primitive_coefficients (k := k) hq t g hq1
    rw [keyC _ G hG, hG0, zero_smul]
  have hsemi : ∀ (f : F) (ω : KaehlerDifferential k F), C (f ^ q • ω) = f • C ω := by
    intro f ω
    obtain ⟨h, rfl⟩ := hS ω
    obtain ⟨g, rfl⟩ := hFr h
    rw [keyC _ g rfl, keyC _ (fun j => f * g j), smul_smul]
    rw [smul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    show f ^ q * (g j ^ q * t ^ (j : ℕ)) = (f * g j) ^ q * t ^ (j : ℕ)
    rw [mul_pow, mul_assoc]
  have hpow : ∀ z : F, z ^ q = z ^ (q - 1) * z := fun z => by
    rw [← pow_succ, Nat.sub_add_cancel hq.one_le]
  have hpowS : ∀ g : F, C ((g ^ q) ^ (q - 1) • dd (k := k) (g ^ q)) = dd (k := k) (g ^ q) := by
    intro g
    have h0 := differential_pow_char₃ (k := k) (q := q) g
    rw [h0, smul_zero, map_zero]
  have htS : C (t ^ (q - 1) • dd (k := k) t) = dd (k := k) t := by
    rw [keyC _ (Pi.single ⟨q - 1, hq1⟩ 1), Pi.single_eq_same, one_smul]
    congr 1
    rw [Fintype.sum_eq_single ⟨q - 1, hq1⟩ (fun j hj => by
      rw [Pi.single_eq_of_ne hj, zero_pow hq.ne_zero, zero_mul])]
    simp
  have hmulS : ∀ x y : F, C (x ^ (q - 1) • dd (k := k) x) = dd (k := k) x →
      C (y ^ (q - 1) • dd (k := k) y) = dd (k := k) y →
      C ((x * y) ^ (q - 1) • dd (k := k) (x * y)) = dd (k := k) (x * y) := by
    intro x y hx hy
    have hd : dd (k := k) (x * y) = x • dd (k := k) y + y • dd (k := k) x := by
      show KaehlerDifferential.D k F (x * y) = _
      rw [Derivation.leibniz]
    have s1 : (x * y) ^ (q - 1) * x = x ^ q * y ^ (q - 1) := by rw [mul_pow, hpow x]; ring
    have s2 : (x * y) ^ (q - 1) * y = y ^ q * x ^ (q - 1) := by rw [mul_pow, hpow y]; ring
    rw [hd, smul_add, smul_smul, smul_smul, s1, s2, mul_smul, mul_smul, map_add, hsemi, hsemi,
      hx, hy]
  have haddS : ∀ x y : F, C (x ^ (q - 1) • dd (k := k) x) = dd (k := k) x →
      C (y ^ (q - 1) • dd (k := k) y) = dd (k := k) y →
      C ((x + y) ^ (q - 1) • dd (k := k) (x + y)) = dd (k := k) (x + y) := by
    intro x y hx hy
    obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
    have hpn : (n + 1).Prime := by rw [← hn]; exact hq
    have hn' : q - 1 = n := by omega
    rw [hn'] at hx hy ⊢
    rw [add_pow_smul_differential_identity (k := k) n hpn x y, map_add, map_add, hx, hy, hex, add_zero]
    exact (map_add (KaehlerDifferential.D k F) x y).symm
  have hall : ∀ f : F, C (f ^ (q - 1) • dd (k := k) f) = dd (k := k) f := by
    intro f
    obtain ⟨g, rfl⟩ := hFr f
    refine Finset.sum_induction _ (fun z => C (z ^ (q - 1) • dd (k := k) z) = dd (k := k) z)
      (fun x y hx hy => haddS x y hx hy) ?_ ?_
    · have h0 := hpowS 0
      rwa [zero_pow hq.ne_zero] at h0
    · intro j _
      apply hmulS _ _ (hpowS (g j))
      generalize (j : ℕ) = m
      induction m with
      | zero =>
        rw [pow_zero]
        have h1 := hpowS 1
        rwa [one_pow] at h1
      | succ m ih =>
        rw [pow_succ]
        exact hmulS _ _ ih htS
  exact ⟨C, ⟨hsemi, hex, hall⟩⟩

end Z
end PadicSections
