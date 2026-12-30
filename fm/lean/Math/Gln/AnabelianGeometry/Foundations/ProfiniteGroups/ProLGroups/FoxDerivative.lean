import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FoxDerivativeDefs

noncomputable section

namespace PadicSections
namespace G
namespace FoxDerivativeFromFreeness

open MonoidAlgebra GroupAlgebraDifferences FoxDerivativeDenseFamily

theorem exists_fox_derivative₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {l : ℕ}
    (hl : l.Prime) {d : ℕ} {x : Fin d → G} (hx : CgFreeOn l x) (N : Subgroup G) [N.Normal]
    (hNo : IsOpen (N : Set G)) (k : ℕ) (hk : N.index = l ^ k) :
    ∃ K : Subgroup G, K.Normal ∧ IsOpen (K : Set G) ∧ (∃ j : ℕ, K.index = l ^ j) ∧
    ∃ L : G → Fin d → MonoidAlgebra (ZMod l) (G ⧸ N),
      (∀ g h i, L (g * h) i = L g i + of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) * L h i) ∧
      (∀ g, ∀ n ∈ K, L (g * n) = L g) ∧
      (∀ g, ∑ i, L g i * (of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N (x i)) - 1) =
        of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) - 1) ∧
      (∀ χ : G →* Multiplicative (ZMod l), IsOpen ((χ.ker : Subgroup G) : Set G) → ∀ g,
        ∑ i, Multiplicative.toAdd (χ (x i)) * aug (L g i) = Multiplicative.toAdd (χ g)) := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hQ : Nat.card (G ⧸ N) = l ^ k := hk
  haveI : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hQ]; exact pow_ne_zero _ hl.ne_zero)
  haveI : Finite ((G ⧸ N) →₀ ZMod l) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  haveI : Finite (MonoidAlgebra (ZMod l) (G ⧸ N)) := Finite.of_equiv _ coeffEquiv.symm
  have hA : Nat.card (MonoidAlgebra (ZMod l) (G ⧸ N)) = l ^ Nat.card (G ⧸ N) := by
    rw [Nat.card_congr coeffEquiv, Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun,
      Nat.card_zmod]
  haveI : Finite (Vec l (G ⧸ N) d) := Finite.of_equiv _ Multiplicative.ofAdd
  let P := Vec l (G ⧸ N) d ⋊[act] (G ⧸ N)
  haveI : Finite P := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hP : Nat.card P = l ^ (l ^ k * d + k) := by
    rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin,
      hA, hQ, pow_add, pow_mul]
  have hPp : IsPGroup l P := IsPGroup.of_card hP
  obtain ⟨Ψ, hΨo, hΨx⟩ := hx.2 P hPp
    (fun j => (⟨Multiplicative.ofAdd (Pi.single j 1), QuotientGroup.mk' N (x j)⟩ : P))
  have hR : ∀ g, (Ψ g).right = QuotientGroup.mk' N g := by
    intro g
    have := hom_eq hx.1 ((SemidirectProduct.rightHom).comp Ψ) (QuotientGroup.mk' N) (Ψ.ker ⊓ N)
      (by rw [Subgroup.coe_inf]; exact hΨo.inter hNo)
      (fun z hz => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hz).1,
          map_one])
      (fun z hz => by
        rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact (Subgroup.mem_inf.1 hz).2)
      (fun i => by rw [MonoidHom.comp_apply, hΨx]; rfl) g
    exact this
  let L : G → Fin d → MonoidAlgebra (ZMod l) (G ⧸ N) := fun g => Multiplicative.toAdd (Ψ g).left
  have hLm : ∀ g h i, L (g * h) i = L g i + of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) * L h i := by
    intro g h i
    show Multiplicative.toAdd (Ψ (g * h)).left i = _
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, Pi.add_apply, act_apply, hR]
  have hL1 : ∀ i, L 1 i = 0 := by
    intro i
    show Multiplicative.toAdd (Ψ 1).left i = 0
    rw [map_one, SemidirectProduct.one_left, toAdd_one]; rfl
  have hLx : ∀ j, L (x j) = Pi.single j 1 := by
    intro j
    show Multiplicative.toAdd (Ψ (x j)).left = _
    rw [hΨx]; rfl
  have hLK : ∀ g, ∀ n ∈ Ψ.ker, L (g * n) = L g := by
    intro g n hn
    show Multiplicative.toAdd (Ψ (g * n)).left = Multiplicative.toAdd (Ψ g).left
    rw [map_mul, MonoidHom.mem_ker.1 hn, mul_one]
  have hL0 : ∀ n ∈ Ψ.ker, ∀ i, L n i = 0 := by
    intro n hn i
    have := hLK 1 n hn
    rw [one_mul] at this
    rw [this, hL1]
  have hKi : ∃ j, Ψ.ker.index = l ^ j := by
    have h1 : Ψ.ker.index ∣ l ^ (l ^ k * d + k) := by
      rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange Ψ).toEquiv, ← hP]
      exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).1 h1
    exact ⟨j, hj⟩
  have hKN : IsOpen ((Ψ.ker ⊓ N : Subgroup G) : Set G) := by
    rw [Subgroup.coe_inf]; exact hΨo.inter hNo
  let u : Fin d → MonoidAlgebra (ZMod l) (G ⧸ N) := fun i =>
    of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N (x i)) - 1
  let Fx : G → MonoidAlgebra (ZMod l) (G ⧸ N) := fun g => ∑ i, L g i * u i
  have hF : ∀ g h, Fx (g * h) = Fx g + of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) * Fx h := by
    intro g h
    simp only [Fx, hLm, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hF1 : Fx 1 = 0 := by simp [Fx, hL1]
  have hFinv : ∀ g, Fx g⁻¹ = -(of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g⁻¹) * Fx g) := by
    intro g
    have h0 := hF g⁻¹ g
    rw [inv_mul_cancel, hF1] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  let S : Subgroup G :=
    { carrier := {g | Fx g = of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) - 1}
      one_mem' := by
        show Fx 1 = _
        rw [hF1, map_one, map_one, sub_self]
      mul_mem' := fun {a b} ha hb => by
        have ha' : Fx a = _ := ha
        have hb' : Fx b = _ := hb
        show Fx (a * b) = _
        rw [hF, ha', hb', map_mul, map_mul, mul_sub, mul_one]
        abel
      inv_mem' := fun {a} ha => by
        have ha' : Fx a = _ := ha
        show Fx a⁻¹ = _
        rw [hFinv, ha', mul_sub, mul_one, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
          neg_sub] }
  have hFox : ∀ g, Fx g = of (ZMod l) (G ⧸ N) (QuotientGroup.mk' N g) - 1 := by
    intro g
    have := sub_top hx.1 S (Ψ.ker ⊓ N) hKN
      (fun z hz => by
        show Fx z = _
        have hz' := Subgroup.mem_inf.1 hz
        simp only [Fx, hL0 z hz'.1, zero_mul, Finset.sum_const_zero]
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz'.2, map_one, sub_self])
      (fun j => by
        show Fx (x j) = _
        simp [Fx, hLx, u, Pi.single_apply]) g
    exact this
  refine ⟨Ψ.ker, inferInstance, hΨo, hKi, L, hLm, hLK, hFox, ?_⟩
  intro χ hχ g
  let e : G →* Multiplicative (ZMod l) :=
    { toFun := fun g => Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (χ (x i)) * aug (L g i))
      map_one' := by simp [hL1]
      map_mul' := fun g h => by
        simp only [hLm, map_add, aug_of_mul, mul_add, Finset.sum_add_distrib, ofAdd_add] }
  have hauga : ∀ (j i : Fin d),
      aug ((Pi.single j 1 : Fin d → MonoidAlgebra (ZMod l) (G ⧸ N)) i) =
      if i = j then 1 else 0 := by
    intro j i
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, if_pos rfl, aug, lin_one]
    · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]
  have := hom_eq hx.1 e χ (Ψ.ker ⊓ χ.ker)
    (by rw [Subgroup.coe_inf]; exact hΨo.inter hχ)
    (fun z hz => by
      rw [MonoidHom.mem_ker]
      show Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (χ (x i)) * aug (L z i)) = 1
      simp [hL0 z (Subgroup.mem_inf.1 hz).1])
    (fun z hz => (Subgroup.mem_inf.1 hz).2)
    (fun j => by
      show Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (χ (x i)) * aug (L (x j) i)) = _
      simp only [hLx, hauga, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ofAdd_toAdd]) g
  have h2 := congrArg Multiplicative.toAdd this
  exact h2

end FoxDerivativeFromFreeness
end G
end PadicSections
