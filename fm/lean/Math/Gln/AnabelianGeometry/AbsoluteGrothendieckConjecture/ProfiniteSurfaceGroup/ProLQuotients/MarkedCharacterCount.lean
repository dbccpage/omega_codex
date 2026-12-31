import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_comm_triv {A : Type} [CommGroup A] {g n : ℕ} (a b : Fin g → A) (ξ : Fin n → A) :
    rel a b ξ = (List.ofFn ξ).prod := by
  unfold rel
  rw [List.prod_ofFn, Finset.prod_eq_one (fun i _ => by
    rw [mul_right_comm (a i), mul_inv_cancel, one_mul, mul_inv_cancel]), one_mul]

theorem gr_card_sum (A : Type) [Group A] (m : ℕ) :
    Nat.card {ξ : Fin (m + 1) → A // (List.ofFn ξ).prod = 1} = Nat.card (Fin m → A) := by
  refine Nat.card_congr
    { toFun := fun ξ j => ξ.1 j.castSucc
      invFun := fun w => ⟨Fin.snoc w ((List.ofFn w).prod)⁻¹, by
        rw [List.ofFn_succ', List.prod_concat]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact mul_inv_cancel _⟩
      left_inv := fun ξ => Subtype.ext (by
        have h := ξ.2
        rw [List.ofFn_succ', List.prod_concat] at h
        have hl : ξ.1 (Fin.last m) = ((List.ofFn fun j => ξ.1 j.castSucc).prod)⁻¹ :=
          eq_inv_of_mul_eq_one_right h
        show Fin.snoc (fun j => ξ.1 j.castSucc) ((List.ofFn fun j => ξ.1 j.castSucc).prod)⁻¹ = ξ.1
        rw [← hl]
        exact Fin.snoc_init_self ξ.1)
      right_inv := fun w => funext fun j => by simp [Fin.snoc_castSucc] }

theorem gr_mark_count (p : ℕ) [Fact p.Prime] {F1 : Type} [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] {g1 n1 : ℕ} (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1) (h : MarkSys p α1 β1 y) :
    Nat.card (locallyConstantZModChars p F1) = p ^ (2 * g1 + n1 - 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  obtain ⟨m, rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by have := h.1; omega⟩
  have hpg := isPGroup_multiplicative_zmod_prime p
  let f : locallyConstantZModChars p F1 → (Fin g1 → Multiplicative (ZMod p)) × (Fin g1 → Multiplicative (ZMod p)) ×
      {ξ : Fin (m + 1) → Multiplicative (ZMod p) // (List.ofFn ξ).prod = 1} := fun χ =>
    (fun i => (χ : F1 →* Multiplicative (ZMod p)) (α1 i), fun i => (χ : F1 →* Multiplicative (ZMod p)) (β1 i),
      ⟨fun c => (χ : F1 →* Multiplicative (ZMod p)) (y c), by
        rw [← gr_comm_triv (fun i => (χ : F1 →* Multiplicative (ZMod p)) (α1 i))
          (fun i => (χ : F1 →* Multiplicative (ZMod p)) (β1 i)), ← gr_map_rel, h.2.2.1, map_one]⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro χ χ' hχ
      simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hχ
      obtain ⟨ha, hb, hc⟩ := hχ
      have hr : rel (fun i => (χ : F1 →* Multiplicative (ZMod p)) (α1 i))
          (fun i => (χ : F1 →* Multiplicative (ZMod p)) (β1 i)) (fun c => (χ : F1 →* Multiplicative (ZMod p)) (y c)) = 1 := by
        rw [← gr_map_rel, h.2.2.1, map_one]
      obtain ⟨t, -, hu⟩ := h.2.2.2 _ hpg _ _ _ hr
      have e1 := hu χ.1 ⟨χ.2, fun i => rfl, fun i => rfl, fun c => rfl⟩
      have e2 := hu χ'.1 ⟨χ'.2, fun i => (congrFun ha i).symm, fun i => (congrFun hb i).symm,
        fun c => (congrFun hc c).symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨a, b, ξ, hξ⟩
      have hr : rel a b ξ = 1 := by rw [gr_comm_triv, hξ]
      obtain ⟨t, ⟨ht, hta, htb, htc⟩, -⟩ := h.2.2.2 _ hpg a b ξ hr
      exact ⟨⟨t, ht⟩, Prod.ext (funext hta) (Prod.ext (funext htb) (Subtype.ext (funext htc)))⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, gr_card_sum]
  simp only [Nat.card_fun, Nat.card_fin, gr_card_A]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
