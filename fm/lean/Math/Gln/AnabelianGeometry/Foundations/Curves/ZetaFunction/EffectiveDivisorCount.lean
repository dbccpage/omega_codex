import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm

noncomputable section
namespace PadicSections
namespace G
namespace InvariantEffectiveDivisorCount
open AbsoluteGrothendieck.ClassGroupPTorsion

variable {X : Type}

theorem degree_finsupp_add (a b : X →₀ ℤ) : dg (a + b) = dg a + dg b := by
  unfold dg; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem degree_finsupp_sub (a b : X →₀ ℤ) : dg (a - b) = dg a - dg b := by
  have h := degree_finsupp_add (a - b) b
  rw [sub_add_cancel] at h
  linarith

theorem zt (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) [Finite (InvariantDegreeZeroClasses τ Pr)]
    (hpr : ∀ E ∈ Pr, dg E = 0) (D1 : X →₀ ℤ) (hD1 : Inv τ D1) (hd1 : dg D1 = 1) (n : ℕ)
    (hfin : (Eff τ n).Finite) (K : X →₀ ℤ) (hK : Inv τ K) (hdK : dg K = n) (w u v : ℤ)
    (hyp : ∀ E : X →₀ ℤ, Inv τ E → dg E = n →
      (E - K ∈ Pr → ({E' | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr}.ncard : ℤ) * w = u) ∧
      (E - K ∉ Pr → ({E' | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr}.ncard : ℤ) * w = v)) :
    ((Eff τ n).ncard : ℤ) * w = (Nat.card (InvariantDegreeZeroClasses τ Pr) : ℤ) * v + (u - v) := by
  classical
  have : Fintype (InvariantDegreeZeroClasses τ Pr) := Fintype.ofFinite _
  set f : (X →₀ ℤ) → (X →₀ ℤ) ⧸ Pr := fun E => QuotientAddGroup.mk (E - n • D1) with hf
  set S := hfin.toFinset with hS
  set T : Finset ((X →₀ ℤ) ⧸ Pr) :=
    (Finset.univ : Finset (InvariantDegreeZeroClasses τ Pr)).map (Function.Embedding.subtype _) with hT
  have hmemT : ∀ b, b ∈ T ↔ b ∈ InvariantDegreeZeroClasses τ Pr := by
    intro b
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨c, rfl⟩; exact c.2
    · intro hb; exact ⟨⟨b, hb⟩, rfl⟩
  have hdn : dg (n • D1) = n := by rw [zetaNorm_degree_nsmul, hd1, mul_one]
  have hfT : ∀ E, Inv τ E → dg E = n → f E ∈ T := by
    intro E hE hd
    rw [hmemT]
    refine AddSubgroup.mem_map.2 ⟨E - n • D1, ⟨fun x => ?_, ?_⟩, rfl⟩
    · simp only [Finsupp.sub_apply, Finsupp.smul_apply, hE x, hD1 x]
    · rw [degree_finsupp_sub, hd, hdn, sub_self]
  have hST : ∀ E ∈ S, f E ∈ T := by
    intro E hE
    rw [hS, Set.Finite.mem_toFinset] at hE
    exact hfT E hE.2.1 hE.2.2
  have hcard := Finset.card_eq_sum_card_fiberwise hST
  have exists_place_above₆ : ∀ b ∈ T, ((S.filter fun E => f E = b).card : ℤ) * w =
      v + if b = f K then u - v else 0 := by
    intro b hb
    rw [hmemT] at hb
    obtain ⟨F, ⟨hFi, hF0⟩, rfl⟩ := AddSubgroup.mem_map.1 hb
    set G := F + n • D1 with hG
    have hGi : Inv τ G := fun x => by
      simp only [hG, Finsupp.add_apply, Finsupp.smul_apply, hFi x, hD1 x]
    have hGd : dg G = n := by rw [hG, degree_finsupp_add, hF0, hdn, zero_add]
    have hset : ((S.filter fun E => f E = QuotientAddGroup.mk' Pr F : Finset (X →₀ ℤ)) :
        Set (X →₀ ℤ)) = {E' | 0 ≤ E' ∧ Inv τ E' ∧ E' - G ∈ Pr} := by
      ext E
      simp only [Finset.coe_filter, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hf,
        QuotientAddGroup.mk'_apply, Eff]
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have e : E - n • D1 - F = E - G := by rw [hG]; abel
      rw [e]
      constructor
      · rintro ⟨⟨h0, hi, -⟩, hp⟩; exact ⟨h0, hi, hp⟩
      · rintro ⟨h0, hi, hp⟩
        refine ⟨⟨h0, hi, ?_⟩, hp⟩
        have := hpr _ hp
        rw [degree_finsupp_sub, hGd] at this
        linarith
    have hnc : ((S.filter fun E => f E = QuotientAddGroup.mk' Pr F).card : ℤ) =
        ({E' | 0 ≤ E' ∧ Inv τ E' ∧ E' - G ∈ Pr}.ncard : ℤ) := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hnc]
    have hiff : G - K ∈ Pr ↔ QuotientAddGroup.mk' Pr F = f K := by
      rw [hf, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
      have e : F - (K - n • D1) = G - K := by rw [hG]; abel
      rw [e]
    by_cases hc : G - K ∈ Pr
    · rw [if_pos (hiff.1 hc), (hyp G hGi hGd).1 hc]; ring
    · rw [if_neg (fun h => hc (hiff.2 h)), (hyp G hGi hGd).2 hc]; ring
  rw [Set.ncard_eq_toFinset_card _ hfin, ← hS, hcard]
  push_cast
  rw [Finset.sum_mul, Finset.sum_congr rfl exists_place_above₆, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq' T (f K), if_pos (hfT K hK hdK)]
  have hTc : T.card = Nat.card (InvariantDegreeZeroClasses τ Pr) := by
    rw [hT, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [hTc, nsmul_eq_mul]

end InvariantEffectiveDivisorCount
end G
end PadicSections
