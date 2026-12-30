import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.CharacterPowerStatements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem glue_vc_comp {G H : Type} [Group G] [Group H] (f : G →* H) (φ : H → ℂ) (h : IsVirtualCharacter₂ φ) :
    IsVirtualCharacter₂ (fun g => φ (f g)) := by
  obtain ⟨a, b, ρ₁, ρ₂, hφ⟩ := h
  exact ⟨a, b, ρ₁.comp f, ρ₂.comp f, fun g => hφ (f g)⟩

theorem glue_vc_zero (hR : VirtualCharactersFormRing) {G : Type} [Group G] : IsVirtualCharacter₂ (fun _ : G => (0 : ℂ)) := by
  obtain ⟨h1, hs, hn⟩ := hR G
  have := (hs _ _ h1 (hn _ h1)).1
  convert this using 1
  funext g; simp

theorem glue_vc_congr {G : Type} [Group G] {φ ψ : G → ℂ} (h : IsVirtualCharacter₂ φ) (e : ∀ g, φ g = ψ g) :
    IsVirtualCharacter₂ ψ := by
  have : φ = ψ := funext e
  exact this ▸ h

theorem glue_vc_sum (hR : VirtualCharactersFormRing) {G : Type} [Group G] {ι : Type} (s : Finset ι) (φ : ι → G → ℂ)
    (h : ∀ i ∈ s, IsVirtualCharacter₂ (φ i)) : IsVirtualCharacter₂ (fun g => ∑ i ∈ s, φ i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using glue_vc_zero hR (G := G)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have := ((hR G).2.1 _ _ h1 h2).1
    refine glue_vc_congr this ?_
    intro g; simp [Finset.sum_insert ha]

theorem glue_good_dvd {k : Type} [Field k] {N M : ℕ} {t : k → ℂ} (h : Good N t) (hd : M ∣ N) :
    Good M t := by
  obtain ⟨c, rfl⟩ := hd
  refine ⟨fun x y hx hy => h.1 x y ?_ ?_, fun x y hx hy => h.2 x y ?_ ?_⟩ <;>
    simp [pow_mul, *]

theorem glue_card_lt {G : Type} [Group G] [Finite G] (H : Subgroup G) (h : H ≠ ⊤) :
    Nat.card H < Nat.card G :=
  lt_of_le_of_ne (Subgroup.card_le_card_group H) (fun e => h (Subgroup.eq_top_of_card_eq H e))

end GreenBrauerCharacters
end G
end PadicSections

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem glue_inj (hR : VirtualCharactersFormRing) (hI : InductionPreservesVirtualCharacters) (hF : FrobeniusInductionFormula) (hB : BrauerInductionNilpotent) (hC : LClass) (h1 : L1)
    (hP : LpRed) (hT : NilpotentCoprimeRepCases) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (t : k → ℂ) :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∀ (m : ℕ) (U : G →* Matrix.GeneralLinearGroup (Fin m) k), Good (Nat.card G) t → IsVirtualCharacter₂ (tf t U) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro G _ _ hn m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro U hg
  have ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G →
      ∀ (m' : ℕ) (V : H →* Matrix.GeneralLinearGroup (Fin m') k), Good (Nat.card H) t → IsVirtualCharacter₂ (tf t V) :=
    fun H _ _ hlt m' V hV => ihn _ (hn ▸ hlt) H rfl m' V hV
  have res : ∀ E : Subgroup G, E ≠ ⊤ → IsVirtualCharacter₂ (tf t (U.comp E.subtype)) := fun E hE =>
    ih E (glue_card_lt E hE) m _ (glue_good_dvd hg (Subgroup.card_subgroup_dvd_card E))
  by_cases hnil : Group.IsNilpotent G
  · by_cases hp : p ∣ Nat.card G
    · obtain ⟨H, hH, π, hπ⟩ := hP p k G m t U hp
      exact glue_vc_congr (glue_vc_comp π _ (res H hH)) (fun g => (hπ g).symm)
    · rcases hT p k G m t U hp hg with hm | ⟨m₁, m₂, U₁, U₂, hp₁, hp₂, hs, he⟩ | hker |
          ⟨K, hK, m', V, hV⟩
      · exact h1 k G m t U hg hm
      · have := ((hR G).2.1 _ _ (ihm m₁ (by omega) U₁ hg) (ihm m₂ (by omega) U₂ hg)).1
        exact glue_vc_congr this (fun g => by simp [he g])
      · have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup U.ker
        have h1k := (Subgroup.one_lt_card_iff_ne_bot U.ker).2 hker
        have hpos : 0 < Nat.card G := Nat.card_pos
        have hlt : Nat.card (G ⧸ U.ker) < Nat.card G := by
          rcases Nat.eq_zero_or_pos (Nat.card (G ⧸ U.ker)) with h0 | h0
          · omega
          · nlinarith
        have hQ := ih (G ⧸ U.ker) hlt m (QuotientGroup.lift U.ker U le_rfl)
          (glue_good_dvd hg (Subgroup.card_quotient_dvd_card U.ker))
        exact glue_vc_congr (glue_vc_comp (QuotientGroup.mk' U.ker) _ hQ) (fun g => rfl)
      · exact glue_vc_congr (hI G K _ (ih K (glue_card_lt K hK) m' V
          (glue_good_dvd hg (Subgroup.card_subgroup_dvd_card K)))) (fun g => (hV g).symm)
  · obtain ⟨n', E, φ, hEn, hφ, hsum⟩ := hB G
    have hne : ∀ i, E i ≠ ⊤ := fun i hEi => hnil (Group.isNilpotent_top.mp (hEi ▸ hEn i))
    have hcl : ∀ x g : G, tf t U (x * g * x⁻¹) = tf t U g := hC k G m t U
    have key : ∀ g, (∑ i ∈ Finset.univ, inducedClassFunction₂ (E i) (fun h => tf t U h * φ i h) g) = tf t U g := by
      intro g
      rw [← mul_one (tf t U g), ← hsum g, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hF G (E i) _ (φ i) hcl g)
    refine glue_vc_congr (glue_vc_sum hR Finset.univ _ (fun i _ => hI G (E i) _ ?_)) key
    exact ((hR (E i)).2.1 _ _ (res (E i) (hne i)) (hφ i)).2

end GreenBrauerCharacters
end G
end PadicSections

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem glue_vc_int (hR : VirtualCharactersFormRing) {G : Type} [Group G] (c : ℤ) : IsVirtualCharacter₂ (fun _ : G => (c : ℂ)) := by
  obtain ⟨h1, hs, hn⟩ := hR G
  induction c using Int.induction_on with
  | zero => simpa using glue_vc_zero hR (G := G)
  | succ i ih => exact glue_vc_congr (hs _ _ ih h1).1 (fun g => by simp)
  | pred i ih => exact glue_vc_congr (hs _ _ ih (hn _ h1)).1 (fun g => by simp; ring)

theorem glue_vc_poly (hR : VirtualCharactersFormRing) {G : Type} [Group G] (F : ℕ → G → ℂ) (hF : ∀ i, IsVirtualCharacter₂ (F i))
    (Q : MvPolynomial ℕ ℤ) :
    IsVirtualCharacter₂ (fun g => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i g) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact glue_vc_congr (glue_vc_int hR c) (fun g => by rw [MvPolynomial.eval₂_C]; simp)
  | add P Q hP hQ => exact glue_vc_congr ((hR G).2.1 _ _ hP hQ).1 (fun g => by simp)
  | mul_X P i hP => exact glue_vc_congr ((hR G).2.1 _ _ hP (hF i)).2 (fun g => by simp)

theorem glue_t_prod {k : Type} [Field k] {N : ℕ} {t : k → ℂ} (ht : Good N t) (S : Multiset k)
    (hS : ∀ x ∈ S, x ^ N = 1) (hne : S ≠ 0) : t S.prod = (S.map t).prod ∧ S.prod ^ N = 1 := by
  induction S using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a S ih =>
    have ha : a ^ N = 1 := hS a (Multiset.mem_cons_self a S)
    by_cases h0 : S = 0
    · subst h0; simp [ha]
    · obtain ⟨ih1, ih2⟩ := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx)) h0
      refine ⟨?_, ?_⟩
      · rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ht.1 a _ ha ih2, ih1]
      · rw [Multiset.prod_cons, mul_pow, ha, ih2, one_mul]

theorem glue_green (hR : VirtualCharactersFormRing) (hI : InductionPreservesVirtualCharacters) (hF : FrobeniusInductionFormula) (hB : BrauerInductionNilpotent) (hC : LClass) (h1 : L1)
    (hP : LpRed) (hT : NilpotentCoprimeRepCases) (hG : LGood1) (hNw : NewtonIdentitiesPosPowerSum) (hCp : ExteriorPowerEigenvalues₂) (hRP : LRootPow) : Green := by
  intro p _ k _ _ _ G _ _ m U te
  have hN : 0 < Nat.card G := Nat.card_pos
  obtain ⟨t, ht, a, ha1, ha⟩ := hG p k te (Nat.card G) hN
  obtain ⟨Q, hQ⟩ := hNw a ha1
  choose m' W hW using fun i => hCp k G m U i
  let F : ℕ → G → ℂ := fun i g => ((((U g).1 : Matrix (Fin m) (Fin m) k).charpoly.roots).map t).esymm i
  have hFv : ∀ i, IsVirtualCharacter₂ (F i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      exact glue_vc_congr (hR G).1 (fun g => by simp [F, Multiset.esymm])
    · refine glue_vc_congr (glue_inj hR hI hF hB hC h1 hP hT p k t _ G rfl _ (W i) ht) ?_
      intro g
      simp only [tf, hW i g, F, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl (fun S hS => ?_)
      have hS' := Multiset.mem_powersetCard.1 hS
      have hne : S ≠ 0 := by
        intro h0; rw [h0] at hS'; simp at hS'; omega
      exact (glue_t_prod ht S (fun x hx => hRP k G m U g x (Multiset.mem_of_le hS'.1 hx)) hne).1
  refine glue_vc_congr (glue_vc_poly hR F hFv Q) ?_
  intro g
  rw [← hQ, tf, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun x hx => (ha x (hRP k G m U g x hx)).symm)

end GreenBrauerCharacters
end G
end PadicSections
