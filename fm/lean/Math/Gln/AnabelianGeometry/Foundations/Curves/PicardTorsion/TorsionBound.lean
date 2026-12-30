import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.PTorsionBound
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.EffectiveDivisorDegree

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open PadicSections.B

theorem torsionCount_U5b (g : ℤ) : U5b g := by
  intro K F _ _ _ hK hk hF hg N hN
  have g0 : 0 ≤ g := PadicSections.Y.genus_nonneg_of_isAlgClosed₃ hF hg
  have hgn : IsGenus K F ((g.toNat : ℕ) : ℤ) := by rwa [Int.toNat_of_nonneg g0]
  have hq : ∀ q : ℕ, q.Prime →
      Finite (Pic0Tors K F q) ∧ Nat.card (Pic0Tors K F q) ≤ q ^ (2 * g.toNat) := by
    intro q hp
    by_cases h0 : (q : K) = 0
    · have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).2 h0
      obtain ⟨f, c⟩ := card_picZero_pTorsion_le_pow_genus K F q hp hk hF g.toNat hgn
      exact ⟨f, c.trans (Nat.pow_le_pow_right hp.pos (by omega))⟩
    · obtain ⟨f, c⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure K F hk hF g.toNat hgn q hp.one_lt.le h0
      exact ⟨f, c.le⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h1 : N = 1
    · subst h1
      have hs : Subsingleton (Pic0Tors K F 1) := ⟨fun a b => by
        apply Subtype.ext
        have ha : (1 : ℕ) • (a : PicardZero K F) = 0 := a.2
        have hb : (1 : ℕ) • (b : PicardZero K F) = 0 := b.2
        rw [one_smul] at ha hb
        rw [ha, hb]⟩
      refine ⟨Finite.of_subsingleton, ?_⟩
      rw [one_pow]
      exact le_of_eq (Nat.card_eq_one_iff_unique.2 ⟨hs, ⟨0⟩⟩)
    · have hp := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd N
      have hM : 1 ≤ N / N.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
      have hlt : N / N.minFac < N := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨fM, cM⟩ := ih _ hlt hM
      obtain ⟨fq, cq⟩ := hq _ hp
      have hmul := card_torsion_mul_le (Pic0Tors K F) (fun _ _ => Iff.rfl) N.minFac (N / N.minFac) fq fM
      rw [Nat.mul_div_cancel' hdvd] at hmul
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      calc Nat.card (Pic0Tors K F N.minFac) * Nat.card (Pic0Tors K F (N / N.minFac))
          ≤ N.minFac ^ (2 * g.toNat) * (N / N.minFac) ^ (2 * g.toNat) := Nat.mul_le_mul cq cM
        _ = N ^ (2 * g.toNat) := by rw [← mul_pow, Nat.mul_div_cancel' hdvd]

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem torsionCount_U5h (g : ℤ) (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) (h5 : U5 g S pl) :
    U5h g S pl := by
  intro hstd hk hS hA3
  have H := h5 hstd hS hA3
  refine ⟨fun N hN => (H N hN).1.2 (Filter.Eventually.of_forall fun i => ?_), fun N hN => ?_⟩
  · have := (hstd i).1
    exact picZero_divisible (k i) (L i) (hk i) (hstd i).2.1 N hN
  · have hb : ∀ i, Nat.card (Pic0Tors (k i) (L i) N) ∈
        Finset.Icc 1 (N ^ (2 * g.toNat)) := by
      intro i
      obtain ⟨hf, hc⟩ := torsionCount_U5b g (k i) (L i) (hstd i).1 (hk i) (hstd i).2.1
        (hstd i).2.2 N hN
      have : 0 < Nat.card (Pic0Tors (k i) (L i) N) := Nat.card_pos (α := Pic0Tors (k i) (L i) N)
      exact Finset.mem_Icc.2 ⟨this, hc⟩
    have hU : (⋃ c ∈ (Finset.Icc 1 (N ^ (2 * g.toNat)) : Set ℕ),
        {i | Nat.card (Pic0Tors (k i) (L i) N) = c}) ∈ U := by
      have : (⋃ c ∈ (Finset.Icc 1 (N ^ (2 * g.toNat)) : Set ℕ),
          {i | Nat.card (Pic0Tors (k i) (L i) N) = c}) = Set.univ := by
        ext i
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨_, hb i, rfl⟩
      rw [this]
      exact Filter.univ_mem
    obtain ⟨c, hc, hcU⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 hU
    have hc1 : 1 ≤ c := (Finset.mem_Icc.1 hc).1
    have hcard := (H N hN).2 c hcU
    exact Nat.finite_of_card_ne_zero (by omega)

end UltralimitFunctionField
end G
end PadicSections
