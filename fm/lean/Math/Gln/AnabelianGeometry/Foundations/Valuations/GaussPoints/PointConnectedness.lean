import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.CompositeRingValues

noncomputable section

namespace PadicSections
namespace G

open B

theorem inv_generator_mem_grdB_prime {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (z : F) : z⁻¹ ∈ gaussIntegralClosureInv O z := by
  refine ⟨(generator_mem_grdB O z⁻¹).1, fun W hW => ?_⟩
  have h := hW.2 Polynomial.X (fun i => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem)
    ⟨1, by rw [Polynomial.coeff_X_one, map_one]⟩
  rw [Polynomial.aeval_X] at h
  exact (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])

theorem gaussRingsConnected_holds : GaussRingsConnected := by
  intro k₁ F _ _ _ p O z hset hr I ⟨W1, hW1I, hW1⟩ ⟨W2, hW2I, hW2⟩
  obtain ⟨ι, hι, Wv, Fb, hF, hA, res, hD, -⟩ := GrdDataEx_holds k₁ F p O z hset
  obtain ⟨i1, hi1⟩ := hD.2.2.1 W1 hW1
  obtain ⟨i2, hi2⟩ := hD.2.2.1 W2 hW2
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := GrdNineC_holds k₁ F p O z hset hr ι Wv Fb res hD {i | Wv i ∈ I}
    ⟨i1, show Wv i1 ∈ I from hi1 ▸ hW1I⟩
    ⟨i2, show Wv i2 ∉ I from hi2 ▸ hW2I⟩
  have hker : ∀ i (a : Wv i), res i a = 0 ↔ (Wv i).valuation (a : F) < 1 := fun i => (hD.2.2.2 i).2.1
  have hcomp := fun i => (hD.2.2.2 i).2.2.1
  have hWO : ∀ i, (Wv i).comap (algebraMap k₁ F) = O := fun i => (hD.2.1 i).1
  let U : GrdPt O Fb → ValuationSubring F := fun R =>
    reductionPreimageValuationRing (Wv R.1) (res R.1) (hker R.1) R.2.1
  have hUlt : ∀ R, U R < Wv R.1 := fun R =>
    reductionPreimageValuationRing_lt _ _ (hker R.1) (hD.2.2.2 R.1).1 R.2.1 R.2.2.2
  have hUO : ∀ R, (U R).comap (algebraMap k₁ F) = O := fun R =>
    reductionPreimageValuationRing_comap O _ _ (hker R.1) (hWO R.1) (hcomp R.1) R.2
  have hUE : ∀ R, U R ∈ pointsBelowGaussRings O z := fun R => ⟨hUO R, Wv R.1, hD.2.1 R.1, hUlt R⟩
  have hat : ∀ R b (c : O), hasValueAtPoint (U R) b (c : k₁) ↔ GrdAt O Wv Fb res R.1 R.2 b c := fun R b c =>
    hasValueAtPoint_reductionPreimage_iff O _ _ (hker R.1) (hWO R.1) (hcomp R.1) R.2 b c
  have hcU : ∀ R (c : k₁), c ∈ O ↔ algebraMap k₁ F c ∈ U R := fun R c => by
    rw [← ValuationSubring.mem_comap, hUO R]
  have hfin : ∀ R, GrdFin O z Wv Fb res R → z ∈ U R := by
    rintro R ⟨c, hc⟩
    have h1 := (hat R z c).2 hc
    have hd := ((U R).valuation_le_one_iff _).1 h1.le
    have := add_mem hd ((hcU R c).1 c.2)
    rwa [sub_add_cancel] at this
  have hnfin : ∀ R, ¬ GrdFin O z Wv Fb res R →
      (∀ b ∈ gaussIntegralClosureInv O z, ∃ c, GrdAt O Wv Fb res R.1 R.2 b c) → z ∉ U R := by
    intro R hnf hb hzU
    obtain ⟨c, hc⟩ := hb z⁻¹ (inv_generator_mem_grdB_prime O z)
    have h1 := (hat R z⁻¹ c).2 hc
    have hz0 : z ≠ 0 := fun h0 => by
      have h := (hD.2.1 R.1).2 Polynomial.X (fun i => by
          rw [Polynomial.coeff_X]; split_ifs
          · exact O.one_mem
          · exact O.zero_mem)
        ⟨1, by rw [Polynomial.coeff_X_one, map_one]⟩
      rw [Polynomial.aeval_X, h0, map_zero] at h
      exact zero_ne_one h
    by_cases hc0 : O.valuation (c : k₁) < 1
    · have he : (U R).valuation (algebraMap k₁ F c) < 1 := by
        by_cases hcz : (c : k₁) = 0
        · rw [hcz, map_zero, map_zero]; exact zero_lt_one
        have hcO := (valuation_lt_one_iff_mem_and_inv_notMem₅ O _ hcz).1 hc0
        rw [valuation_lt_one_iff_mem_and_inv_notMem₅ _ _ ((map_ne_zero _).2 hcz), ← map_inv₀, ← hcU, ← hcU]
        exact hcO
      have h2 := Valuation.map_add_lt _ h1 he
      rw [sub_add_cancel] at h2
      have h3 := ((valuation_lt_one_iff_mem_and_inv_notMem₅ _ _ (inv_ne_zero hz0)).1 h2).2
      rw [inv_inv] at h3
      exact h3 hzU
    · have hcz : (c : k₁) ≠ 0 := fun h0 => hc0 (by rw [h0, map_zero]; exact zero_lt_one)
      have hci : (c : k₁)⁻¹ ∈ O := by
        by_contra hn
        exact hc0 ((valuation_lt_one_iff_mem_and_inv_notMem₅ O _ hcz).2 ⟨c.2, hn⟩)
      apply hnf
      refine ⟨⟨_, hci⟩, (hat R z ⟨_, hci⟩).1 ?_⟩
      show (U R).valuation (z - algebraMap k₁ F (c : k₁)⁻¹) < 1
      have hm : (⟨z⁻¹ - algebraMap k₁ F c, ((U R).valuation_le_one_iff _).1 h1.le⟩ : U R) ∈
          IsLocalRing.maximalIdeal (U R) := ((U R).valuation_lt_one_iff _).2 h1
      have hs : -(z * algebraMap k₁ F (c : k₁)⁻¹) ∈ U R := neg_mem (mul_mem hzU ((hcU R _).1 hci))
      have hp := ((U R).valuation_lt_one_iff _).1 (Ideal.mul_mem_left _ ⟨_, hs⟩ hm)
      have hid : -(z * algebraMap k₁ F (c : k₁)⁻¹) * (z⁻¹ - algebraMap k₁ F c) =
          z - algebraMap k₁ F (c : k₁)⁻¹ := by
        have he : algebraMap k₁ F (c : k₁) ≠ 0 := (map_ne_zero _).2 hcz
        rw [map_inv₀]; field_simp; ring
      rw [← hid]; exact hp
  refine ⟨U P, U Q, Wv P.1, Wv Q.1, hUE P, hUE Q, hD.2.1 P.1, hD.2.1 Q.1, hUlt P, hUlt Q, hP, hQ, ?_⟩
  rcases hPQ with ⟨hfP, hfQ, hb⟩ | ⟨hfP, hfQ, hb⟩
  · left
    refine ⟨hfin P hfP, hfin Q hfQ, fun b hbB => ?_⟩
    obtain ⟨c, h1, h2⟩ := hb b hbB
    exact ⟨c, c.2, (hat P b c).2 h1, (hat Q b c).2 h2⟩
  · right
    refine ⟨hnfin P hfP (fun b hb' => ?_), hnfin Q hfQ (fun b hb' => ?_), fun b hbB => ?_⟩
    · obtain ⟨c, h1, -⟩ := hb b hb'
      exact ⟨c, h1⟩
    · obtain ⟨c, -, h2⟩ := hb b hb'
      exact ⟨c, h2⟩
    · obtain ⟨c, h1, h2⟩ := hb b hbB
      exact ⟨c, c.2, (hat P b c).2 h1, (hat Q b c).2 h2⟩

end G
end PadicSections
