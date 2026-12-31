import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.Injectivity

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration Classical

theorem adaptedNormalWords_holds : AdaptedNormalWords := by
  intro p _ hp g hg κ hκ w n N hw hnN
  have hg1 : 1 ≤ g := by omega
  refine ⟨exists_normal_mk_fromAdaptedLetters_eq p g hg κ hκ w n N hw hnN, fun s hs =>
    ⟨fun h0 => ?_, fun h => mk_adapted_eq_zero_of_mem_wordWeightFiltration p g w n N κ s h⟩⟩
  let Φ : NormalWordCoeffs p g hg1 w n → SurfaceWordRing p g w n := fun t =>
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (NormalCoeffLift p g hg1 w n t)))
  have hphi : ∀ s' : IntWordComb (SL g), (∀ l ∈ s'.support, SNormal hg1 l) →
      Φ (NormalCoeffReduction p g hg1 w n s') = SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s')) := by
    intro s' hs'
    have e : NormalCoeffLift p g hg1 w n (NormalCoeffReduction p g hg1 w n s') =
        s' + (NormalCoeffLift p g hg1 w n (NormalCoeffReduction p g hg1 w n s') - s') := by abel
    simp only [Φ]
    rw [e, wordCombToFreeAlgebra_add, map_add, map_add,
      mk_adapted_eq_zero_of_mem_wordWeightFiltration p g w n N κ _ (normalCoeffLift_reduction_sub_mem p g hg1 w n hw s' hs'), add_zero]
  have hsurj : Function.Surjective Φ := fun q => by
    obtain ⟨s', hs', rfl⟩ := exists_normal_mk_fromAdaptedLetters_eq p g hg κ hκ w n N hw hnN q
    exact ⟨_, hphi s' hs'⟩
  have hinj := mk_normalCoeffLift_injective p g hg1 w n hp hw
  have : Finite (SurfaceWordRing p g w n) := Finite.of_surjective Φ hsurj
  have hbij := hsurj.bijective_of_nat_card_le (Nat.card_le_card_of_injective _ hinj)
  let t0 : NormalWordCoeffs p g hg1 w n := fun l => ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩
  have hlift0 : NormalCoeffLift p g hg1 w n t0 = 0 := by
    ext l; rw [normalCoeffLift_apply]; split_ifs <;> simp [t0]
  have h00 : Φ t0 = 0 := by
    simp only [Φ]; rw [hlift0]; simp [wordCombToFreeAlgebra]
  have hred : NormalCoeffReduction p g hg1 w n s = t0 := hbij.1 ((hphi s hs).trans (h0.trans h00.symm))
  intro l
  have hw' : listWeight (fun _ : SL g => w) l = w * l.length := by simp [listWeight, mul_comm]
  rw [hw']
  by_cases hl : l ∈ ShortNormalWords g hg1 w n
  · have hpos : (0 : ℤ) < ((p ^ (n - w * l.length) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos _
    have h1 := congrArg Fin.val (congrFun hred ⟨l, hl⟩)
    simp only [NormalCoeffReduction, t0] at h1
    have h2 : s l % ((p ^ (n - w * l.length) : ℕ) : ℤ) = 0 := by
      have := Int.emod_nonneg (s l) hpos.ne'; omega
    have := Int.dvd_of_emod_eq_zero h2
    push_cast at this
    exact this
  · by_cases hn : n ≤ w * l.length
    · rw [show n - w * l.length = 0 by omega, pow_zero]; exact one_dvd _
    · have : s l = 0 := by
        by_contra h'
        exact hl ((mem_shortNormalWords_iff g hg1 w n hw l).mpr ⟨hs l (Finsupp.mem_support_iff.mpr h'), by omega⟩)
      rw [this]; exact dvd_zero _

end MagnusRankThree
end PadicSections
