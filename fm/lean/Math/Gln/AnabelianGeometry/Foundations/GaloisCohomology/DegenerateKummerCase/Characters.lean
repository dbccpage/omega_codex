import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem kummerCharactersOfElement_holds : KummerCharactersOfElement := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m x hx hx0
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have : Fact l.Prime := ⟨hl⟩
  have hOm : HE.OmAx l D := hR.2.1
  have xL : ∀ c, x ∈ HE.LevelCompositumField l D m c := fun c => (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m c) hx
  have hChF : ∀ c, 1 ≤ c → HE.IsFiniteOrderGaloisCharacter p l D io m c x (ch m c x) :=
    fun c hc => hKo.2.1 m c hc x (xL c) hx0
  have hG := fun c (hc : 1 ≤ c) g hg => mem_levelGroup_of_mem_barPart (D := D) p l hp hl hpl m c hc g hg
  refine ⟨fun c g => if c = 0 then 1 else ch m c x g ^ ((HE.Qb l D c - 1) / l ^ c),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro c g hg
    dsimp only
    split_ifs with hc
    · simp
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc
      rw [← pow_mul, Nat.div_mul_cancel (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm c hc1).2]
      exact (hChF c hc1).2.2.1 g (hG c hc1 g hg)
  · intro c g hg h hh
    dsimp only
    split_ifs with hc
    · simp
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc
      rw [(hChF c hc1).1 g (hG c hc1 g hg) h (hG c hc1 h hh), mul_pow]
  · intro c
    by_cases hc : c = 0
    · exact ⟨⊤, isOpen_univ, fun g _ _ => by simp [hc]⟩
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc
      obtain ⟨N, hN, hN1⟩ := (hChF c hc1).2.1
      refine ⟨N, hN.2.1, fun g _ hgN => ?_⟩
      dsimp only
      rw [if_neg hc, hN1 g hgN, one_pow]
  · intro c s hs g hg
    dsimp only
    split_ifs with hc
    · simp
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc
      have hsx : s • x = x := hOm.2.2.2.2.2.2.2.2.1 m s hs x hx
      have h := hKo.2.2.2.1 m c hc1 x (xL c) hx0 s g (hG c hc1 g hg)
      rw [hsx] at h
      rw [h, map_pow]
  · intro g hg
    rw [kummerKerAtLevel_iff]
    have hcore := fun b hb =>
      kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hg
    constructor
    · intro hK' c hc
      have hc0 : c ≠ 0 := by omega
      dsimp only
      rw [if_neg hc0]
      have h1 := (hcore c hc).1 (hK' c hc)
      obtain ⟨hpos, hdvd⟩ := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm c hc
      have hcv : c ≤ padicValNat l (HE.Qb l D c - 1) := (padicValNat_dvd_iff_le hpos.ne').1 hdvd
      obtain ⟨k, hk⟩ := arith_b _ l c _ hcv pow_padicValNat_dvd hl.pos
      rw [hk, pow_mul, h1, one_pow]
    · intro hX b hb
      apply (hcore b hb).2
      obtain ⟨hpos, hdvd⟩ := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb
      have hbv : b ≤ padicValNat l (HE.Qb l D b - 1) := (padicValNat_dvd_iff_le hpos.ne').1 hdvd
      have hv1 : 1 ≤ padicValNat l (HE.Qb l D b - 1) := by omega
      have hXv := hX _ hv1
      dsimp only at hXv
      rw [if_neg (by omega)] at hXv
      have hlev := hKo.2.2.2.2.1 m b m _ hb le_rfl hbv x (xL b) hx0 g (hG _ hv1 g hg)
      rw [← hlev, ← pow_mul, arith_a _ _ l _ pow_padicValNat_dvd
        (Qb_sub_one_dvd_of_le p l D hp hl hpl b _ hb hbv) hpos hl.pos]
      exact hXv

end G
end PadicSections
