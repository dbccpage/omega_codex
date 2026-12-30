import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusAtLevels
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.Valuations.SamePlace.ConjugatePlace
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.TameRelation
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.Level

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDivisibleDegrees

open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem ne_top (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p))
    (hC : IsCorrespondenceDatum p l D io ch t m e1 MD) {s : ValuationSubring (Cl K)} {ta : GK K}
    {W : ValuationSubring (RatFuncZModClosure p)} (hs : IsInertiaSylowGenerator l D m s ta) (hW : CServes p l D e1 t m ta W) :
    s ≠ ⊤ := by
  intro hs0
  obtain ⟨x, hx1, -, hx0, -⟩ := hW
  have hI : InertAt ta ⊤ := hs0 ▸ hs.2.1
  have ht1 : ta = 1 := InertiaFrobeniusRelation.top_one ta hI
  have hmem : ((1 : (D.Km m).fixingSubgroup), x) ∈ MD.CC := by
    rw [hC.2.1.1]
    show (((1 : (D.Km m).fixingSubgroup) : GK K), x) ∈ PartnerPairLimitSetLevelZero p D e1 t m
    rw [Subgroup.coe_one, ← ht1]
    exact hx0
  exact hx1 (hC.2.1.2.1.one x hmem)

theorem side (hl : l.Prime) (hpl : p ≠ l) [CharP (Cl K) p] (hO : OmAx l D)
    (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) (t : D.Om) (m : ℕ)
    (e1 : D.Om → RatFuncZModClosure p) (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (RatFuncZModGaloisGroup p))
    (hC : IsCorrespondenceDatum p l D io ch t m e1 MD) (hN4 : ProLInertiaInProcyclicClosure (K := K) p l)
    (hSD : ∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W →
      ∀ m' b, m ≤ m' → 1 ≤ b → ∀ ph ∈ GLa l D m' b, ∀ n, Fr p ph s n →
      ∀ ta1 ∈ GLa l D m' b, InertAt ta1 s → IsProLElement l ta1 → ph * ta1 * ph⁻¹ = ta1 ^ (p ^ n) →
      ∀ e, 1 ≤ e → ta ^ e ∈ closure (Subgroup.zpowers ta1 : Set (GK K)) →
      ∀ x : RatFuncZModGaloisGroup p, x ≠ 1 → InertAt x W → (ta ^ e, x) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b →
        ∃ y, (ph, y) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧ CKeeps y W)
    {s : ValuationSubring (Cl K)} {ta : GK K} {W : ValuationSubring (RatFuncZModClosure p)}
    (hs : IsInertiaSylowGenerator l D m s ta) (hW : CServes p l D e1 t m ta W) (m' : ℕ) (hm : m ≤ m') :
    ∃ n, 1 ≤ n ∧ ∀ b, 1 ≤ b → ∀ N, 1 ≤ N → n ∣ N → orderOf (p : ZMod (l ^ b)) ∣ N →
      ∃ ph ∈ GLa l D m' b, Fr p ph s N ∧
        ∃ y, (ph, y) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b ∧ CKeeps y W := by
  have hp : p.Prime := Fact.out
  have := (hO.2.2.2.2.2.2.2.1 m').1
  have := (hO.2.2.2.2.2.2.2.1 m').2
  have hy := pow_factorial_finrank_mem_fixingSubgroup (D.Km m') ta
  set E := (Module.finrank K (D.Km m')).factorial with hE
  have hE1 : 1 ≤ E := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hyI : InertAt (ta ^ E) s := absGaloisInertiaSubgroup_pow hs.2.1 E
  have hyL : IsProLElement l (ta ^ E) := PlaceStabilizerPowers.proL_pow hs.2.2.1 E
  have hst := ne_top p l D io ch t m e1 MD hC hs hW
  have hHo : IsOpen (((D.Km m').fixingSubgroup : Subgroup (GK K)) : Set (GK K)) :=
    IntermediateField.fixingSubgroup_isOpen _
  obtain ⟨ta1, hta1H, hta1I, hta1L, hcl, ph, hphH, n, hF, hconj⟩ :=
    hN4 _ hHo s hst _ hy hyI hyL
  refine ⟨n, hF.1, ?_⟩
  intro b hb N hN1 hnN hoN
  obtain ⟨k, rfl⟩ := hnN
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hN1
    · omega⟩
  have hFk : Fr p (ph ^ (j + 1)) s (n * (j + 1)) := frobenius_pow_succ hF j
  have hphk : ph ^ (j + 1) ∈ GLa l D m' b :=
    FrobeniusInertiaLevels.mem_GLa_of_fixes_rootsOfUnity (Subgroup.pow_mem _ hphH _) (FrobeniusInertiaLevels.frob_root hp hFk b hl hpl hoN)
  have hta1b : ta1 ∈ GLa l D m' b :=
    FrobeniusInertiaLevels.mem_GLa_of_fixes_rootsOfUnity hta1H (FrobeniusInertiaLevels.inert_root hp hl hpl hta1I b)
  have monoidHom_eq_of_eq_conj : ph ^ (j + 1) * ta1 * (ph ^ (j + 1))⁻¹ = ta1 ^ (p ^ (n * (j + 1))) := by
    rw [FrobeniusInertiaLevels.conj_iter ph ta1 (p ^ n) hconj (j + 1), ← pow_mul]
  have hW0 := hW
  obtain ⟨x, hx1, hxI, -, hxe⟩ := hW
  obtain ⟨e, he, hee⟩ := hxe m' b hm
  have hpair : (ta ^ (e * E), x ^ (e * E)) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' b := by
    have := (hC.2.2.1 m' b hm).2.2.2.2 (ta ^ e) (x ^ e) ((ta ^ e) ^ E) ((x ^ e) ^ E) (ProfiniteInteger.ofNat E)
      hee (PartnerPowersAtLevels.isProfinitePow_ofNat₃ _ E) (PartnerPowersAtLevels.isProfinitePow_ofNat₃ _ E)
    rwa [← pow_mul, ← pow_mul] at this
  have hcl' : ta ^ (e * E) ∈ closure (Subgroup.zpowers ta1 : Set (GK K)) := by
    rw [mul_comm, pow_mul]
    exact FrobeniusInertiaLevels.closure_pow hcl e
  have hxne : x ^ (e * E) ≠ 1 := by
    intro h
    exact hx1 (hC.2.1.2.1.noTors x (e * E) (Nat.mul_pos (by omega) (by omega)) h)
  have hxI' : InertAt (x ^ (e * E)) W := absGaloisInertiaSubgroup_pow hxI _
  exact ⟨ph ^ (j + 1), hphk, hFk, hSD s ta W hs hW0 m' b hm hb (ph ^ (j + 1)) hphk (n * (j + 1)) hFk
    ta1 hta1b hta1I hta1L monoidHom_eq_of_eq_conj (e * E) (Nat.mul_pos (by omega) (by omega)) hcl' (x ^ (e * E)) hxne hxI'
    hpair⟩

end FrobeniusDivisibleDegrees
end G
end PadicSections

end
