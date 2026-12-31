import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.KummerMapEquivariance

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

theorem mem_Lf_of_mem_Omm (l : ℕ) (D : HE.Datum K) {m b : ℕ} {x : D.Om} (hx : x ∈ D.Omm m) :
    x ∈ HE.LevelCompositumField l D m b := (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m b) hx

theorem primaryPartCharacterFamily_val (p l : ℕ) (hl : l.Prime) (D : HE.Datum K) {io : D.Om → HE.Cl K}
    {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D)
    {m b : ℕ} (hb : 1 ≤ b) {x : D.Om} (hx : x ∈ HE.LevelCompositumField l D m b) (hx0 : x ≠ 0) {g : HE.GK K}
    (hg : g ∈ HE.GLa l D m b) :
    let v := ch m b x g ^ lpE l D b
    v ≠ 0 ∧ v ^ (l ^ padicValNat l (HE.Qb l D b - 1)) = 1 ∧
      ((primaryPartCharacterFamily l D ch m x b g : (HE.Cl K)ˣ) : HE.Cl K) = v := by
  intro v
  have hQ1 : ch m b x g ^ (HE.Qb l D b - 1) = 1 := (hKo.2.1 m b hb x hx hx0).2.2.1 g hg
  have hev : lpE l D b * l ^ padicValNat l (HE.Qb l D b - 1) = HE.Qb l D b - 1 :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  have hvl : v ^ (l ^ padicValNat l (HE.Qb l D b - 1)) = 1 := by
    show (ch m b x g ^ lpE l D b) ^ _ = 1
    rw [← pow_mul, hev, hQ1]
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hvl; exact zero_ne_one hvl
  exact ⟨hv0, hvl, guard_val l hv0 _ hvl⟩

theorem near (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D)
    (M : ℕ) : IsOpen ((D.Km M).fixingSubgroup : Set (HE.GK K)) ∧
      (1 : HE.GK K) ∈ ((D.Km M).fixingSubgroup : Set (HE.GK K)) ∧
      ∀ g ∈ ((D.Km M).fixingSubgroup : Set (HE.GK K)), g ∈ HE.barPart (K := K) p ⊤ →
        ∀ b, g ∈ HE.GLa l D M b := by
  haveI := (hR.2.1.2.2.2.2.2.2.2.1 M).1
  exact ⟨(D.Km M).fixingSubgroup_isOpen, one_mem _, fun g hg hgb b => primePowerRoots_aux p l hp hl hpl D b hg hgb⟩

theorem mk_primaryPartCharacterFamily_level_indep (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K)
    (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K} {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K}
    (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D) {m m' : ℕ} (hmm : m ≤ m') {x : D.Om}
    (hx : x ∈ D.Omm m) (hx0 : x ≠ 0) :
    (QuotientGroup.mk (primaryPartCharacterFamily l D ch m x) : FamiliesModLocallyTorsion K p l) = QuotientGroup.mk (primaryPartCharacterFamily l D ch m' x) := by
  obtain ⟨hU, h1, hnear⟩ := near p l hp hl hpl D hR m'
  refine mk_eq_of p l 1 le_rfl _ hU h1 fun b hb g hg hgb => ?_
  have hg' := hnear g hg hgb b
  have hgm : g ∈ HE.GLa l D m b := by
    have hle : D.Km m ≤ D.Km m' := hR.2.1.2.2.2.2.2.2.1 hmm
    rw [HE.GLa, IntermediateField.fixingSubgroup_sup] at hg' ⊢
    exact ⟨IntermediateField.fixingSubgroup_le hle hg'.1, hg'.2⟩
  have hlev := hKo.2.2.2.2.1 m b m' b hb hmm le_rfl x (mem_Lf_of_mem_Omm l D hx) hx0 g hg'
  rw [Nat.div_self (hQ b).1, pow_one] at hlev
  rw [pow_one, pow_one]
  show primaryPartCharacterFamily l D ch m x b g = primaryPartCharacterFamily l D ch m' x b g
  simp only [primaryPartCharacterFamily, hlev]

theorem primaryPartCharacterFamily_const_mem (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (hpl : p ≠ l)
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K}
    {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D)
    {m : ℕ} {c : D.Om} (hc : c ∈ D.Omm m) (hck : c ∈ HE.algebraicConstants p D) (hc0 : c ≠ 0) :
    primaryPartCharacterFamily l D ch m c ∈ LocallyTorsionFamilies K p l := by
  obtain ⟨hU, h1, hnear⟩ := near p l hp hl hpl D hR m
  refine ⟨1, le_rfl, _, hU, h1, fun b hb g hg hgb => ?_⟩
  have hio := hKo.1
  have h0k : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hio0 : io 0 = 0 := by
    have := (hio.2.2.2.1 0 h0k 0 h0k).1
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hioc : io c ≠ 0 := by
    rw [← hio0]; exact fun h => hc0 (hio.1 hck h0k h)
  have hiok : io c ∈ HE.kSet (K := K) p := hio.2.1 hck
  set w := rt l D b (io c)
  have hw := chosenRoot_pow l D b (hQ b).1 (io c)
  have hwk : w ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, h⟩ := hiok
    exact exists_pow_pow_eq_self_of_pow p hp _ _ (hQ b).1 ⟨n, hn, by rw [hw]; exact h⟩
  have hw0 : w ≠ 0 := by
    intro h0; apply hioc; rw [← hw]; show w ^ _ = 0; rw [h0, zero_pow (hQ b).1.ne']
  have hgla := hnear g hg hgb b
  have hcst := hKo.2.2.2.2.2 m b hb c (mem_Lf_of_mem_Omm l D hc) hck hc0 g hgla w hw
  rw [hgb.2 w hwk, div_self hw0] at hcst
  rw [pow_one]
  show KummerCharacterFamilies.guard l (ch m b c g ^ lpE l D b) = 1
  rw [hcst, one_pow]; exact guard_one l

def mOf (D : HE.Datum K) (hall : ∀ x : D.Om, ∃ m, x ∈ D.Omm m) (x : D.Om) : ℕ :=
  Classical.choose (hall x)

theorem mOf_mem (D : HE.Datum K) (hall : ∀ x : D.Om, ∃ m, x ∈ D.Omm m) (x : D.Om) :
    x ∈ D.Omm (mOf D hall x) := Classical.choose_spec (hall x)

theorem mk_primaryPartCharacterFamily_mul (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K)
    (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K} {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K}
    (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D) {M : ℕ} {x y : D.Om} (hx : x ∈ D.Omm M)
    (hy : y ∈ D.Omm M) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (QuotientGroup.mk (primaryPartCharacterFamily l D ch M (x * y)) : FamiliesModLocallyTorsion K p l) =
      QuotientGroup.mk (primaryPartCharacterFamily l D ch M x) * QuotientGroup.mk (primaryPartCharacterFamily l D ch M y) := by
  rw [← QuotientGroup.mk_mul]
  obtain ⟨hU, h1, hnear⟩ := near p l hp hl hpl D hR M
  refine mk_eq_of p l 1 le_rfl _ hU h1 fun b hb g hg hgb => ?_
  have hgla := hnear g hg hgb b
  obtain ⟨a0, al, av⟩ := primaryPartCharacterFamily_val p l hl D hKo hQ hb (mem_Lf_of_mem_Omm l D hx) hx0 hgla
  obtain ⟨c0, cl, cv⟩ := primaryPartCharacterFamily_val p l hl D hKo hQ hb (mem_Lf_of_mem_Omm l D hy) hy0 hgla
  have hm := hKo.2.2.1 M b hb x (mem_Lf_of_mem_Omm l D hx) y (mem_Lf_of_mem_Omm l D hy) hx0 hy0 g hgla
  rw [pow_one, pow_one]
  show KummerCharacterFamilies.guard l (ch M b (x * y) g ^ lpE l D b) = primaryPartCharacterFamily l D ch M x b g * primaryPartCharacterFamily l D ch M y b g
  rw [hm, mul_pow]
  refine guard_eq l (mul_ne_zero a0 c0) (padicValNat l (HE.Qb l D b - 1)) ?_ _ ?_
  · rw [mul_pow, al, cl, one_mul]
  · simp only [Subgroup.coe_mul, Units.val_mul]
    rw [av, cv]

end KummerTwistRatio
end G
end PadicSections
