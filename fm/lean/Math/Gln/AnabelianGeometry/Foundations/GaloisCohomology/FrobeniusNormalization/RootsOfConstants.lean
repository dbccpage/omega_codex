import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.PowerRelationReduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FrobeniusFixedField
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Constants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G
namespace RootsOfConstants

open HE Polynomial

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem root_fix [Fact p.Prime] [CharP (Cl K) p] (hl : l.Prime) (hpl : p ≠ l) (b : ℕ) {x : Cl K}
    (hx : x ^ (l ^ b) = 1) : x ∈ kSet (K := K) p := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_on_rootsField p l (Fact.out) hl hpl b (F := Cl K)
  exact ⟨N, hN, h x (Subfield.subset_closure hx)⟩

theorem mem_levelGroup_of_fix_constants [Fact p.Prime] [CharP (Cl K) p] (hl : l.Prime) (hpl : p ≠ l) {M b : ℕ}
    {g : GK K} (hg : g ∈ (D.Km M).fixingSubgroup) (hc : ∀ a ∈ kSet (K := K) p, g a = a) :
    g ∈ GLa l D M b := by
  unfold GLa
  rw [IntermediateField.fixingSubgroup_sup]
  refine ⟨hg, ?_⟩
  show g ∈ (adjRoots (K := K) l b).fixingSubgroup
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, adjRoots,
    IntermediateField.adjoin_le_iff]
  intro x hx
  rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
  intro h hh
  have hgx : g ∈ MulAction.stabilizer (GK K) x := hc x (root_fix hl hpl b hx)
  exact (Subgroup.zpowers_le.2 hgx) hh

theorem GLa_antitone (hO : OmAx l D) {m M b : ℕ} (hm : m ≤ M) : GLa l D M b ≤ GLa l D m b :=
  IntermediateField.fixingSubgroup_antitone (sup_le_sup_right (hO.2.2.2.2.2.2.1 hm) _)

theorem character_eq_of_level_le {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : EmbeddingWithCharacters p l D io ch)
    {m' M b : ℕ} (hb : 1 ≤ b) (hm : m' ≤ M) (hQ : 0 < Qb l D b - 1) {x : D.Om}
    (hx : x ∈ D.Omm m') (hx0 : x ≠ 0) {g : GK K} (hg : g ∈ GLa l D M b) :
    ch M b x g = ch m' b x g := by
  have := hKo.2.2.2.2.1 m' b M b hb hm le_rfl x (le_sup_left (a := D.Omm m') hx) hx0 g hg
  rwa [Nat.div_self hQ, pow_one] at this

theorem inv_mem [Fact p.Prime] {x : Cl K} (hx : x ∈ kSet (K := K) p) : x⁻¹ ∈ kSet (K := K) p := by
  obtain ⟨N, hN, h⟩ := hx
  exact ⟨N, hN, by rw [inv_pow, h]⟩

theorem constantAutPair_inv [Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si')
    {x : Cl K} (hx : x ∈ kSet (K := K) p) (hx0 : x ≠ 0) : si x⁻¹ = (si x)⁻¹ := by
  have e := (h.2.2.2.2 x hx x⁻¹ (inv_mem hx)).2
  rw [mul_inv_cancel₀ hx0, h.2.2.2.1] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem autK_map_zpow [Fact p.Prime] [CharP (Cl K) p] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si')
    {x : Cl K} (hx : x ∈ kSet (K := K) p) (hx0 : x ≠ 0) (n : ℤ) : si (x ^ n) = si x ^ n := by
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact TwistFrobeniusPower.autK_map_pow h hx n
  · rw [zpow_negSucc, zpow_negSucc, constantAutPair_inv h (pow_of_mem_kSet p hx _) (pow_ne_zero _ hx0),
      TwistFrobeniusPower.autK_map_pow h hx]

theorem constantAutPair_inj [Fact p.Prime] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si') {x y : Cl K}
    (hx : x ∈ kSet (K := K) p) (hy : y ∈ kSet (K := K) p) (e : si x = si y) : x = y := by
  rw [← (h.2.2.1 x hx).2, ← (h.2.2.1 y hy).2, e]

theorem root_const [hp : Fact p.Prime] [CharP (Cl K) p] {w a : Cl K} {N : ℕ} (hN : 0 < N)
    (hw : w ^ N = a) (ha : a ∈ kSet (K := K) p) : w ∈ kSet (K := K) p := by
  letI : Algebra (ZMod p) (Cl K) := ZMod.algebra _ _
  have ha' : a ∈ (algebraicClosure (ZMod p) (Cl K)).toSubfield := (ConstantSubfieldClosure.mem_iff p a).1 ha
  refine (ConstantSubfieldClosure.mem_iff p w).2 (ConstantSubfieldClosure.closed p w ?_)
  refine ⟨X ^ N - C ⟨a, ha'⟩, monic_X_pow_sub_C _ hN.ne', ?_⟩
  simp [hw]
  exact sub_self a

end RootsOfConstants
end G
end PadicSections
