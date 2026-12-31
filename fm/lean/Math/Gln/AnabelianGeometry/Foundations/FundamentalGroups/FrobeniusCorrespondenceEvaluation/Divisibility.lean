import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FieldSizeExponents
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

theorem rootsFieldUnitsOrderDvdAtFrobenius_holds : RootsFieldUnitsOrderDvdAtFrobenius := by
  classical
  intro p l _ hl hpl K _ D _ e1 he1 m b n x W hx hFr
  have hp : p.Prime := Fact.out
  haveI hfin : Finite (rootsField D.Om l b) := ConstantFieldTowerCard.finite_rootsField₂ (D := D) hp hl hpl b
  letI : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  obtain ⟨a, ha, hQ⟩ := ConstantFieldTowerCard.exists_Qb_eq_prime_pow (D := D) hp hl hpl b
  have hcardF : Fintype.card (rootsField D.Om l b) = p ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact hQ
  have hkF : ∀ y : rootsField D.Om l b, (y : D.Om) ∈ algebraicConstants p D := by
    intro y
    refine ⟨a, ha, ?_⟩
    have := FiniteField.pow_card y
    rw [hcardF] at this
    exact_mod_cast congrArg Subtype.val this
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (rootsField D.Om l b)ˣ)
  have hord : orderOf g = Qb l D b - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card]
    rfl
  set c : D.Om := ((g : rootsField D.Om l b) : D.Om) with hc_def
  have hck : c ∈ algebraicConstants p D := hkF _
  have hcLa : c ∈ LevelConstants p l D m b := by
    refine ⟨?_, hck⟩
    exact (le_sup_right : rootsField D.Om l b ≤ LevelCompositumField l D m b) (g : rootsField D.Om l b).2
  have hfix : x (e1 c) = e1 c := by
    have hmem : e1 c ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m b) :=
      IntermediateField.subset_adjoin _ _ ⟨c, hcLa, rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hx (e1 c) hmem
  haveI : CharP (Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (Cl (RatFunc (ZMod p)))).injective p
  have hfr : x (e1 c) = e1 c ^ (p ^ n) := ConstantsValuationRigidity.fr_const (p := p) hFr (he1.2.1 hck)
  have hpow : ∀ k : ℕ, e1 (c ^ k) = e1 c ^ k := by
    intro k
    induction k with
    | zero => simpa using he1.2.2.1
    | succ k ih =>
      have hk : c ^ k ∈ algebraicConstants p D := by
        have := hkF ((g : rootsField D.Om l b) ^ k)
        simpa [c] using this
      rw [pow_succ, (he1.2.2.2 _ hk _ hck).2, ih, pow_succ]
  have hck' : c ^ (p ^ n) ∈ algebraicConstants p D := by
    have := hkF ((g : rootsField D.Om l b) ^ (p ^ n))
    simpa [c] using this
  have heq : c ^ (p ^ n) = c := by
    apply he1.1 hck' hck
    rw [hpow, ← hfr, hfix]
  have hgF : (g : rootsField D.Om l b) ^ (p ^ n) = g := by
    apply Subtype.ext
    simpa [c] using heq
  have hn1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have hg1 : g ^ (p ^ n - 1) = 1 := by
    apply Units.ext
    have h0 : (g : rootsField D.Om l b) ≠ 0 := g.ne_zero
    have h2 : (g : rootsField D.Om l b) ^ (p ^ n - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel hn1, hgF, one_mul]
    simpa using mul_right_cancel₀ h0 h2
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hg1

end G
end PadicSections

end
