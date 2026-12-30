import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

theorem rootsField_mono₂ (F : Type) [Field F] (l : ℕ) {b b' : ℕ} (h : b ≤ b') :
    rootsField F l b ≤ rootsField F l b' := by
  apply Subfield.closure_mono
  intro x hx
  obtain ⟨q, hq⟩ := pow_dvd_pow l h
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [hq, pow_mul, hx, one_pow]

theorem partnerLevelGroup_shrinks : C3Mono := by
  intro p l _ K _ D e1 m b b' hbb' σ hσ
  have hk : LevelConstants p l D m b ⊆ LevelConstants p l D m b' := fun c hc =>
    ⟨(sup_le_sup_left (rootsField_mono₂ D.Om l hbb') _) hc.1, hc.2⟩
  have hadj := IntermediateField.adjoin.mono (RatFunc (ZMod p)) _ _ (Set.image_mono (f := e1) hk)
  exact (mem_fixingSubgroup_iff _).mpr fun y hy => (mem_fixingSubgroup_iff _).mp hσ y (hadj hy)

theorem mem_kSet_of_pow_prime_pow_eq_one {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {K : Type} [Field K]
    (b : ℕ) (x : Cl K) (hx : x ^ (l ^ b) = 1) : x ∈ kSet (K := K) p := by
  have hcop : Nat.Coprime p (l ^ b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes (Fact.out : p.Prime) hl).mpr hpl)
  have hpos : 0 < l ^ b := pow_pos hl.pos _
  refine ⟨Nat.totient (l ^ b), Nat.totient_pos.mpr hpos, ?_⟩
  have hmod := Nat.ModEq.pow_totient hcop
  have hdvd : l ^ b ∣ p ^ Nat.totient (l ^ b) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).mp hmod.symm
  obtain ⟨q, hq⟩ := hdvd
  have h1 : x ^ (p ^ Nat.totient (l ^ b) - 1) = 1 := by rw [hq, pow_mul, hx, one_pow]
  calc x ^ (p ^ Nat.totient (l ^ b)) = x ^ (p ^ Nat.totient (l ^ b) - 1 + 1) := by
        rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    _ = x := by rw [pow_succ, h1, one_mul]

theorem geometricPartInEveryLevelGroup_holds : GeometricPartInEveryLevelGroup := by
  intro p l _ hl hpl K _ _ D m b b' g hg
  refine ⟨?_, hg.2⟩
  have key : ∀ E : IntermediateField K (Cl K),
      g ∈ E.fixingSubgroup ↔ E ≤ IntermediateField.fixedField (Subgroup.zpowers g) := fun E => by
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le]
  show g ∈ (D.Km m ⊔ adjRoots (K := K) l b').fixingSubgroup
  rw [key, sup_le_iff]
  constructor
  · exact le_trans le_sup_left ((key _).mp hg.1)
  · rw [adjRoots, IntermediateField.adjoin_le_iff]
    intro x hx
    have hgx : g ∈ MulAction.stabilizer (GK K) x := hg.2 x (mem_kSet_of_pow_prime_pow_eq_one hl hpl b' x hx)
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro h hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact (MulAction.mem_stabilizer_iff).mp (Subgroup.zpow_mem _ hgx n)

theorem levels_roots : C3Roots := by
  intro l hl K _ D hOm k
  refine ⟨k, fun b hkb => ?_⟩
  by_cases hfin : Finite (rootsField D.Om l b)
  · haveI := Fintype.ofFinite (rootsField D.Om l b)
    classical
    obtain ⟨z, hz⟩ := hOm.1 b
    have hmem : z ∈ rootsField D.Om l b := Subfield.subset_closure hz.pow_eq_one
    have hz0 : (⟨z, hmem⟩ : rootsField D.Om l b) ≠ 0 := by
      intro h
      exact hz.ne_zero (pow_ne_zero _ hl.ne_zero) (congrArg Subtype.val h)
    set u := Units.mk0 (⟨z, hmem⟩ : rootsField D.Om l b) hz0
    have hord : orderOf u = l ^ b := by
      rw [← orderOf_units, Units.val_mk0]
      have h := orderOf_injective ((rootsField D.Om l b).subtype : rootsField D.Om l b →* D.Om)
        Subtype.val_injective ⟨z, hmem⟩
      rw [← h]
      exact hz.eq_orderOf.symm
    have hcard : Nat.card (rootsField D.Om l b) - 1 = Fintype.card (rootsField D.Om l b)ˣ := by
      rw [Fintype.card_units, Nat.card_eq_fintype_card]
    unfold Qb
    rw [hcard]
    exact (pow_dvd_pow l hkb).trans (hord ▸ orderOf_dvd_card)
  · have : Infinite (rootsField D.Om l b) := not_finite_iff_infinite.mp hfin
    unfold Qb
    rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _

end G
end PadicSections

end
