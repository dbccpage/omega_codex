import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.MinpolyDegree
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.FrobeniusFixedFinite

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsAdjoinFixed

open Polynomial ConstantFieldMinpoly ConstantsMinpolyDegree ConstantExtensionMembership

theorem adjoin_fix {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (N : ℕ) (A : Subfield L) (hA : ∀ a ∈ A, a ^ (p ^ N) = a) (s : Set L)
    (hs : ∀ z ∈ s, z ^ (p ^ N) = z) {w : L} (hw : w ∈ IntermediateField.adjoin A s) :
    w ^ (p ^ N) = w := by
  have hle : IntermediateField.adjoin A s ≤
      (RingHom.eqLocusField (iterateFrobenius L p N) (RingHom.id L)).toIntermediateField (K := A)
        (fun a => hA a.1 a.2) :=
    IntermediateField.adjoin_le_iff.mpr hs
  exact hle hw

end ConstantsAdjoinFixed

namespace KummerReductionSourceData

open Polynomial ConstantFieldMinpoly ConstantsMinpolyDegree ConstantExtensionMembership ConstantsAdjoinFixed

theorem constantExtensionConstants_proof : ConstantExtensionConstants := by
  intro p hp K' _ K2 k _ _ hk hch hff hfd r n hcard hrn hn x hx hxm'
  obtain ⟨m, hm, hxm⟩ := hxm'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (HE.Cl K') p := (RingHom.charP_iff_charP (constantsEmbedding₂ K2 k) p).mp hch
  haveI : Fintype k := Fintype.ofFinite k
  obtain ⟨k0, hk0⟩ : ∃ k0 : Subfield (HE.Cl K'), k0 = (constantsEmbedding₂ K2 k).fieldRange := ⟨_, rfl⟩
  have hk0B : k0 ≤ K2.toSubfield := by
    intro a ha
    rw [hk0] at ha
    obtain ⟨t, rfl⟩ := RingHom.mem_fieldRange.mp ha
    exact (algebraMap k K2 t).2
  have hBk : ∀ M : ℕ, 1 ≤ M → ∀ c ∈ K2.toSubfield, c ^ (p ^ M) = c → c ∈ k0 := by
    intro M hM c hc hcp
    have hq : 1 < p ^ M := Nat.one_lt_pow (by omega) hp.one_lt
    have ha : (⟨c, hc⟩ : K2) ^ (p ^ M) = ⟨c, hc⟩ := Subtype.ext (by simpa using hcp)
    have halg : IsAlgebraic k (⟨c, hc⟩ : K2) :=
      ⟨X ^ (p ^ M) - X, FiniteField.X_pow_card_sub_X_ne_zero k hq, by simp [ha]⟩
    obtain ⟨t, ht⟩ := hff.2.2 _ halg
    rw [hk0]
    exact RingHom.mem_fieldRange.mpr ⟨t, by
      show ((algebraMap k K2 t : K2) : HE.Cl K') = c
      rw [ht]⟩
  have hk0n : ∀ a ∈ k0, a ^ (p ^ n) = a := by
    intro a ha
    rw [hk0] at ha
    obtain ⟨t, rfl⟩ := RingHom.mem_fieldRange.mp ha
    obtain ⟨j, rfl⟩ := hrn
    have hc : Fintype.card k = p ^ r := by rw [← Nat.card_eq_fintype_card]; exact hcard
    rw [← map_pow, pow_mul, ← hc, FiniteField.pow_card_pow]
  haveI : Finite k0 := by
    refine Finite.of_surjective (fun t : k => (⟨constantsEmbedding₂ K2 k t, by
      rw [hk0]; exact RingHom.mem_fieldRange.mpr ⟨t, rfl⟩⟩ : k0)) ?_
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hk0] at hy'
    obtain ⟨t, rfl⟩ := RingHom.mem_fieldRange.mp hy'
    exact ⟨t, rfl⟩
  have hn1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have hm1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨S, hS⟩ : ∃ S : Set (HE.Cl K'), S = {z | z ^ (p ^ n) = z} := ⟨_, rfl⟩
  have hSmem : ∀ z, z ∈ S ↔ z ^ (p ^ n) = z := by intro z; rw [hS]; rfl
  have hSfin : S.Finite := hS ▸ finite_setOf_pow_pow_eq_self p n hn1
  haveI : Finite S := hSfin.to_subtype
  haveI : Finite (insert x S : Set (HE.Cl K')) := (hSfin.insert x).to_subtype
  have hEfd : FiniteDimensional k0 (IntermediateField.adjoin k0 S) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz =>
      isIntegral_of_pow_eq_self k0 (p ^ n) hn1 z ((hSmem z).mp hz))
  have hFfd : FiniteDimensional k0 (IntermediateField.adjoin k0 (insert x S)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rcases hz with rfl | hz
      · exact isIntegral_of_pow_eq_self k0 (p ^ m) hm1 z hxm
      · exact isIntegral_of_pow_eq_self k0 (p ^ n) hn1 z ((hSmem z).mp hz))
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot k0 (IntermediateField.adjoin k0 S)
  obtain ⟨α', hα'⟩ :=
    Field.exists_primitive_element_of_finite_bot k0 (IntermediateField.adjoin k0 (insert x S))
  have hβE : IntermediateField.adjoin k0 {(α : HE.Cl K')} = IntermediateField.adjoin k0 S := by
    have h := IntermediateField.lift_adjoin_simple k0 (IntermediateField.adjoin k0 S) α
    rw [hα, IntermediateField.lift_top] at h
    exact h.symm
  have hγF : IntermediateField.adjoin k0 {(α' : HE.Cl K')} =
      IntermediateField.adjoin k0 (insert x S) := by
    have h := IntermediateField.lift_adjoin_simple k0 (IntermediateField.adjoin k0 (insert x S)) α'
    rw [hα', IntermediateField.lift_top] at h
    exact h.symm
  have hβT : (α : HE.Cl K') ^ (p ^ n) = α :=
    adjoin_fix p n k0 hk0n S (fun z hz => (hSmem z).mp hz) α.2
  have hγT : (α' : HE.Cl K') ^ (p ^ (n * m)) = α' :=
    adjoin_fix p (n * m) k0
      (fun a ha => pow_pow_mul_eq_self_monoid p n a (hk0n a ha) m) (insert x S) (fun z hz => by
        rcases hz with rfl | hz
        · rw [mul_comm]; exact pow_pow_mul_eq_self_monoid p m z hxm n
        · exact pow_pow_mul_eq_self_monoid p n z ((hSmem z).mp hz) m) α'.2
  have hSZ1 : S ⊆ IntermediateField.adjoin K2.toSubfield {(α : HE.Cl K')} := by
    intro z hz
    have hzE : z ∈ IntermediateField.adjoin k0 {(α : HE.Cl K')} := by
      rw [hβE]; exact IntermediateField.subset_adjoin k0 S hz
    exact mem_of_mem_adjoin_subfield_of_subset hk0B _ _
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ _)) hzE
  have hxZ1 : x ∈ IntermediateField.adjoin K2.toSubfield {(α : HE.Cl K')} :=
    mem_of_K3 K2 p n _ (hS ▸ hSZ1) hx
  have hγZ1 : (α' : HE.Cl K') ∈ IntermediateField.adjoin K2.toSubfield {(α : HE.Cl K')} :=
    mem_of_mem_adjoin_subfield_of_subset hk0B (insert x S) _ (Set.insert_subset hxZ1 hSZ1) α'.2
  have hEF : IntermediateField.adjoin k0 S ≤ IntermediateField.adjoin k0 (insert x S) :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert x S)
  have hβZ2 : (α : HE.Cl K') ∈ IntermediateField.adjoin K2.toSubfield {(α' : HE.Cl K')} := by
    have h1 : (α : HE.Cl K') ∈ IntermediateField.adjoin k0 {(α' : HE.Cl K')} := by
      rw [hγF]; exact hEF α.2
    exact mem_of_mem_adjoin_subfield_of_subset hk0B _ _
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ _)) h1
  have hZ : IntermediateField.adjoin K2.toSubfield {(α : HE.Cl K')} =
      IntermediateField.adjoin K2.toSubfield {(α' : HE.Cl K')} :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hβZ2)
      (IntermediateField.adjoin_simple_le_iff.mpr hγZ1)
  have hdβ := natDegree_minpoly_eq_of_frobenius_fixed p k0 K2.toSubfield hk0B hBk n hn _ hβT
  have hdγ := natDegree_minpoly_eq_of_frobenius_fixed p k0 K2.toSubfield hk0B hBk (n * m)
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) _ hγT
  have hq2 : 1 < p ^ (n * m) := Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) hp.one_lt
  have h1 : Module.finrank k0 (IntermediateField.adjoin k0 S) =
      Module.finrank K2.toSubfield (IntermediateField.adjoin K2.toSubfield {(α : HE.Cl K')}) := by
    have e := congrArg (fun E : IntermediateField k0 (HE.Cl K') => Module.finrank k0 E) hβE
    rw [← e, IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_self k0 _ hn1 _ hβT),
      IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_self K2.toSubfield _ hn1 _ hβT), hdβ]
  have h2 : Module.finrank k0 (IntermediateField.adjoin k0 (insert x S)) =
      Module.finrank K2.toSubfield (IntermediateField.adjoin K2.toSubfield {(α' : HE.Cl K')}) := by
    have e := congrArg (fun E : IntermediateField k0 (HE.Cl K') => Module.finrank k0 E) hγF
    rw [← e, IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_self k0 _ hq2 _ hγT),
      IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_self K2.toSubfield _ hq2 _ hγT), hdγ]
  have hEq : IntermediateField.adjoin k0 S = IntermediateField.adjoin k0 (insert x S) :=
    IntermediateField.eq_of_le_of_finrank_eq hEF (by rw [h1, h2, hZ])
  have hxE : x ∈ IntermediateField.adjoin k0 S := by
    rw [hEq]; exact IntermediateField.subset_adjoin k0 _ (Set.mem_insert x S)
  exact adjoin_fix p n k0 hk0n S (fun z hz => (hSmem z).mp hz) hxE

end KummerReductionSourceData
end G
end PadicSections
