import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Injectivity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Surjectivity
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {n : ℕ}

theorem exists_selmerCountData [Finite ka] (M S : Finset (B.HPlace ka K)) (P0 : B.HPlace ka K)
    (hS : ∀ P ∈ S, P ∈ M ∧ P ≠ P0 ∧ P0 ∈ M)
    (hdiv : ∀ P ∈ M, ∀ P' ∈ M, ∃ (D Da : B.HDiv ka K) (a : K), a ≠ 0 ∧ B.IsDivOf ka K a Da ∧
      Finsupp.single P 1 - Finsupp.single P' 1 = (n : ℤ) • D + Da) :
    ∃ d : SelmerCountData ka K M n, d.S = S ∧ ∀ x : kaˣ, x ∈ Subgroup.zpowers d.g := by
  have hc : ∀ P : S, ∃ (D Da : B.HDiv ka K) (a : K), a ≠ 0 ∧ B.IsDivOf ka K a Da ∧
      Finsupp.single (P : B.HPlace ka K) 1 - Finsupp.single P0 1 = (n : ℤ) • D + Da := fun P =>
    hdiv P (hS P P.2).1 P0 (hS P P.2).2.2
  choose D Da a ha hDa hsum using hc
  have hDa' : ∀ P : S, Da P =
      Finsupp.single (P : B.HPlace ka K) 1 - Finsupp.single P0 1 - (n : ℤ) • D P :=
    fun P => by rw [hsum P]; abel
  have hx : ∀ x : B.Pic0Tors ka K n, ∃ (h : Kˣ) (Dx : B.DegreeZeroDivisors ka K),
      B.IsDivOf ka K (h : K) ((n : ℤ) • (Dx : B.HDiv ka K)) ∧
        (QuotientAddGroup.mk Dx : B.PicardZero ka K) = x := by
    intro x
    have h1 : n • (x : B.PicardZero ka K) = 0 := x.2
    have hmk : (QuotientAddGroup.mk (x : B.PicardZero ka K).out : B.PicardZero ka K) = x :=
      QuotientAddGroup.out_eq' _
    rw [← hmk, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h1
    obtain ⟨f, hf, hfD⟩ := h1
    refine ⟨Units.mk0 f hf, (x : B.PicardZero ka K).out, ?_, hmk⟩
    have e : ((n • (x : B.PicardZero ka K).out : B.DegreeZeroDivisors ka K) : B.HDiv ka K) =
        (n : ℤ) • ((x : B.PicardZero ka K).out : B.HDiv ka K) := by
      rw [AddSubgroup.coe_nsmul, natCast_zsmul]
    rw [e] at hfD
    simpa using hfD
  choose hxf Dx hhx hDx using hx
  have : Finite kaˣ := Finite.of_injective _ Units.val_injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kaˣ)
  refine ⟨⟨S, fun P => Units.mk0 (a P) (ha P), Da, fun P => ?_, ?_, ?_, g, hxf, Dx, hhx, hDx⟩,
    rfl, hg⟩
  · simpa using hDa P
  · intro P v hv
    have hvP : (P : B.HPlace ka K) ≠ v := fun h => hv (h ▸ (hS P P.2).1)
    have hvP0 : P0 ≠ v := fun h => hv (h ▸ (hS P P.2).2.2)
    rw [hDa' P]
    simp [Finsupp.single_apply, hvP, hvP0]
  · intro P Q
    have hQ0 : P0 ≠ (Q : B.HPlace ka K) := fun h => (hS Q Q.2).2.1 h.symm
    rw [hDa' P]
    by_cases hPQ : P = Q
    · subst hPQ; simp [hQ0]
    · have hne : (P : B.HPlace ka K) ≠ Q := fun h => hPQ (Subtype.ext h)
      simp [Finsupp.single_apply, hne, hQ0, hPQ]

theorem FunctionFieldLFunctionRoots.selmerGroupCardLowerBound_holds : FunctionFieldLFunctionRoots.SelmerGroupCardLowerBound := by
  intro p hp ka K _ _ _ _ _ hK M n norms_le_uniformBound
  obtain ⟨hn0, -, hnq, hdeg1, hdiv, x0, -, hx0⟩ := norms_le_uniformBound
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hF := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hK
  obtain ⟨P0, S, hP0, hS, hMS, hcard⟩ : ∃ (P0 : B.HPlace ka K) (S : Finset (B.HPlace ka K)),
      P0.deg = 1 ∧ (∀ P ∈ S, P ∈ M ∧ P ≠ P0 ∧ P0 ∈ M) ∧ (∀ v ∈ M, v ∈ S ∨ v = P0) ∧
        S.card = M.card - 1 := by
    rcases M.eq_empty_or_nonempty with hM | ⟨P0, hP0⟩
    · exact ⟨x0, ∅, hx0, by simp, by simp [hM], by simp [hM]⟩
    · refine ⟨P0, M.erase P0, hdeg1 P0 hP0, fun P hP =>
        ⟨Finset.mem_of_mem_erase hP, Finset.ne_of_mem_erase hP, hP0⟩, fun v hv => ?_,
        Finset.card_erase_of_mem hP0⟩
      by_cases h : v = P0
      · exact Or.inr h
      · exact Or.inl (Finset.mem_erase.2 ⟨h, hv⟩)
  obtain ⟨d, hdS, hgen⟩ := exists_selmerCountData (n := n) M S P0 hS hdiv
  have hMS' : ∀ v ∈ M, v ∈ d.S ∨ v = P0 := hdS ▸ hMS
  have hinj := selmerCountMap_injective hK hB.1 hB.2.2.2.2.1 hn0 hnq d hgen
  have hsurj := selmerCountMap_surjective hB hn0 d hgen P0 hP0 hMS'
  have : Finite (B.PicardZero ka K) := finite_pic0_of_finP hF
  have hbij : Function.Bijective (SelmerCountMap d) := ⟨hinj, hsurj⟩
  refine ⟨Finite.of_surjective _ hsurj, le_of_eq ?_⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  have hSc : Nat.card d.S = M.card - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hdS, hcard]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hSc]
  ring

end G
end PadicSections
