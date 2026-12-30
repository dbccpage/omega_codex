import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ConormPrincipal

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

theorem additiveTranslationCocycle_of_constantPlacesFixed (hC : ConstantPlacesFixed) : AdditiveTranslationCocycle := by
  intro k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE
  obtain ⟨-, -, hcP, hfix, -, -, hdivK, -, hprinK, htor⟩ :=
    hC k K hK Q s hs Om F act eta xP cP hSet
  obtain ⟨-, -, -, -, -, hg0, hgdiv, -, -, hTl, -, -⟩ := hE
  have hn1 : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
  have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have htorn := htor (l ^ c) hn1 hnk
  have hprinF : ∀ D : HDiv k K, D ∈ Prin k K → conDiv cP D ∈ Prin Om F := fun D hD =>
    ConstantDivisorClasses.conDiv_mem_principal cP hdivK hD
  have hDg : (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • E : HDiv Om F) ∈
      Prin Om F := ⟨g, hg0, hgdiv⟩
  have hnD : ∀ σ, (l ^ c) • (HDiv.push (act σ) E - E) ∈ Prin Om F := by
    intro σ
    have h1 := push_mem_Prin (act σ) hDg
    have h2 : HDiv.push (act σ) (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • E) =
        Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • HDiv.push (act σ) E := by
      rw [map_sub, map_sub, map_nsmul, ConstantDivisorClasses.push_single, ConstantDivisorClasses.push_single,
        (hfix σ).2, hcP σ P1]
    rw [h2] at h1
    have h3 := (Prin Om F).sub_mem hDg h1
    have h4 : (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • E) -
        (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c) • HDiv.push (act σ) E) =
        (l ^ c) • (HDiv.push (act σ) E - E) := by rw [smul_sub]; abel
    rwa [h4] at h3
  have hD0 : ∀ σ, HDiv.push (act σ) E - E ∈ DegreeZeroDivisors Om F := by
    intro σ
    change degHom Om F (HDiv.push (act σ) E - E) = 0
    rw [map_sub]
    change HDiv.deg (HDiv.push (act σ) E) - HDiv.deg E = 0
    rw [HDiv.deg_push placeDegreeAutInvariant_holds, sub_self]
  have hex : ∀ σ, ∃ x : Pic0Tors k K (l ^ c),
      (HDiv.push (act σ) E - E - conDiv cP (Tl x : HDiv k K)) ∈ Prin Om F := by
    intro σ
    have hy : (l ^ c) • (QuotientAddGroup.mk ⟨_, hD0 σ⟩ : PicardZero Om F) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, ConstantDivisorClasses.mk_eq_zero_iff]
      exact hnD σ
    obtain ⟨D0, D', hD', hD'y⟩ := htorn _ hy
    have hx : (l ^ c) • (QuotientAddGroup.mk D0 : PicardZero k K) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, ConstantDivisorClasses.mk_eq_zero_iff]
      apply hprinK
      rw [AddSubgroup.coe_nsmul, map_nsmul, ← hD', ← AddSubgroup.coe_nsmul,
        ← ConstantDivisorClasses.mk_eq_zero_iff, QuotientAddGroup.mk_nsmul, hD'y, hy]
    refine ⟨⟨_, hx⟩, ?_⟩
    have h2 : ((D0 : HDiv k K) - (Tl ⟨_, hx⟩ : HDiv k K)) ∈ Prin k K :=
      (ConstantDivisorClasses.mk_eq_iff _ _).1 (hTl ⟨_, hx⟩).1
    have h3 : ((HDiv.push (act σ) E - E) - (D' : HDiv Om F)) ∈ Prin Om F :=
      (ConstantDivisorClasses.mk_eq_iff _ _).1 hD'y
    have h4 := (Prin Om F).add_mem h3 (hprinF _ h2)
    rw [map_sub, ← hD'] at h4
    convert h4 using 1
    abel
  choose T hT using hex
  have huniq : ∀ x x' : Pic0Tors k K (l ^ c),
      (conDiv cP (Tl x : HDiv k K) - conDiv cP (Tl x' : HDiv k K)) ∈ Prin Om F → x = x' := by
    intro x x' h
    rw [← map_sub] at h
    have h2 := (ConstantDivisorClasses.mk_eq_iff (Tl x') (Tl x)).2 (hprinK _ h)
    apply Subtype.ext
    rw [← (hTl x).1, ← (hTl x').1]
    exact h2.symm
  refine ⟨T, fun σ => (hT σ).choose, fun σ τ => ?_, fun σ => (hT σ).choose_spec⟩
  apply huniq
  have hcomp : HDiv.push (act (σ * τ)) E = HDiv.push (act σ) (HDiv.push (act τ) E) :=
    ConstantDivisorClasses.div_push_comp _ _ _ (hSet.2.2.2.1 σ τ) E
  have hsum : ((Tl (T σ + T τ) : HDiv k K) - (Tl (T σ) : HDiv k K) - (Tl (T τ) : HDiv k K)) ∈
      Prin k K := by
    have h1 : (QuotientAddGroup.mk (Tl (T σ) + Tl (T τ)) : PicardZero k K) =
        QuotientAddGroup.mk (Tl (T σ + T τ)) := by
      rw [QuotientAddGroup.mk_add]
      change DegreeZeroClass (Tl (T σ)) + DegreeZeroClass (Tl (T τ)) = DegreeZeroClass (Tl (T σ + T τ))
      rw [(hTl (T σ)).1, (hTl (T τ)).1, (hTl (T σ + T τ)).1, AddSubgroup.coe_add]
    have h2 := (ConstantDivisorClasses.mk_eq_iff _ _).1 h1
    rwa [AddSubgroup.coe_add, ← sub_sub] at h2
  have hA := hT (σ * τ)
  have hB := hT σ
  have hCc := push_mem_Prin (act σ) (hT τ)
  rw [map_sub, map_sub, ConstantDivisorClasses.conDiv_push cP (act σ) (fun P => hcP σ P)] at hCc
  have hS := hprinF _ hsum
  rw [map_sub, map_sub] at hS
  have := (Prin Om F).sub_mem ((Prin Om F).sub_mem ((Prin Om F).add_mem hB hCc) hA) hS
  rw [hcomp] at this
  convert this using 1
  abel


end FrobeniusTraceConstantExtension
end G
end PadicSections
