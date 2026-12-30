import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.TorsionEffectivePoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements PadicSections.G.PDivisionStatements

def PrimeToPTorsionFamily : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ c : C.Dv, (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) → c.deg = (C.g : ℤ) →
    ∃ S : Set C.Dv, S.Infinite ∧ (∀ D ∈ S, D.deg = (C.g : ℤ) ∧ C.ℓ D = 1 ∧
      ∃ n : ℕ, ¬ p ∣ n ∧ (n : ℤ) • (D - c) ∈ B.Prin Ω C.F) ∧
      ∀ D ∈ S, ∀ D' ∈ S, D - D' ∈ B.Prin Ω C.F → D = D'

def EffPt : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    ∀ c D : C.Dv, (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) → D - c ∈ B.DegreeZeroDivisors Ω C.F → C.ℓ D = 1 →
    (∃ n : ℕ, ¬ p ∣ n ∧ (n : ℤ) • (D - c) ∈ B.Prin Ω C.F) →
    ∃ E : C.Dv, 0 ≤ E ∧ E - D ∈ B.Prin Ω C.F ∧ (∀ V ∈ E.support, C.IsRationalPointOver (k0 k k Ω) V) ∧
      C.ℓ E = 1 ∧ E.deg = D.deg

theorem le_deg {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (hF : B.IsFunField Ω F)
    {E : B.HDiv Ω F} (hE : 0 ≤ E) (V : B.HPlace Ω F) : E V ≤ E.deg := by
  have h1 : E.deg = E.sum fun _ n => n := by
    unfold B.HDiv.deg
    refine Finsupp.sum_congr fun W _ => ?_
    rw [(PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1 W]
    simp
  rw [h1, Finsupp.sum]
  by_cases hV : V ∈ E.support
  · exact Finset.single_le_sum (f := fun W => E W) (fun W _ => hE W) hV
  · rw [Finsupp.notMem_support_iff.1 hV]
    exact Finset.sum_nonneg fun W _ => hE W

theorem infinitelyManyUniqueEffectiveDivisors_of (hT : PrimeToPTorsionFamily) (hP : EffPt) : InfinitelyManyUniqueEffectiveDivisors := by
  intro p k Ω _ _ _ hp hU C hC hg c hc hcd
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨S, hSi, hS, hSinj⟩ := hT p k Ω hp hU C hC hg c hc hcd
  have hE : ∀ D : S, ∃ E : C.Dv, 0 ≤ E ∧ E - D ∈ B.Prin Ω C.F ∧
      (∀ V ∈ E.support, C.IsRationalPointOver (k0 k k Ω) V) ∧ C.ℓ E = 1 ∧ E.deg = (D : C.Dv).deg := by
    intro D
    obtain ⟨hd, hl, hn⟩ := hS D D.2
    have h0 : (D : C.Dv) - c ∈ B.DegreeZeroDivisors Ω C.F := by
      show B.degHom Ω C.F ((D : C.Dv) - c) = 0
      rw [map_sub]
      show B.HDiv.deg (D : C.Dv) - B.HDiv.deg c = 0
      rw [hd, hcd, sub_self]
    exact hP p k Ω hp hU C hC c D hc h0 hl hn
  choose Ef hEf using hE
  have hinj : Function.Injective Ef := by
    intro D D' h
    have h1 := (hEf D).2.1
    have h2 := (hEf D').2.1
    rw [h] at h1
    have : (D : C.Dv) - D' ∈ B.Prin Ω C.F := by
      have := sub_mem h2 h1
      rwa [show Ef D' - (D' : C.Dv) - (Ef D' - D) = (D : C.Dv) - D' by abel] at this
    exact Subtype.ext (hSinj D D.2 D' D'.2 this)
  have : Infinite S := hSi.to_subtype
  refine ⟨Set.range Ef, Set.infinite_range_of_injective hinj, ?_⟩
  rintro E ⟨D, rfl⟩
  obtain ⟨h0, hpr, hpt, hl, hdeg⟩ := hEf D
  obtain ⟨hd, -, n, hn, hnD⟩ := hS D D.2
  refine ⟨h0, fun V => ?_, hpt, by rw [hdeg, hd], hl, n, hn, ?_⟩
  · have := le_deg hC.1 h0 V
    rwa [hdeg, hd] at this
  · have := add_mem (AddSubgroup.zsmul_mem _ hpr (n : ℤ)) hnD
    rwa [← smul_add, show Ef D - (D : C.Dv) + ((D : C.Dv) - c) = Ef D - c by abel] at this

end PadicSections.G.TorsionEffectivePoints
