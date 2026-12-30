import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.InverseOnCoefficients
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6fE
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem Un_symm (ζ : S.K ≃+* S.K) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) {A : Subring S.K} (hA : ∀ x ∈ A, ζ.symm x ∈ A)
    {x : S.K} (hx : Un A x) : Un A (ζ.symm x) := by
  obtain ⟨y, hy, hxy, hn⟩ := hx
  exact ⟨ζ.symm y, hA y hy, by rw [← map_mul, hxy, map_one], (h' y).trans hn⟩

def TransportedTerm (T : Tm E S S') (ζ : S.K ≃+* S.K) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) (hc : ∀ c, ζ (S.C.c c) = S.C.c c)
    (hA : ∀ x ∈ S.C.A, ζ.symm x ∈ S.C.A) (hB : ∀ x ∈ S.C.B, ζ.symm x ∈ S.C.B)
    (hRk : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ.symm x)) : Tm E S S' where
  x := T.x
  y := T.y
  e := T.e
  p := fun i => (ζ.symm (T.p i).1, ζ.symm (T.p i).2)
  m := ζ.symm T.m
  sh := by
    obtain ⟨h1, h2, h3, h4, h5, h6, ⟨t7, h7⟩, ⟨t8, h8⟩⟩ := T.sh
    refine ⟨h1, hA _ h2, hA _ h3, hB _ h4, Un_symm ζ h' hB h5, hB _ h6, ⟨t7, ?_⟩, ⟨t8, ?_⟩⟩
    · rw [← h7, symm_const_of_fix_const ζ hc]
    · rw [← h8, symm_const_of_fix_const ζ hc]
  on := by
    intro i
    obtain ⟨h1, h2, h3, h4, h5⟩ := T.on i
    refine ⟨hRk _ h1, hRk _ h2, ?_, Un_symm ζ h' (A := ⊤) (fun _ _ => Subring.mem_top _) h4, fun j hj => ?_⟩
    · have := congrArg ζ.symm h3
      simpa [map_mul, map_sub, map_pow, symm_const_of_fix_const ζ hc] using this
    · have h6 := h5 j hj
      have e1 : ζ.symm (T.p i).1 - S.C.c (S'.C.co T.x j 0) = ζ.symm ((T.p i).1 - S.C.c (S'.C.co T.x j 0)) := by
        rw [map_sub, symm_const_of_fix_const ζ hc]
      dsimp only
      rw [e1]
      split_ifs at h6 ⊢
      · exact Un_symm ζ h' hA h6
      · exact Un_symm ζ h' hB h6
  ch := by
    obtain ⟨h1, h2, h3, h4⟩ := T.ch
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [← map_sub]
      exact Un_symm ζ h' (A := ⊤) (fun _ _ => Subring.mem_top _) h1
    · dsimp only
      rw [← map_sub, ← map_sub, ← map_mul, h2]
    · dsimp only
      have e2 : ζ.symm T.m ^ 2 + 1 + S.C.c E.la.1 - ζ.symm (T.p 1).1 - ζ.symm (T.p 2).1 - ζ.symm (T.p 0).1 =
          ζ.symm (T.m ^ 2 + 1 + S.C.c E.la.1 - (T.p 1).1 - (T.p 2).1 - (T.p 0).1) := by
        simp [map_add, map_sub, map_pow, symm_const_of_fix_const ζ hc]
      rw [e2]; exact (h' _).trans h3
    · dsimp only
      have e3 : ζ.symm T.m * (ζ.symm (T.p 0).1 - ζ.symm (T.p 2).1) + ζ.symm (T.p 2).2 + ζ.symm (T.p 0).2 =
          ζ.symm (T.m * ((T.p 0).1 - (T.p 2).1) + (T.p 2).2 + (T.p 0).2) := by
        simp [map_add, map_sub, map_mul]
      rw [e3]; exact (h' _).trans h4

end O6fE
end PadicSections.G.LocalCurveModels
