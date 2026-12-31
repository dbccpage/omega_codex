import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.InverseCoefficients
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_cover_const_le (S : Sv P r) (s : ℂ_[l]) : ‖S.C.c s‖ ≤ ‖s‖ :=
  (S.C.nr (S.C.c s) ‖s‖ (norm_nonneg _)).mpr fun j i => by
    rw [S.C.cs]; split_ifs
    · exact le_rfl
    · simp

theorem coeff_g_mem (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) (Tr : Subring S.K) (hTr : IsClosed (Tr : Set S.K))
    (hcT : ∀ s, S.C.c s ∈ Tr) (hx : (T.p i).1 ∈ Tr) (hy : (T.p i).2 ∈ Tr)
    (hun : ∀ j, T.e j = 0 → Un Tr ((T.p i).1 - S.C.c (S'.C.co T.x j 0))) : ∀ j n, W.C.co (T.g W i) j n ∈ Tr := by
  have hSh := T.sh.1
  have hinv := inverse_sub_const_mem_subring_series W.C Tr hTr S.C.c (norm_cover_const_le S) hcT (W.ψ T.x) (S'.C.co T.x) (fun j n => W.ok.2 T.x j n)
    (fun j n => ((S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1) j n) (fun j => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j) T.e
    (fun j n hn => ((hSh.2.2.2.2.2 j).1 n).2.2.1 hn) (fun j hj => (hSh.2.2.2.2.2 j).2 hj) (T.p i).1 hx (T.on i).1.1 hun
  have hnum : W.ψ T.y + W.C.c (T.p i).2 ∈ CoeffSubringSeries W.C Tr hTr := fun j n => by
    rw [map_add, Pi.add_apply, Pi.add_apply, W.ok.2 T.y j n, W.C.cs]
    refine Tr.add_mem (hcT _) ?_
    split_ifs
    · exact hy
    · exact Tr.zero_mem
  exact Subring.mul_mem _ hnum hinv
end

theorem chordFunctionCoeffsMem_holds : ChordFunctionCoeffsMem := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W
  have hL3 := h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  refine ⟨coeff_g_mem T W 0 S.C.A (isClosed_A_of_ck S.C) (fun s => ((hL3.2.1) s 1).1) T.sh.2.1 T.sh.2.2.1
      (fun j hj => by simpa using (T.on 0).2.2.2.2 j hj),
    coeff_g_mem T W 1 S.C.B S.C.um.2.2.2 (fun s => ((hL3.2.1) s 1).2.1) T.sh.2.2.2.1 T.sh.2.2.2.2.2.1
      (fun j hj => by simpa using (T.on 1).2.2.2.2 j hj)⟩
end PadicSections.G.LocalCurveModels
