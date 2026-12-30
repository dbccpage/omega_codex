import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace PadicSections.G.LocalCurveModels

theorem norm_const_le_Sv {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R]
    {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (c : ℂ_[l]) : ‖S.C.c c‖ ≤ ‖c‖ := by
  refine (S.C.nr (S.C.c c) ‖c‖ (norm_nonneg _)).2 ?_
  intro j i
  rw [S.C.cs]
  split_ifs <;> simp

theorem nonempty_doubleSeries (hL0 : L0) (hL1 : L1) (hL2 : L2) {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ}
    {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (S' : Sv P r') :
    Nonempty (DoubleSeries S S') := by
  have hul : IsCompleteUltrametricRing S.K := (hL1 r ℂ_[l] S.K S.C.toLr).1
  obtain ⟨K, nK, ⟨L⟩⟩ := hL0 r' S.K hul
  obtain ⟨C, -, hCι⟩ := hL2 r' (IntegerSubring₃ k) S.K K S'.D L (S.C.c.comp (IntegerSubring₃ k).subtype)
    (fun c => norm_const_le_Sv S (c : ℂ_[l]))
  obtain ⟨ψ, hψ⟩ := (hL1 r' ℂ_[l] S'.K S'.C.toLr).2.2.2 S.K K C.toLr S.C.c (norm_const_le_Sv S)
  exact ⟨⟨K, nK, C, ψ, hCι, hψ⟩⟩

end PadicSections.G.LocalCurveModels
