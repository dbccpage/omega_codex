import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective SiegelEffective.U

theorem isl (exo : AndrePinkZannierTheory.ExistsOptimalSubvariety) : AndrePinkZannierTheory.IsolatedPointOptimal := by
  intro g h Γ s V fr hV τ hτ iso
  have hX : τ ∈ siegel g := by
    obtain ⟨𝔥, -, e⟩ := id hτ
    have m : τ ∈ fibre 𝔥 s := by rw [e]; exact Set.mem_singleton τ
    exact m.1
  obtain ⟨wk, mem, -, sub⟩ := fr.pts τ hX
  have sp : SpecialAt Γ s (orb Γ {τ}) := (fr.sound.2.1 _).2 ⟨wk, τ, mem, hτ⟩
  have s0 : F.Sound0 (siegel g) (forms Γ) (SpecialAt Γ s) :=
    ⟨fun S hS => fr.sound.1 S ((fr.sound.2.1 S).1 hS).1, fr.sound.2.2.1⟩
  have ex := exo (Pt g) (siegel g) (forms Γ) (SpecialAt Γ s) fr.noeth s0
  refine ⟨fr.sound.1 _ wk, sub V hV iso.1, fun W' hW' hl hWV => ?_⟩
  have d0 : defectAt Γ s (orb Γ {τ}) = 0 := ((ex _ (fr.sound.1 _ wk)).2.2.1).2 sp
  obtain ⟨-, nn, z, -⟩ := ex W' hW'
  have key : 0 < defectAt Γ s W' := by
    rcases (show (0 : ℤ) ≤ defectAt Γ s W' from nn).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (iso.2 W' ((fr.sound.2.1 W').1 (z.1 heq.symm)).1 (hl.subset mem) hWV) hl.ne'
  omega
