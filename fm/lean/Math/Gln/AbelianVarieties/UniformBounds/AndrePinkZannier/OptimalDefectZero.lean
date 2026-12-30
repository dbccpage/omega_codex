import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective Matrix

theorem OptimalDefectZero.cut {g M a b : ℕ} {W : Set (Pt g)} (h : a ≤ b) (c : CutBy Set.univ M a W) : CutBy Set.univ M b W := by
  obtain ⟨G, f, e⟩ := c
  exact ⟨G, fun P m => ⟨(f P m).1.elim fun k hk => ⟨k, hk.1.trans h, hk.2⟩, (f P m).2⟩, e⟩

theorem fr1 (exo : AndrePinkZannierTheory.ExistsOptimalSubvariety) (n1 : SiegelZilberPink.F.N1) : AndrePinkZannierTheory.OptimalDefectZeroBound := by
  intro g h Γ s M ω ω' V fr cl few hw
  have hle : ω ≤ ω' := (Nat.le_self_pow two_ne_zero ω).trans hw
  have s0 : F.Sound0 (siegel g) (forms Γ) (SpecialAt Γ s) :=
    ⟨fun S m => fr.sound.1 S ((fr.sound.2.1 S).1 m).1, fr.sound.2.2.1⟩
  have E := exo (Pt g) (siegel g) (forms Γ) (SpecialAt Γ s) fr.noeth s0
  refine ⟨⟨few.1, few.2.1.trans hle, fun W m => OptimalDefectZero.cut hle (few.2.2 W m)⟩, ?_⟩
  let Q : Set (Set (Pt g)) := {W | OptimalAt Γ s V W ∧ SpecialAt Γ s W}
  have qf : Q.Finite := few.1.subset fun W m => m.1
  have key : ∀ S, SpecialAt Γ s S → S ⊆ V → ∃ W ∈ Q, S ⊆ W := by
    intro S sp sv
    obtain ⟨-, -, d0, ex⟩ := E S (s0.1 S sp)
    obtain ⟨W, op, sw, dl⟩ := ex V sv
    obtain ⟨-, nn, dW, -⟩ := E W op.1
    exact ⟨W, ⟨op, dW.1 (le_antisymm (dl.trans (d0.2 sp).le) nn)⟩, sw⟩
  refine ⟨qf.toFinset, ?_, fun W m => ?_, ?_, fun S sp sv => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card Q qf]
    exact (Set.ncard_le_ncard (fun W m => m.1) few.1).trans (few.2.1.trans hle)
  · rw [Set.Finite.mem_toFinset] at m
    exact ⟨m.2, m.1.2.1, OptimalDefectZero.cut hle (few.2.2 W m.1)⟩
  · rw [Set.Finite.coe_toFinset]
    refine ⟨⟨((n1 _ _ _ fr.noeth).2.2.1 Q qf fun W m => m.1.1.1).1, fun τ t => ?_⟩,
      fun Z hz => Set.sUnion_subset fun W m => fr.dense W Z m.2 hz.1 fun τ u => hz.2 ⟨m.1.2.1 u.1, u.2⟩⟩
    obtain ⟨𝔥, -, e⟩ := t.2
    have ts : τ ∈ fibre 𝔥 s := by rw [e]; exact Set.mem_singleton τ
    obtain ⟨wk, tm, -, sub⟩ := fr.pts τ ts.1
    obtain ⟨W, m, sw⟩ := key _ ((fr.sound.2.1 _).2 ⟨wk, τ, tm, t.2⟩) (sub V cl t.1)
    exact ⟨W, m, sw tm⟩
  · obtain ⟨W, m, sw⟩ := key S sp sv
    exact ⟨W, qf.mem_toFinset.2 m, sw⟩

end AndrePinkZannierTheory.P
