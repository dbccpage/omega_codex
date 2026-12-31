import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.Main

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective SiegelEffective.U AndrePinkZannierTheory

theorem BoundedOptimalSubvarieties.cl {g N δ : ℕ} {V : Set (Pt g)} (h : CutBy Set.univ N δ V) : IsThetaClosed N V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => MvPolynomial.eval (thetaNull₂ N τ) P) '' 𝒢, ?_, by ext τ; simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
  exact ⟨k, P, hk, fun _ => Set.mem_univ _, rfl⟩

theorem BoundedOptimalSubvarieties.top {g N : ℕ} (fx : SiegelEffective.SiegelBackgroundResults) (lv : IsAdmissibleLevel₃ g N) : Sub N (siegel g) ∧ Opt N (siegel g) (siegel g) := by
  have t := fx.fTS g N _ lv.1 lv.2
  have s : Sub N (siegel g) := (t.sub _ t.top).1
  exact ⟨s, s, subset_rfl, fun W' _ h1 h2 => (h1.ne (h1.subset.antisymm h2)).elim⟩

theorem fewOptimalOfBoundedDegree_holds₂ (few : AndrePinkZannierTheory.FewOptimalAtLevel) (cut : SiegelEffective.U.FibrePowerCutStatement) (emb : AndrePinkZannierTheory.BlockSumEmbedding) (dgs : AndrePinkZannierTheory.DegreeScaling) (ord : AndrePinkZannierTheory.SliceOrderCorrespondence) (opt : AndrePinkZannierTheory.OptimalityTransfer)
    (fx : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.FewOptimalOfBoundedDegree := by
  intro g h N δ V hN hd hV s hs
  obtain ⟨bN, gN⟩ := lev_big hN hd
  obtain ⟨lg, f0⟩ := few g N hN ((lev_dvd (Nat.le_add_right g h)).trans hd)
  obtain ⟨lG, fG⟩ := few (g + h) N hN hd
  obtain ⟨sg, og⟩ := BoundedOptimalSubvarieties.top fx lg
  have one : ∀ n : ℕ, (1 : ℝ) ≤ ((ack 8 n : ℕ) : ℝ) := fun n => Nat.one_le_cast.2 (ack_pos 8 n)
  have c00 : CutBy Set.univ N 0 (siegel g) := ⟨∅, by simp, by ext τ; simp⟩
  have d0 := (f0 0 (siegel g) c00).2.2 (siegel g) og
  obtain ⟨sio, dio⟩ := (ord g h N lg lG s hs).1 (siegel g) sg
  have dI : DegSt Set.univ N (dm N (io N s (siegel g))) ((ack 8 (0 + N) : ℕ) : ℝ) (io N s (siegel g)) := by
    rw [dio]; exact (dgs g h N lg lG s hs (siegel g) subset_rfl _ _ (one _)).2 d0
  have xM : ∀ {k : ℕ}, SiegelEffective.U.A 0 N k N := SiegelEffective.U.A.atom le_rfl
  have xg : ∀ {k : ℕ}, SiegelEffective.U.A 0 N k (g + h) := SiegelEffective.U.A.atom gN
  have x2 : SiegelEffective.U.A 0 N 2 (N ^ (2 * (g + h))) := SiegelEffective.U.A.el bN (Le.pow (Le.atom xM) (Le.mul Le.num (Le.atom xg)))
  have r2 : N ^ (2 * (g + h)) ≤ ack 8 N := calc
    _ ≤ ack 6 (N + 1 + 1) := x2
    _ ≤ ack 7 (N + 1) := ack_succ_right_le_ack_succ_left 6 (N + 1)
    _ ≤ ack 8 N := ack_succ_right_le_ack_succ_left 7 N
  have c0 := cut (g + h) N (ack 8 (0 + N)) (ack 8 N) _ lG (le_trans bN (lt_ack_right 8 N).le) r2
    (by rw [zero_add]) sio dI
  have cV := (emb g h N lg lG s hs).2.2 _ δ V c0 hV
  obtain ⟨fin, card, deg⟩ := fG _ _ cV
  have clV := BoundedOptimalSubvarieties.cl hV
  have maps : ∀ W, OpT N s V W → Opt N (io N s V) (io N s W) := fun W hW => opt g h N lg lG s hs V W clV hW
  have inj : Set.InjOn (io N s) {W | OpT N s V W} := by
    intro W₁ (h₁ : OpT N s V W₁) W₂ (h₂ : OpT N s V W₂) e
    exact Set.Subset.antisymm (((ord g h N lg lG s hs).2.2 W₁ W₂ h₁.1.1 h₂.1.1).1 e.subset)
      (((ord g h N lg lG s hs).2.2 W₂ W₁ h₂.1.1 h₁.1.1).1 e.symm.subset)
  refine ⟨Set.Finite.of_finite_image (fin.subset ?_) inj,
    (Set.ncard_le_ncard_of_injOn (io N s) (fun W hW => maps W hW) inj fin).trans card, fun W hW => ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    exact maps W hW
  · obtain ⟨-, e⟩ := (ord g h N lg lG s hs).1 W hW.1
    have d := deg _ (maps W hW)
    rw [e] at d
    have sub : W ⊆ siegel g := by
      obtain ⟨T, -, e'⟩ := hW.1.1
      rw [e']
      exact fun τ h => h.1
    exact (dgs g h N lg lG s hs W sub _ _ (one _)).1 d

end AndrePinkZannierTheory.P
