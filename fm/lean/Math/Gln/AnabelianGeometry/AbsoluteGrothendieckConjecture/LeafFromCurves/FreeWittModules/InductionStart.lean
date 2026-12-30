import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.KernelGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.AdaptedMatrix

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {h : ℕ}

def isGeneratedByWittMatrix (T : Tilt p K E) (LL : Submodule K (Fin h → K)) (j : ℕ) : Prop :=
  ∃ (g : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) (gi : Matrix (Fin h) (Fin h) (WittVector p E)),
    g.map (inc p E) * gi = 1 ∧ ∀ y : Fin h → WittVectorUnitBall p E, T.MemThetaFiltration LL j y ↔ ∃ z : Fin h → WittVectorUnitBall p E, y = g.mulVec z

theorem S0_mul : (1 : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)).map (inc p E) * 1 = 1 := by
  rw [Matrix.mul_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem S0_N (T : Tilt p K E) (LL : Submodule K (Fin h → K)) (y : Fin h → WittVectorUnitBall p E) :
    T.MemThetaFiltration LL 0 y ↔ ∃ z : Fin h → WittVectorUnitBall p E, y = (1 : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)).mulVec z :=
  ⟨fun _ => ⟨y, (Matrix.one_mulVec y).symm⟩, fun _ n hn => absurd hn (Nat.not_lt_zero n)⟩

theorem isGeneratedByWittMatrix_zero (T : Tilt p K E) (LL : Submodule K (Fin h → K)) : isGeneratedByWittMatrix T LL 0 :=
  ⟨1, 1, S0_mul, S0_N T LL⟩

theorem norm_coeff_mulVec_le_one_iff_mem_module (T : Tilt p K E) (LL : Submodule K (Fin h → K)) (j : ℕ)
    (g : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) (gi : Matrix (Fin h) (Fin h) (WittVector p E))
    (hg : g.map (inc p E) * gi = 1)
    (hN : ∀ y : Fin h → WittVectorUnitBall p E, T.MemThetaFiltration LL j y ↔ ∃ z : Fin h → WittVectorUnitBall p E, y = g.mulVec z)
    (x : Fin h → WittVector p E) :
    (∀ (l : Fin h) (n : ℕ), ‖((gi.mulVec x) l).coeff n‖ ≤ 1) ↔
      ∃ y : Fin h → WittVectorUnitBall p E, (∀ l : Fin h, x l = inc p E (y l)) ∧ T.MemThetaFiltration LL j y := by
  have hg' : gi * g.map (inc p E) = 1 := mul_eq_one_comm.1 hg
  have hmv : ∀ v : Fin h → WittVectorUnitBall p E, (fun l => inc p E ((g.mulVec v) l)) =
      (g.map (inc p E)).mulVec (fun l => inc p E (v l)) :=
    fun v => funext fun l => RingHom.map_mulVec _ _ _ _
  constructor
  · intro H
    have hz : ∀ l, ∃ z : WittVectorUnitBall p E, (gi.mulVec x) l = inc p E z := fun l => (norm_coeff_le_one_iff_mem_range_inc _).1 (H l)
    choose z hz using hz
    refine ⟨g.mulVec z, fun l => ?_, (hN _).2 ⟨z, rfl⟩⟩
    have hx : x = (g.map (inc p E)).mulVec (gi.mulVec x) := by
      rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
    have h2 : gi.mulVec x = fun l => inc p E (z l) := funext hz
    rw [hx, h2, ← hmv]
  · rintro ⟨y, hxy, hy⟩ l n
    obtain ⟨z, rfl⟩ := (hN y).1 hy
    have hx : x = fun l => inc p E ((g.mulVec z) l) := funext hxy
    rw [hx, hmv, Matrix.mulVec_mulVec, hg', Matrix.one_mulVec]
    exact (norm_coeff_le_one_iff_mem_range_inc _).2 ⟨z l, rfl⟩ n

def unitBallVectorCoe (w : Fin h → ultrametricClosedUnitBallSubring K) : Fin h → K := fun i => (w i : K)

theorem InN_succ [CharP E p] [IsAlgClosed E] (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    (j : ℕ) (y : Fin h → WittVectorUnitBall p E) :
    T.MemThetaFiltration LL (j + 1) y ↔ T.MemThetaFiltration LL j y ∧ unitBallVectorCoe (fun l => thetaFrobeniusPowIntegral T j (y l)) ∈ LL := by
  have hcv : unitBallVectorCoe (fun l => thetaFrobeniusPowIntegral T j (y l)) = fun l => T.thetaFrobeniusIterate j (y l) :=
    funext fun l => thO_coe T j (y l)
  rw [hcv]
  constructor
  · intro H
    exact ⟨fun n hn => H n (by omega), H j (by omega)⟩
  · rintro ⟨H1, H2⟩ n hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
    · exact H1 n h1
    · exact H2

end

end AbsoluteGrothendieck.TiltCurvesLeaf
