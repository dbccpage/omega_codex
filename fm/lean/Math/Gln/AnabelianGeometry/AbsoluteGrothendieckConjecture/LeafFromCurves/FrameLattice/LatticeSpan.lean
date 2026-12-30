import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FrameLattice.LatticeVectors

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {h : ℕ}

theorem exists_sharp_eps_sub_one_mul_theta_eq_theta_mulVec (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E))
    (fi : Matrix (Fin h) (Fin h) (WittVector p E)) (hN : T.IsThetaFiltrationGenerator LL G Gi)
    (hFr : T.IsFr G Gi (F.map (inc p E)) fi) (j : ℕ) (y : Fin h → WittVectorUnitBall p E) (hy : T.MemThetaFiltration LL j y) :
    ∃ z : Fin h → WittVectorUnitBall p E, ∀ m : Fin h,
      (T.sharp (T.eps j : E) - 1) * T.th (y m) = T.th ((F.mulVec z) m) := by
  have h1 := (hN.2.2 j (fun l : Fin h => inc p E (y l))).2 ⟨y, fun l => rfl, hy⟩
  obtain ⟨u, hu⟩ := exists_inc_of_integral_vector _ h1
  obtain ⟨M', hM'⟩ := exists_map_inc_of_integral_matrix _ (hFr.2.1 j).2
  refine ⟨M'.mulVec u, fun m => ?_⟩
  have hM1 : F.map (inc p E) * (T.mu j • (fi * G j)) * Gi j = T.mu j • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hFr.1, Matrix.one_mul, hN.2.1 j]
  have key : T.mu j * inc p E (y m) = inc p E ((F.mulVec (M'.mulVec u)) m) := by
    have e1 : inc p E ((F.mulVec (M'.mulVec u)) m) =
        ((F.map (inc p E)).mulVec ((M'.map (inc p E)).mulVec (fun l : Fin h => inc p E (u l)))) m := by
      have e0 : (fun l : Fin h => inc p E ((M'.mulVec u) l)) =
          (M'.map (inc p E)).mulVec (fun l : Fin h => inc p E (u l)) :=
        funext fun l => RingHom.map_mulVec _ _ _ _
      rw [RingHom.map_mulVec, ← e0]
      rfl
    have e2 : (fun l : Fin h => inc p E (u l)) = (Gi j).mulVec (fun l : Fin h => inc p E (y l)) :=
      funext fun l => (hu l).symm
    rw [e1, ← hM', e2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM1,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have key2 : (WittVector.teichmuller p (T.eps j) - 1) * y m = (F.mulVec (M'.mulVec u)) m := by
    apply wittInclusion_injective
    rw [map_mul]
    exact key
  rw [← key2, map_mul, map_sub, map_one, T.th_teich]

theorem thetaColumns_mem_of_frame (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    (G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E))
    (fi : Matrix (Fin h) (Fin h) (WittVector p E)) (hN : T.IsThetaFiltrationGenerator LL G Gi)
    (hFr : T.IsFr G Gi (F.map (inc p E)) fi) (l : Fin h) : thetaColumns T F l ∈ LL := by
  have h1 := (hN.2.2 1 (fun m : Fin h => inc p E (F m l))).1 (by
    intro l' n
    have := (hFr.2.1 1).1 l' l n
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
  obtain ⟨y, hy, hN1⟩ := h1
  have hyF : y = fun m : Fin h => F m l := funext fun m => (wittInclusion_injective (hy m)).symm
  have := hN1 0 Nat.one_pos
  subst hyF
  have h2 : thetaColumns T F l = fun m : Fin h => T.th (F m l) := rfl
  rw [h2]
  simpa [Tilt.thetaFrobeniusIterate] using this

end

end

end AbsoluteGrothendieck.TiltCurvesLeaf
