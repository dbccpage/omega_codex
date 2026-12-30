import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LocalNormalForm.Identities

namespace AbsoluteGrothendieck.SenModuleBundle.Loc

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem quotientsOfLocalNormalForm_holds (S : W4Base p Cp G) : quotientsOfLocalNormalForm S := by
  intro R T g Q hg hyp
  obtain ⟨u, rfl⟩ := hg
  have hE : (u : Matrix (Fin R) (Fin R) S.PS).map S.E =
      (u : Matrix (Fin R) (Fin R) S.PS).map (fun f => X (0 : Fin S.g) * pderiv (R := Cp) (0 : Fin S.g) f) := by
    ext i j
    simp [W4Base.E]
  rw [hE] at hyp
  exact ⟨_, _, quotientsOfNormalFormAlgebraic_holds Cp S.PS (pderiv (R := Cp) (0 : Fin S.g)) (X 0) pderiv_X_self R T u
    (↑u⁻¹ : Matrix (Fin R) (Fin R) S.PS) Q u.mul_inv u.inv_mul hyp⟩

end AbsoluteGrothendieck.SenModuleBundle.Loc
