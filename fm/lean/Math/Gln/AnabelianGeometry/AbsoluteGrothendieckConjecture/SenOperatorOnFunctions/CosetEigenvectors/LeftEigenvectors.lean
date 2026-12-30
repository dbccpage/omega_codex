import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def integerLeftEigenvectors {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) : Set (I → ℂ_[p]) :=
  {e | ∃ k : ℤ, (fun i' => ∑ i, e i * Θ i i') = (k : ℂ_[p]) • e}

theorem base_rows {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p]) (h : isDiagonalisableIntEigen p Θ)
    (d : I → ℂ_[p]) : d ∈ Submodule.span ℂ_[p] (integerLeftEigenvectors p Θ) := by
  obtain ⟨m, e, k, he, hsp⟩ := h
  set S := {u : I → ℂ_[p] | ∃ k : ℤ, infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u} with hS
  have hS1 : Submodule.span ℂ_[p] S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨t, rfl⟩ := hsp v
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, he l⟩)
  obtain ⟨f, hf, hs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] S
  choose κ hκ using hf
  let b := Module.Basis.mk hli (by rw [hs, hS1])
  have hb : ∀ j, b j = f j := fun j => Module.Basis.mk_apply _ _ _
  let Φ : (I → ℂ_[p]) →ₗ[ℂ_[p]] (I → ℂ_[p]) := Matrix.mulVecLin (Matrix.of Θ)
  have hΦ : ∀ u, Φ u = infiniteMatrixMulVec p Θ u := by
    intro u; funext i; rw [app_eq]; rfl
  have hrep : ∀ v j, b.repr (Φ v) j = (κ j : ℂ_[p]) * b.repr v j := by
    intro v j
    have e1 : Φ v = ∑ l, ((κ l : ℂ_[p]) * b.repr v l) • b l := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hΦ, hb, hκ l, smul_smul, mul_comm]
    rw [e1, b.repr_sum_self]
  let r : Fin _ → I → ℂ_[p] := fun j i => b.coord j (Pi.single i 1)
  have hcoord : ∀ j v, b.coord j v = ∑ i, r j i * v i := by
    intro j v
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 2
    funext i'
    simp [Pi.single_apply, eq_comm]
  have hr : ∀ j, r j ∈ integerLeftEigenvectors p Θ := by
    intro j
    refine ⟨κ j, ?_⟩
    funext i'
    have e2 := hrep (Pi.single i' 1) j
    simp only [Module.Basis.coord_apply] at hcoord
    rw [hcoord, hcoord] at e2
    rw [show (∑ i, r j i * (Pi.single i' (1 : ℂ_[p]) : I → ℂ_[p]) i) = r j i' by simp [Pi.single_apply]] at e2
    simp only [Pi.smul_apply, smul_eq_mul]
    convert e2 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [Φ, Matrix.mulVec, dotProduct, Pi.single_apply]
  let φ : Module.Dual ℂ_[p] (I → ℂ_[p]) :=
    { toFun := fun v => ∑ i, d i * v i
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hd : d = ∑ j, φ (b j) • r j := by
    funext i
    have e3 := congrArg (fun g : Module.Dual ℂ_[p] (I → ℂ_[p]) => g (Pi.single i 1))
      (b.sum_dual_apply_smul_coord φ)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e3
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, r]
    rw [e3]
    simp [φ, Pi.single_apply]
  rw [hd]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hr j))

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
