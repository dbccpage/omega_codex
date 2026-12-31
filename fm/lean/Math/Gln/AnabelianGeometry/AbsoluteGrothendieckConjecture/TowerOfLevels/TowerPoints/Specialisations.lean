import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Homomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Homogenisation02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.GaussFieldIndependence

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}
open MvPolynomial

theorem tw_th {g : ℕ} (G : GaussField₂ p g) (c : Fin g → ℂ_[p]) (h : ∑ j, G.θ j * G.io (c j) = 0) : c = 0 := by
  have hl := (AbsoluteGrothendieck.LevelTower.Yy.gaussField_algebraicIndependent_theta G).linearIndependent
  have h2 : ∑ j, c j • G.θ j = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
  funext j
  exact Fintype.linearIndependent_iff.mp hl c h2 j

theorem tw_specs (hI : In p) (hYY : LimitPointProperties p) (hG : G0 X) {Φ : Fam A}
    {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0}
    (hP : Φ.SendsGeneratorsToChain a T f τ) (l : ℕ) (y' : Φ.J l → Φ.C 0) (hs : Spec p (fun j => τ (f l j)) y') (h0 : y' ≠ 0)
    (hθ : ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0) :
    IsSpecializationOverAlgClosure p (fun j => τ (f l j)) y' ∧ IsSpecializationOverAlgClosure p y' (fun j => τ (f l j)) ∧ y' (Φ.ι0 l a) ≠ 0 := by
  set y : Φ.J l → Φ.C 0 := fun j => τ (f l j) with hydef
  have hy : y ∈ Φ.LimitsOfVisiblePoints a l := (hP.2.2 l).1
  obtain ⟨-, htrK, -, ⟨j1, hj1⟩, -, -, hnb⟩ := (hYY X A hG Φ a l).2 y hy
  have hya : y (Φ.ι0 l a) = 1 := hy.1
  have hnc : ∃ j k, ∀ c : ℂ_[p], y j / y k ≠ algebraMap ℂ_[p] (Φ.C 0) c := by
    refine ⟨Φ.ι0 l j1, Φ.ι0 l a, fun c hc => hj1 ((((Φ.z 0).G).memIffMemRangeEmbedding _).2 ⟨c, ?_⟩)⟩
    rw [hya, div_one] at hc
    exact hc.symm
  obtain ⟨-, -, hΩ⟩ := hI.gen (Φ.C 0) _ y htrK.le hnc
  have h1 : IsSpecializationOverAlgClosure p y y' := (hΩ (Φ.C 0) y').1.1 hs
  have hnc' : ∃ j k, ∀ c : Qb p, y' j / y' k ≠ algebraMap (Qb p) (Φ.C 0) c := by
    by_contra hn
    push Not at hn
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 h0
    choose c hc using fun j => hn j k0
    have hc' : ∀ j, y' j = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c j)) * y' k0 := fun j => by
      have := hc j
      rwa [div_eq_iff hk0] at this
    have hsum : ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c (Φ.ι0 l j))) = 0 := by
      have : (∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c (Φ.ι0 l j)))) * y' k0 = 0 := by
        rw [← hθ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hc' (Φ.ι0 l j)]; ring
      exact (mul_eq_zero.1 this).resolve_right hk0
    have hz := tw_th _ _ hsum
    set cc : Φ.J l → ℂ_[p] := fun j => algebraMap (Qb p) ℂ_[p] (c j) with hcc
    let ioA : ℂ_[p] →ₐ[Qb p] Φ.C 0 := { (Φ.z 0).G.io with commutes' := fun r => rfl }
    have hy'e : y' = y' k0 • (ioA ∘ cc) := funext fun j => by
      rw [hc' j, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    have hS : IsSpecializationOverAlgClosure p y cc := fun k g hg hy0 => by
      have h3 := h1 k g hg hy0
      rw [hy'e, tw_hom_smul hg] at h3
      have h5 : MvPolynomial.aeval (ioA ∘ cc) g = ioA (MvPolynomial.aeval cc g) :=
        (MvPolynomial.comp_aeval_apply cc ioA g).symm
      rw [h5] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hk0)
      exact ((Φ.z 0).G.io.injective (h4.trans (map_zero _).symm))
    have hcc0 := hnb cc hS fun j => congrFun hz j
    refine h0 (funext fun j => ?_)
    rw [hy'e, hcc0]; simp
  have h2 : IsSpecializationOverAlgClosure p y' y := (hΩ (Φ.C 0) y').2 h1 hnc'
  refine ⟨h1, h2, fun hz => ?_⟩
  have := h2 1 (MvPolynomial.X (Φ.ι0 l a)) (isHomogeneous_X _ _) (by simp [hz])
  simp only [aeval_X] at this
  rw [hya] at this
  exact one_ne_zero this

end
end AbsoluteGrothendieck.LevelTower.Tw
