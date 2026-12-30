import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.TransportedPoint02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.ConjugatePoints

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem transported_class_at_point_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (T : ∀ t, TrAtEveryPrime (Φ.zt t l) (Φ.zt t l))
    (d1 : ∀ t, (T t).N = Φ.N l e) (γ : ℕ → Φ.C l ≃+* Φ.C l) (d3 : ∀ t, (T t).γ = γ t) (x x' : Φ.I l)
    (hx' : ∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t l).β (Φ.rep l x' t) ((T t).map (Φ.rep l x t)))
    (y y' : Φ.J l → Φ.C 0) (hat : Φ.PointTendsToClass l x y) (hy : ∀ᶠ t in NonprincipalUltrafilter, ∀ j, γ t (Φ.φ0 l (y j)) = Φ.φ0 l (y' j)) :
    Φ.PointTendsToClass l x' (Φ.nv l e y') := by
  have c1 : ∀ t a, ‖γ t a‖ = ‖a‖ := fun t a => d3 t ▸ (T t).γ_norm a
  have hE : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l b) =
      ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ t ((Φ.zt t l).E (Φ.rep l x t) i (Φ.ι0 l b)) := by
    filter_upwards [hx', cl_repCl_atEveryPrime Φ l] with t a1 a2 j b
    have e1 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ a1).2
    have e2 := congrFun (congrFun (etaFormMatrix_transport_map_atEveryPrime (T t) hI.tr (a2 x)) j) (Φ.ι0 l b)
    rw [transportFormMatrix₃AtEveryPrime, d1, d3, Matrix.mul_apply] at e2
    refine Eq.trans ?_ (e2.trans (sum_mul_levelMatrix_row_iota0₂_atEveryPrime Φ l he b _))
    simp only [PtAtEveryPrime.E, Matrix.of_apply, e1]
  have hY : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x' t j b = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ t (Φ.Y l x t i b) := by
    filter_upwards [hE] with t a1 j b
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ hp
    rw [← approximant_E_eq_pow_mul_Y_atEveryPrime, a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Φ.N l e j i = 0
    · simp [h]
    · rw [approximant_E_eq_pow_mul_Y_atEveryPrime, map_mul, map_pow, map_natCast, exponent_eq_of_levelMatrix_block₂_atEveryPrime Φ.toApAtEveryPrime t he l j i h]
      ring
  intro b j j'
  have n3 := (levelMatricesCocycle_holds₉_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : ∀ j, Φ.φ0 l (Φ.nv l e y' j) = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * Φ.φ0 l (y' i) :=
    fun j => by simp only [ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, n3]
  have lim : Tendsto (fun t => ∑ i, ∑ i', (Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i') *
      γ t (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 (∑ i : Φ.J l, ∑ i' : Φ.J l, 0)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => by
      have h0 : Tendsto (fun t => γ t (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [c1]
        exact tendsto_zero_iff_norm_tendsto_zero.1 (hat b i i')
      have := h0.const_mul ((Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i'))
      rwa [mul_zero] at this
  simp only [Finset.sum_const_zero] at lim
  refine lim.congr' ((hY.and hy).mono fun t ht => ?_)
  simp only [ht.1, ht.2, hn, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end AbsoluteGrothendieck.LevelTower.Cl
