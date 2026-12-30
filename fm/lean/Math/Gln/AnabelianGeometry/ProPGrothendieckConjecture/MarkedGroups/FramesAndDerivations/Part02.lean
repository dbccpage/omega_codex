import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem markedAction_mono {p : ℕ} [Fact p.Prime] {M : MarkedSurfaceGroups.MarkedGroupWithDouble p} {G G' : Set (M.Q → M.Q)} (l : G ⊆ G') (h : MarkedSurfaceGroups.MovesEnough p M.a M.b M.x G) : MarkedSurfaceGroups.MovesEnough p M.a M.b M.x G' := by
  rcases h with ⟨a, b, c⟩ | ⟨a, ⟨N, b⟩, c⟩
  · exact .inl ⟨a, b, fun i n => (c i n).imp fun _ k => ⟨l k.1, k.2⟩⟩
  · exact .inr ⟨a, ⟨N, fun v w x y => (b v w x y).imp fun _ k => ⟨l k.1, k.2⟩⟩, fun i j n => (c i j n).imp fun _ k => ⟨l k.1, k.2⟩⟩
theorem motionAndWeightsConsequence_of_motionFiniteIndexNotInner (cn : ProPGrothendieck.MarkedSurfaceGroups.DoubleOfMapProperties) (mo : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MotionFiniteIndexNotInner) (wn : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CoreWeightsZeroOne) : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MotionAndWeightsConsequence := by
  rintro p _ M Z E _ _ _ _ _ j κ m ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ W h
  obtain ⟨cπ, sπ, kπ⟩ := W.con
  have inn : ∀ e d, Z.κ (m e) = MulAut.conj d → ∃ q, κ e = MulAut.conj q := fun e d hd => ((((cn p M).2 _ _).2 _ (o6 e)).2.2.2.1 d hd).imp fun _ k => k.2
  have d1 : 1 ≤ W.d := by
    by_contra n
    have : IsEmpty (Fin W.d) := ⟨fun i => n (Nat.one_le_of_lt i.2)⟩
    have := W.tb.isEmpty_iff_isAlgebraic.1 this
    have s := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb p) (K := W.Ω)).2
    refine (mo p M).1 (markedAction_mono ?_ h)
    rintro _ ⟨e, e1 : Z.pr (m e) = 1, rfl⟩
    obtain ⟨d, hd⟩ := kπ.le (show W.π (m e) = 1 from AlgEquiv.ext (s.forall.2 fun c => by rw [W.pr, e1]; rfl))
    obtain ⟨q, hq⟩ := inn e d (hd ▸ kappa_j_eq_conj Z d)
    exact ⟨q, by simp only [hq]⟩
  obtain ⟨x⟩ := nonempty_px_of_isAlgClosed (Qb p) W.t
  obtain ⟨r, hr, P⟩ := basePointGroupData_of_lineField pts_holds₂ decompositionGroupConj_holds (lineField_of_rationalPointProperties pts_holds₂) (m_lineChainsDenseConjugates pts_holds₂ spr_holds₂) p _ Z W d1 x
  replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  obtain ⟨a, b⟩ := wn p M _ E r _ _ j (W.π.comp m) κ P o1 o2 (cπ.comp o3) (fun s => by
      obtain ⟨z, rfl⟩ := sπ s
      obtain ⟨d, e, rfl⟩ := o7 z
      exact ⟨e, by rw [map_mul, show W.π (Z.j d) = 1 from kπ.ge ⟨d, rfl⟩, one_mul]; rfl⟩) (by rw [← MonoidHom.comap_ker, kπ, o8]) o4 (by
      rintro e ⟨y, u⟩
      have v : Z.pr (m e) = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr (m e) c)) (W.pr (m e) c).symm
      obtain ⟨q, z⟩ := W.unr y _ ((W.de y _).2 (by rw [v]; exact u)) v
      exact inn e q z) (fun e => by
      obtain ⟨-, τ, -, k, -⟩ := o6 e
      exact ⟨τ, by rw [MonoidHom.comp_apply, hr]; exact k⟩) (by simpa only [MonoidHom.comp_apply, hr] using h)
  refine ⟨⟨x, ?_⟩, b⟩
  convert a using 1
  · exact funext fun e => (hr _).symm
  · have := Subgroup.comap_map_eq_self (kπ.le.trans (decompositionGroupConj_holds p _ Z W x).1.2.1)
    exact Set.ext fun e => (SetLike.ext_iff.1 this (m e)).symm
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
