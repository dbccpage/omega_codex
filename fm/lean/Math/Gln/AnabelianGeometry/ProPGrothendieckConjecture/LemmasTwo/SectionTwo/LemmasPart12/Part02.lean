import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension
theorem not_nodeSurvivesFilling_succ (sq : SubquotientClaim) (lq : SecondCurveClaim) (vq : LocalDataTransfer) (wq : FifthTripodClaim) (m : ℕ)
    (H : ForallMarkedExtensions fun _ _ g n _ _ _ _ _ _ _ _ _ _ _ _ X => g = 1 → n = m + 1 → ∀ ι z, LocalExtensionCondition X → TripodAuxCondition X ι → z ∉ ⋃₀ CuspGroups₄ X.S → ¬ ClassPreservedAt X ι z) :
    ForallMarkedExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ ι, LocalExtensionCondition X → TripodAuxCondition X ι → ¬ NodeSurvivesFilling X ι (m + 1) := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 b ι lx wi ⟨D, _, _, _, T, r, z, rc, rs, cp, ev, ke, nz⟩
  obtain ⟨k, E', _, _, _, X', fd, rfl, s⟩ := sq p g n K Ω P E X p2 b 1 (m + 1) D T ⊤ r isOpen_univ rc rs ev
  have : NumberField k := NumberField.of_module_finite K k
  have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  exact H p 1 m k Ω D E' X' p2 (by omega) rfl rfl ι (r z) (lq p g n K Ω P E X p2 b 1 (m + 1) D E' k ⊤ X' r fd s cp lx)
    (wq p g n K Ω P E X p2 b 1 (m + 1) D E' k ⊤ X' r fd s ι wi) nz ((vq p g n K Ω P E X p2 b 1 (m + 1) D E' k ⊤ X' r fd s ι).1 z ke)
theorem genusClaim_one_of_lemmas (sq : SubquotientClaim) (lq : SecondCurveClaim) (vq : LocalDataTransfer) (lm : FirstCurveClaim) (c0 : C0) (c1 : C1) (wq : FifthTripodClaim) (vg : SixthTripodClaim) (ea : ThirdTripodClaim) (eb : FourthTripodClaim) (gt : CurveTowers.T.GenusOneTheorem) : MotivesAndWeightsGiveCurveOfGenus 1 := by
  have q1 := not_nodeSurvivesFilling_succ sq lq vq wq 0 (by
    intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 b e f ι z lx wi nz ke
    obtain ⟨Y, y⟩ := (c1 p g n K Ω P E X p2 b e ι z wi nz ke).1 f
    exact ea p g n K Ω P E X p2 b ι Y y lx)
  have q2 := not_nodeSurvivesFilling_succ sq lq vq wq 1 (by
    intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 b e f ι z lx wi nz ke
    obtain l | ⟨Y, y⟩ := (c1 p g n K Ω P E X p2 b e ι z wi nz ke).2 f
    · exact q1 p g n K Ω P E X p2 b ι lx wi ((c0 p g n K Ω P E X p2 b e ι).1 l)
    · exact eb p g n K Ω P E X p2 b ι Y y lx)
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 b rfl lx ⟨ι, w⟩
  have wi : TripodAuxCondition X ι := w
  obtain ⟨a, c⟩ := c0 p 1 n K Ω P E X p2 b rfl ι
  obtain l | l | l := c wi
  · exact (geometric_iff_motivic_genus_one gt p2 X rfl (vg p 1 n K Ω P E X p2 b ι l)).2 (lm p 1 n K Ω P E X p2 b lx)
  · exact (q1 p 1 n K Ω P E X p2 b ι lx wi (a l)).elim
  · exact (q2 p 1 n K Ω P E X p2 b ι lx wi l).elim
end ProPGrothendieck.MotivicMarkedExtensions.G
