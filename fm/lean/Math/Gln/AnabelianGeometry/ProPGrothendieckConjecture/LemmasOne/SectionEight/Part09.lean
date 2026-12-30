import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part10

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N PadicSections.G.LocalCurveModels.ConstantExtensionPoints
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Val)
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem pushPullClaim_of_pullIsPullback (up : PullbacksCommuteWithFrobenius) (um : PullIsPullback) : PushPullClaim := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X I _ Φ p v hOn hLi
  obtain ⟨U⟩ := Pf.hY0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X
  have hS : IsSupersingularParameter l ε a := Λ.E.ok.2.1
  have hκ : IsAlgClosed κ := (U.xt.1 (X.w 0).1).2.2.1
  have hK : IsAlgClosed Λ.B := (U.xt.1 (X.w 0).1).2.2.2.2.1
  have ha : IsLegendreParameter (algebraMap κ Λ.B a) := ok_algebraMap_of_ok₂ a hS.1
  have hJ' : ∀ t z n, U.mu (Φ.J' t z) n = Pi.single (p t) (pl _ (U.up (p t) (v t (p t))) (Λ.Y.β z n)) := fun t z n =>
    um l Ω κ b a ε k Λ F M τ r S X U ⟨fun _ => Φ.x t, fun _ => Φ.y t, fun _ => Φ.u t, fun _ => Φ.v t, fun _ => Φ.e t, fun _ => Φ.J t, fun _ => Φ.J' t, fun _ => Φ.ok t⟩ (v t) (p t) (hOn t) (fun _ => hLi t) z n
  have hU : ∀ i (u : PtL a (M.Fb i)) (J : CoverHom Λ.E S), IsInducedByPoint X Λ.E i u J → ∀ z n, Λ.Y.β (J z) n = pu _ (U.up i u) (U.mu z n i) := fun i u J hJ =>
    ((Pf.hU0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X U i u).2.2 J hJ).2
  have hB : ∀ t (u : PtL a (M.Fb (p t))), compositeEnd (pu _ (U.up (p t) u)) (pl _ (U.up (p t) (v t (p t)))) ∈ rationalAfterPrimePowEnd hK a ha l ∧
      ∀ P : Pt a, compositeEnd (pu _ (U.up (p t) u)) (pl _ (U.up (p t) (v t (p t)))) (ct a P) = ct a (pu a u (pl a (v t (p t)) P)) := fun t u =>
    compositeEnd_mem_and_apply_base_change (U.xt.1 (p t)) hS (U.up (p t)) (fun _ => rfl) u _ (hOn t).1 hK ha
  have hs : ∀ t (u : PtL a (M.Fb (p t))) (J : CoverHom Λ.E S), IsInducedByPoint X Λ.E (p t) u J → ∀ z n, Λ.Y.β (J (Φ.J' t z)) n = compositeEnd (pu _ (U.up (p t) u)) (pl _ (U.up (p t) (v t (p t)))) (Λ.Y.β z n) := fun t u J hJ z n => by
    rw [hU _ u J hJ, hJ', Pi.single_eq_same, compositeEnd_apply]
  have hn : ∀ t i (u : PtL a (M.Fb i)) (J : CoverHom Λ.E S), IsInducedByPoint X Λ.E i u J → i ≠ p t → ∀ z n, Λ.Y.β (J (Φ.J' t z)) n = 0 := fun t i u J hJ hne z n => by
    rw [hU _ u J hJ, hJ', Pi.single_eq_of_ne hne, map_zero]
  refine ⟨fun t => ⟨(up l Ω κ b a ε k Λ F M τ r S X).1 _ _ _ _ (Φ.ok t).1 (Φ.ok t).2.1, fun j hj => ?_⟩, fun m n n' d => ?_⟩
  · obtain ⟨δ, hδ, he⟩ := exists_intertwining_end_of_mem_closure (R := ℚ_[l]) (Z := Λ.E.toSv.Z) (W := S.Z) Λ.Y.β (rationalAfterPrimePowEnd hK a ha l) ({J | ∃ i u, IsInducedByPoint X Λ.E i u J} : Set (CoverHom Λ.E S)) (fun z => Φ.J' t z) (by
      rintro J ⟨i, u, hJ⟩
      rcases eq_or_ne i (p t) with rfl | hne
      · exact ⟨_, (hB t u).1, hs t u J hJ⟩
      · exact ⟨0, zero_mem _, fun z n => (hn t i u J hJ hne z n).trans (addMonoidEnd_zero_apply _).symm⟩) j hj
    exact induced_map_mem_saturation_quaternion_order Λ.Y hK ha hδ (j ∘ₗ Φ.J' t) he
  · have key : ∀ s t z n, Λ.Y.β (Φ.J s (Φ.J' t z)) n = compositeEnd (pu _ (U.up (p t) (v s (p t)))) (pl _ (U.up (p t) (v t (p t)))) (Λ.Y.β z n) := by
      intro s t z n
      obtain ⟨-, J, hJu, hJs⟩ := hLi s
      have h1 := apply_sum_eq_single_term_of_others_zero (R := ℚ_[l]) (Z := Λ.E.toSv.Z) (W := S.Z) Λ.Y.β J (Φ.J' t z) n (p t) fun i hne => hn t i _ (J i) (hJu i) hne z n
      have h2 := hs t _ (J (p t)) (hJu (p t)) z n
      rw [hJs]
      exact h1.trans h2
    have core := sum_smul_eq_smul_iff_on_constant_points Λ.Y.β Λ.Y.be.1 (AddMonoidHom.mk' (fun P : Pt a => (ct a P : PtL a Λ.B)) fun P Q => ct_add₂ P Q) (point_image_injective (algebraMap κ Λ.B) rfl) (rationalAfterPrimePowEnd hK a ha l) (one_mem_rationalAfterPrimePowEnd hK a ha l)
      (fun δ hδ h => end_eq_zero_of_vanish_on_formal_points Λ.Y hK ha hδ h) (fun δ hδ h => end_eq_zero_of_vanish_on_constant_points hK a ha hκ hS hδ h) (fun (τ : Fin m × I × I) z => Φ.J τ.2.1 (Φ.J' τ.2.2 z))
      (fun τ => compositeEnd (pu _ (U.up (p τ.2.2) (v τ.2.1 (p τ.2.2)))) (pl _ (U.up (p τ.2.2) (v τ.2.2 (p τ.2.2))))) (fun τ P => pu a (v τ.2.1 (p τ.2.2)) (pl a (v τ.2.2 (p τ.2.2)) P))
      (fun τ => (hB τ.2.2 _).1) (fun τ z n => key _ _ z n) (fun τ P => (hB τ.2.2 _).2 P) (fun τ => n τ.1 τ.2.1 * n' τ.1 τ.2.2) d
    have gm : ∀ P, (∑ s, FormOfMaps a M p v (n s) (n' s)) P = ∑ τ : Fin m × I × I, (n τ.1 τ.2.1 * n' τ.1 τ.2.2) • pu a (v τ.2.1 (p τ.2.2)) (pl a (v τ.2.2 (p τ.2.2)) P) := fun P =>
      triple_sum_zsmul_hom_apply (fun s t => (pu a (v s (p t))).comp (pl a (v t (p t)))) m n n' P
    constructor
    · intro h
      refine AddMonoidHom.ext fun P => ?_
      exact (gm P).trans (core.1 (fun z => (sum_comp_sum_apply_eq_sum_triple Φ.J Φ.J' m n n' z).symm.trans (LinearMap.congr_fun h z)) P)
    · intro h
      refine LinearMap.ext fun z => ?_
      exact (sum_comp_sum_apply_eq_sum_triple Φ.J Φ.J' m n n' z).trans (core.2 (fun P => (gm P).symm.trans (DFunLike.congr_fun h P)) z)
end ProPGrothendieck.ProPGrothendieckLemmas
