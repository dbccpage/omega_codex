import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part07

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem p0_of (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) : P0 := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X w bl hw i hi
  obtain ⟨n1, n2, -⟩ := nl l Ω κ b a ε k Λ
  have upg := (up l Ω κ b a ε k Λ F M τ r S X).2 bl
  obtain ⟨n, u, u', N, bl⟩ := bl
  have N0 : N ≠ 0 := ((bl (X.w 0).1).1).1.ne'
  obtain ⟨x, y, d, J, J', w1, w2, -, wl⟩ := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl
  have tf : ∀ {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (v : V), N • v = 0 → v = 0 := fun v q =>
    (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 N0 : (N : ℚ_[l]) ≠ 0)).1 ((Nat.cast_smul_eq_nsmul _ _ _).trans q)
  by_cases hs : Nonempty (Σ i, Fin (n i))
  swap
  · refine ⟨0, fun e => ?_⟩
    have hz : w e = 0 := by
      rcases hw with ⟨j, hj, γ, rfl⟩ | ⟨j, hj, j', hj', rfl⟩
      · have z : j e = 0 := tf _ ((w2 (j e) (by rw [hj.1, r_pi, map_zsmul])).trans (Finset.sum_eq_zero fun s _ => (hs ⟨s⟩).elim))
        show S.V.lg γ (j e) = 0
        rw [z, map_zero]
      · have z : j = 0 := tf _ ((wl j hj).1.trans (Finset.sum_eq_zero fun s _ => (hs ⟨s⟩).elim))
        show Λ.E.V.lg (0, 0) (j (j' e)) = 0
        rw [z, LinearMap.zero_apply, map_zero]
    rw [hz, Pi.zero_apply, Pi.zero_apply, map_zero, zero_mul, zero_mul, add_zero]
  obtain ⟨s⟩ := hs
  obtain ⟨hI, hLu⟩ := p0_pack X bl s
  have g4 := (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.2.1
  have hL : p0U Λ.E (Λ.E.V.lg (0, 0)) := p0U_of Λ.E.toSv (0, 0) (φ := LinearMap.id) id_mem_boundedMaps (fun _ _ _ => rfl)
  have hIi : p0U Λ.E ((Λ.E.V.lg (0, 0)).comp (Λ.Y.I i).toAddMonoidHom) :=
    p0U_of Λ.E.toSv (0, 0) (hI i) (fun σ hσ x => (LinearMap.congr_fun (g4 σ i hσ).eq x).symm)
  rcases hw with ⟨j, hj, γ, rfl⟩ | ⟨j, hj, j', hj', rfl⟩
  · exact p0_core Λ.E Λ.Y n1 n2 (p0U_of S γ (hLu j hj) fun σ hσ x => LinearMap.congr_fun (upg j hj σ hσ) x) i hIi hL hi
  · exact p0_core Λ.E Λ.Y n1 n2 (W := (Λ.E.V.lg (0, 0)).comp (j ∘ₗ j').toAddMonoidHom) (p0U_of Λ.E.toSv (0, 0) (comp_mem_boundedMaps (hLu j' hj') (sectionFour_lemma3 X hj)) fun σ hσ x => by
      show j (j' (Λ.E.V.g σ x)) = Λ.E.V.g σ (j (j' x))
      rw [show j' (Λ.E.V.g σ x) = S.V.g σ (j' x) from LinearMap.congr_fun (upg j' hj' σ hσ) x]
      exact LinearMap.congr_fun ((wl j hj).2.2.1 σ hσ) (j' x)) i hIi hL hi
end ProPGrothendieck.ProPGrothendieckLemmas
