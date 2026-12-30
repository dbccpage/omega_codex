import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.SingleLevel.LevelForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms

namespace AbsoluteGrothendieck.TM.HolonomyTower.SingleLevelForms
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii AbsoluteGrothendieck.TM.HolonomyTower.Lat
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hc_main : HolonomyAtOneLevel p := by
  intro hI hTw hC hB m K hM X T i M Λ G n μ B m0 ε r cnt hA hε hm0 hμ0 hμa hμm hμB hlev hL1 hL2 hcnt hn hidx hG hG0
    ha1 hst σ hσ v hv
  obtain ⟨hP0, hP1, hβ, hIσ, hIv⟩ := hI hTw X T i M Λ G n B hA
  obtain ⟨Ω, tn, ac, ed, ν, b1, b2, b3, b4, b5, -, b7, b8, b9, b10⟩ :=
    hB M.toDat Λ.g G _ Λ.z T.b cnt _ (μ i) r rfl T.b_pos hL1 hL2 hP1 (hμ0 i) hG
  obtain ⟨-, -, c3, ⟨XX, hXX⟩, c5, c6⟩ := hC M.toDat G.CC G.io _ _ (M.ln G (pt Λ.lv Λ.c n i)) (μ i) rfl hL1
    (AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.pt_tan M.toDat hP0) (hμ0 i) hG0
  have anti : Antitone T.W := antitone_nat_of_succ_le T.anti
  have hsur : ∀ a, ∃ y ∈ T.W i, M.ab y = a := fun a => Λ.hV ▸ M.pair.2.2.2.1 a
  have hβ' : ∀ k, k ≤ i → ∀ y ∈ T.W i, hcB Λ G n k (M.ab y) = Λ.bk G n k y := hβ
  have hza : ∀ x ∈ T.V, ∀ y ∈ T.V, T.ζ (x * y) = T.ζ x + T.ζ y := fun x hx y hy => T.hom.2 ⟨x, hx⟩ ⟨y, hy⟩
  let f : T.H →* padicAbsGaloisGroup p := ((padicInertiaSubgroup p).subtype.comp X.H0.subtype).comp T.H.subtype
  let act := cyclotomicTwistedAction₃ f (-(T.b : ℤ))
  have hsm : ∀ (τ : T.H) (a : cyclotomicTwistedLine p), twistedLineVal (τ • a) = ch τ.1 ^ (-(T.b : ℤ)) * ga τ.1 (twistedLineVal a) := fun _ _ => rfl
  have hkeep : ∀ τ ∈ T.H, ∀ y ∈ T.V, X.ρ τ y ∈ T.V := fun τ hτ y hy => by
    have h := (T.keep 0 1 T.V.one_mem τ hτ y).mpr hy
    rw [one_mul, inv_one, mul_one] at h
    exact h
  let N : ℕ → AddSubgroup G.CC := fun k => latticeImageThickening (hcB Λ G n k) (μ k) (hμ0 k).le
  let tn' : cyclotomicTwistedLine p → Ω → Ω := fun a => tn ((T.b : G.CC) * G.io (twistedLineVal a))
  have hbij : ∀ a, Function.Bijective (tn a) := fun a => Function.bijective_iff_has_inverse.mpr
    ⟨tn (-a), fun y => by rw [← b2, neg_add_cancel, b1], fun y => by rw [← b2, add_neg_cancel, b1]⟩
  have hGd : ∀ (j : (M.at' G (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)]).Iso) (j0 : (M.ln G (pt Λ.lv Λ.c n i)).Iso)
      (l : cyclotomicTwistedLine p → cyclotomicTwistedLine p), (∀ x, j0.map x = j.map x) → ‖j.a 1‖ * r 1 ≤ μ i * r 0 →
      (∀ a, j.u 1 * j.γ ((T.b : G.CC) * G.io (twistedLineVal a)) = (T.b : G.CC) * G.io (twistedLineVal (l a))) →
      Gd (N i) ((M.ln G (pt Λ.lv Λ.c n i)).mul (μ i)) ed tn' ν l (Equiv.ofBijective _ (leafIso_map_bijective j))
        (Equiv.ofBijective _ ((hbij (j.a 1)).comp (b7 j).1)) := by
    intro j j0 l h1 h2 h3
    refine ⟨fun x => (congrArg _ (h1 x).symm).trans (c6 j0 x), fun x x' => leafIso_near_map_iff j (μ i) x x',
      ((b7 j).2.2.2 h2).1, fun a y => ?_, ((b7 j).2.2.2 h2).2⟩
    change tn (j.a 1) (ac j.γ (j.u 1) (tn _ y)) = tn _ (tn (j.a 1) (ac j.γ (j.u 1) y))
    rw [(b7 j).2.1, h3, ← b2, ← b2, add_comm]
  have hstep : ∀ k, k < i → ∀ y ∈ T.W (k + 1), ‖Λ.bk G n (k + 1) y - Λ.bk G n k y‖ ≤ μ k := fun k _ =>
    norm_levelForm_succ_sub_le Λ G n hA k (hμ0 k).le (hμB _ _ (Nat.lt_succ_self k))
  have key := hM p X.F T.H G.CC Ω (cyclotomicTwistedLine p) T.W i (fun y => twistedLineMk (T.ζ y)) (twistedLineClosedBall ε hε.le) N (Λ.bk G n)
    ((M.ln G (pt Λ.lv Λ.c n i)).mul (μ i)) XX tn' ed ν Fact.out T.anti hidx hza
    (fun τ y hy => ⟨_, hkeep τ.1 τ.2 y hy, (T.eig τ.1 τ.2 y hy).symm⟩)
    (fun τ a ha => (norm_cyclotomicChar_zpow_mul_smul (f τ) _ (twistedLineVal a)).trans_le ha) (exists_pow_nsmul_mem_twistedLineClosedBall ε hε) ?_ (levelForm_map_mul Λ G n)
    (fun k hk y hy => mem_latticeImageThickening_of_norm_le _ _ (hstep k hk y hy)) ?_ ?_ hXX.1 hXX.2.1 hXX.2.2 ((c5 XX hXX).1.trans hn)
    (fun y => (congrArg (tn · y) (by rw [show twistedLineVal (0 : cyclotomicTwistedLine p) = 0 from rfl, map_zero, mul_zero])).trans (b1 y))
    (fun a a' y => ?_) b3 b4 ?_ b9 b10 (b8 ▸ hcnt) ?_ ?_ ⟨σ, hσ⟩ v hv
  · have h1 := T.eig (σ ^ K) (T.H.pow_mem hσ K) v hv
    rw [h1]
    exact key
  · rintro k hk z ⟨a, ha⟩
    obtain ⟨y, hy, rfl⟩ := hsur a
    refine ⟨M.ab y, ?_⟩
    rw [hβ' _ (by omega) y hy] at ha ⊢
    rw [← sub_add_sub_cancel z (Λ.bk G n (k + 1) y)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.trans (hμa k)) (hstep k hk y (anti hk hy)))
  · rintro k hk w hw ⟨a, ha⟩
    obtain ⟨y, hy, rfl⟩ := hsur a
    rw [hβ' _ hk.le y hy] at ha
    have hyk : y ∈ T.W k := anti hk.le hy
    have h1 : w * y⁻¹ ∈ T.W k := mul_mem hw (inv_mem hyk)
    have h2 := levelForm_map_mul Λ G n k _ h1 y hyk
    rw [inv_mul_cancel_right] at h2
    rw [h2, add_sub_cancel_right] at ha
    have h3 : w * y⁻¹ ∈ T.W (k + 1) := by
      by_contra h4
      obtain ⟨l, hl, hl'⟩ := hm0 k hk.le _ h1 h4
      refine absurd ((norm_mul_le_norm_levelForm Λ G n k _ l hl).trans ha) (not_le.mpr ((hμm _ _ hl).trans_le ?_))
      exact mul_le_mul_of_nonneg_right hl' (by positivity)
    simpa using mul_mem h3 (anti hk hy)
  · intro x x' h
    unfold LeafModule₂.mul
    rw [c3 _ x x' (Classical.epsilon_spec hG0) h]
  · change tn ((T.b : G.CC) * G.io (twistedLineVal a + twistedLineVal a')) y = _
    rw [map_add, mul_add, b2]
  · intro x y w hw he hx ht
    obtain ⟨t, a', h1, h2, h3⟩ := b5 x y _ he ht
    obtain ⟨y', hy', rfl⟩ := hsur a'
    refine hst t h1 (h2.trans hx) w hw y' hy' ?_
    rw [← G.io_norm, ← Λ.z_eq y' hy']
    simp only [map_add, map_mul, map_natCast]
    exact h3
  · intro τ
    obtain ⟨j, j0, h1, h2, -, h4, h5⟩ := hIσ τ.1 τ.2
    refine ⟨_, _, hGd j j0 _ h1 (by rw [h5, norm_zero, zero_mul]; exact (mul_pos (hμ0 i) (hG.1 0).1).le) fun a => ?_⟩
    rw [h4, hsm, map_mul, map_natCast, h2, map_mul]
    ring
  · intro k hk w hw
    obtain ⟨g0, G0, ι, ψ, hS, hκ⟩ := hlev k hk
    obtain ⟨j, j0, h1, h2, h3, h4, h5, h6⟩ := hIv k g0 G0 ι ψ (μ k) hk hS (hμ0 k).le (fun j hj => hμB j k hj) w hw
    have hio : ∀ a, j.γ (G.io a) = G.io a := fun a => by rw [← hS.2.2.1, h2]
    refine ⟨_, _, hGd j j0 _ h1 ?_ fun a => by rw [h4, one_mul, map_mul, map_natCast, hio], fun x y he => ?_,
      fun x hx => ?_⟩
    · rw [h5, ← map_natCast G.io, ← map_mul, G.io_norm]
      exact ha1 w (anti (Nat.zero_le k) hw)
    · change tn (j.a 1) (ac j.γ (j.u 1) y) = _
      rw [(b7 j).2.2.1 hio h4 x y he, h5]
      rfl
    · obtain ⟨κ, a, ha⟩ := hκ x hx
      obtain ⟨z, hz⟩ := hc_psi Λ G n hS a
      change ‖x - ψ κ - hcB Λ G n k a‖ ≤ μ k at ha
      rw [hz] at ha
      refine mem_latticeImageThickening_of_norm_le _ _ ?_
      change ‖j.u 0 * j.γ x + j.a 0 - x + Λ.bk G n k w‖ ≤ μ k
      have h7 : j.u 0 * j.γ x + j.a 0 - x + Λ.bk G n k w =
          (j.γ (x - ψ κ - ψ z) + -(x - ψ κ - ψ z)) + (j.a 0 + Λ.bk G n k w) := by
        rw [h3, map_sub, map_sub, h2, h2]; ring
      rw [h7]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h6)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [j.γ_norm]) (by rwa [norm_neg]))

end
end AbsoluteGrothendieck.TM.HolonomyTower.SingleLevelForms
