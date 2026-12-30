import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.KoecherBody
import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.OpenDualCone

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ArtinGaloisProofs.KoecherBodySupportingFunctional
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

theorem main (KA : KoecherMinimumAttained) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω S : Set E) (H : KoecherHypotheses Ω S) (x : E) (hx : x ∈ Ω) :
    ∃ F ∈ argminCells Ω S, ∃ t : ℝ, 0 < t ∧ t • x ∈ convexHull ℝ (↑F : Set E) := by
  have hΩ := H.cone
  have hsubcl : ∀ y ∈ Ω, y ∈ closure Ω := fun y hy => subset_closure hy
  have hne0 : ∀ y ∈ Ω, y ≠ 0 := fun y hy h => hΩ.2.2.2.1 (h ▸ hy)
  obtain ⟨ξ, hξ⟩ := (dualOpen_holds E Ω hΩ).2.1
  set ℓ₀ : E →L[ℝ] ℝ := innerSL ℝ ξ with hℓ₀def
  have hℓ₀ : ∀ z ∈ closure Ω, z ≠ 0 → 0 < ℓ₀ z := by
    intro z hz hz0
    rw [hℓ₀def, innerSL_apply_apply]
    exact hξ z hz hz0
  obtain ⟨-, s₀, hs₀, hmin₀⟩ := KA E Ω S H ℓ₀ hℓ₀
  have hm₀ : 0 < ℓ₀ s₀ := hℓ₀ s₀ (hsubcl _ (H.sub hs₀)) (hne0 _ (H.sub hs₀))
  have hC₀ := body_ge ℓ₀ (ℓ₀ s₀) (pos_nonneg ℓ₀ hℓ₀) hmin₀
  have hxpos : 0 < ℓ₀ x := hℓ₀ x (hsubcl x hx) (hne0 x hx)
  have hcs : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  set T : Set ℝ := {t | t • x ∈ body Ω S} with hTdef
  have hTc : IsClosed T := (body_closed Ω S).preimage hcs
  obtain ⟨T₁, -, hT₁⟩ := ray_in hΩ H.ne hx
  have hTlb : ∀ t ∈ T, ℓ₀ s₀ / ℓ₀ x ≤ t := by
    intro t ht
    have := hC₀ _ ht
    rw [map_smul, smul_eq_mul] at this
    rw [div_le_iff₀ hxpos]; exact this
  have hTb : BddBelow T := ⟨_, hTlb⟩
  set t₀ := sInf T with ht₀def
  have ht₀T : t₀ ∈ T := hTc.csInf_mem ⟨T₁, hT₁⟩ hTb
  have ht₀pos : 0 < t₀ := lt_of_lt_of_le (div_pos hm₀ hxpos) (hTlb _ ht₀T)
  set p := t₀ • x with hpdef
  have hpC : p ∈ body Ω S := ht₀T
  have hpΩ : p ∈ Ω := hΩ.2.2.2.2.1 x hx t₀ ht₀pos
  have hpint : p ∉ interior (body Ω S) := by
    intro hp
    have hev : ∀ᶠ t in 𝓝 t₀, t • x ∈ interior (body Ω S) :=
      (hcs.tendsto t₀).eventually (isOpen_interior.mem_nhds hp)
    obtain ⟨t, htlt, ht⟩ := hev.exists_lt
    have htT : t ∈ T := show t • x ∈ body Ω S from interior_subset (s := body Ω S) ht
    have := csInf_le hTb htT
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (body_convex (S := S) hΩ).interior isOpen_interior hpint
  set ℓ : E →L[ℝ] ℝ := -f with hℓdef
  have hℓapp : ∀ y, ℓ y = - f y := fun y => rfl
  have hintne : (interior (body Ω S)).Nonempty := ⟨_, add_interior hΩ hpC hpΩ⟩
  have hℓC : ∀ y ∈ body Ω S, ℓ p ≤ ℓ y := by
    intro y hy
    have hy' : y ∈ closure (interior (body Ω S)) := by
      rw [(body_convex hΩ).closure_interior_eq_closure_of_nonempty_interior hintne,
        (body_closed Ω S).closure_eq]
      exact hy
    refine closure_minimal (fun a ha => ?_) (isClosed_le continuous_const ℓ.continuous) hy'
    have := hf a ha
    show ℓ p ≤ ℓ a
    rw [hℓapp, hℓapp]; linarith
  have hℓΩ : ∀ z ∈ Ω, 0 < ℓ z := by
    intro z hz
    have := hf _ (add_interior hΩ hpC hz)
    rw [map_add] at this
    rw [hℓapp]; linarith
  have hℓp : 0 < ℓ p := hℓΩ p hpΩ
  have hℓcl : ∀ z ∈ closure Ω, 0 ≤ ℓ z := fun z hz =>
    closure_minimal (fun y hy => (hℓΩ y hy).le) (isClosed_le continuous_const ℓ.continuous) hz
  have hℓD : ∀ b ∈ closure Ω, b ≠ 0 → 0 < ℓ b := by
    intro b hb hb0
    by_contra hcon
    have hb' : ℓ b = 0 := le_antisymm (not_lt.1 hcon) (hℓcl b hb)
    obtain ⟨s, hs, hlt⟩ := H.bd ℓ (fun y hy => (hℓΩ y hy).le) ⟨b, hb, hb0, hb'⟩ (ℓ p) hℓp
    linarith [hℓC s (sub_body hΩ hs)]
  obtain ⟨hfin, s₁, hs₁, hmin⟩ := KA E Ω S H ℓ hℓD
  set m := ℓ s₁ with hmdef
  have hpm : ℓ p ≤ m := hℓC s₁ (sub_body hΩ hs₁)
  set F : Finset E := (hfin m).toFinset with hFdef
  have hFset : (↑F : Set E) = {s | s ∈ S ∧ ℓ s ≤ m} := Set.Finite.coe_toFinset _
  have hFmem : ∀ s, s ∈ F ↔ s ∈ S ∧ ℓ s ≤ m := fun s => by
    rw [← Finset.mem_coe, hFset]; rfl
  have hFcell : F ∈ argminCells Ω S := by
    refine ⟨⟨s₁, (hFmem s₁).2 ⟨hs₁, le_rfl⟩⟩, ℓ, hℓD, ?_⟩
    rw [hFset]
    ext s
    constructor
    · rintro ⟨hs, hsm⟩; exact ⟨hs, fun t ht => hsm.trans (hmin t ht)⟩
    · rintro ⟨hs, hst⟩; exact ⟨hs, hst s₁ hs₁⟩
  refine ⟨F, hFcell, t₀, ht₀pos, ?_⟩
  by_contra hp
  obtain ⟨g, u, hgp, hgF⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (F.finite_toSet.isClosed_convexHull ℝ) hp
  obtain ⟨κ, hκ, hκle⟩ := kappa hΩ ℓ hℓD
  have hA := hfin (2 * m + 2)
  have E1 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * ‖g‖ < κ / 2 := by
    have : ContinuousAt (fun ε : ℝ => ε * ‖g‖) 0 := (continuous_id.mul continuous_const).continuousAt
    exact this.eventually_lt continuousAt_const (by simp [hκ])
  have E3 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * u < 1 := by
    have : ContinuousAt (fun ε : ℝ => ε * u) 0 := (continuous_id.mul continuous_const).continuousAt
    exact this.eventually_lt continuousAt_const (by simp)
  have E2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s ∈ {s | s ∈ S ∧ ℓ s ≤ 2 * m + 2}, m + ε * u ≤ ℓ s + ε * g s := by
    rw [eventually_all_finite hA]
    rintro s ⟨hs, -⟩
    rcases (hmin s hs).lt_or_eq with hlt | heq
    · have h1 : ContinuousAt (fun ε : ℝ => m + ε * u) 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      have h2 : ContinuousAt (fun ε : ℝ => ℓ s + ε * g s) 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      exact ((h1.eventually_lt h2 (by simpa using hlt)).mono fun ε h => h.le).filter_mono nhdsWithin_le_nhds
    · have hsF : s ∈ convexHull ℝ (↑F : Set E) :=
        subset_convexHull ℝ _ ((hFmem s).2 ⟨hs, heq.symm.le⟩)
      have hu := hgF s hsF
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have : ε * u ≤ ε * g s := mul_le_mul_of_nonneg_left hu.le (Set.mem_Ioi.1 hε).le
      rw [← heq]; linarith
  obtain ⟨ε, ⟨⟨h1, h3⟩, h2⟩, hε⟩ :=
    ((((E1.and E3).filter_mono nhdsWithin_le_nhds).and E2).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  set ℓ' : E →L[ℝ] ℝ := ℓ + ε • g with hℓ'def
  have hℓ'app : ∀ y, ℓ' y = ℓ y + ε * g y := fun y => rfl
  have hgbound : ∀ z, -(‖g‖ * ‖z‖) ≤ g z := by
    intro z
    have := g.le_opNorm z
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (g z)]
  have hmain : ∀ z ∈ closure Ω, ℓ z / 2 ≤ ℓ' z := by
    intro z hz
    have a1 := hκle z hz
    have a2 := mul_le_mul_of_nonneg_left (hgbound z) hε0.le
    have a3 := mul_le_mul_of_nonneg_right h1.le (norm_nonneg z)
    rw [hℓ'app]
    linarith
  have h0' : ∀ z ∈ closure Ω, 0 ≤ ℓ' z := fun z hz => le_trans (by linarith [hℓcl z hz]) (hmain z hz)
  have hS' : ∀ s ∈ S, m + ε * u ≤ ℓ' s := by
    intro s hs
    by_cases hsA : ℓ s ≤ 2 * m + 2
    · rw [hℓ'app]; exact h2 s ⟨hs, hsA⟩
    · have := hmain s (hsubcl s (H.sub hs))
      linarith
  have hfinal := body_ge ℓ' (m + ε * u) h0' hS' p hpC
  rw [hℓ'app] at hfinal
  have : ε * g p < ε * u := mul_lt_mul_of_pos_left hgp hε0
  linarith

end ArtinGaloisProofs.KoecherBodySupportingFunctional
