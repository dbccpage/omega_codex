import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.IntegrandBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base}

structure IntegrandHolomorphyHypotheses (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ))
    (x M Km Mb : ℝ) (P₀ nla nlo : ℕ) : Prop where
  hB : B.toPlaces.HasBoundedNormMultiplicity
  fin : ∃ F : Finset B.P, ∀ p ∉ F, a₀ p = 0 ∧ (∀ l ∈ la, l p = 0) ∧ ∀ l ∈ lo, l p = 0
  hΓ : ∀ gs : List (Grp B), ∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i = 1
  hpf : ∀ π π', W.Pool c i π → W.Pool c i π' →
    DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => W.pf v.1 (π, v.2.1) (π', v.2.2)) {v | |v.2.1.re| + |v.2.2.re| < v.1.re}
  hM : 1 ≤ M
  hx : 0 ≤ x
  hι : 0 < W.ι i
  pairFactor_bound : ∀ (γ : ℂ) (ξ ξ₁ : Ptc B), W.Pool c i ξ.1 → W.Pool c i ξ₁.1 → |ξ.2.re| ≤ x → |ξ₁.2.re| ≤ x →
      2 * x + W.ι i / 2 ≤ γ.re → ‖W.pf γ ξ ξ₁‖ ≤ M
  leg_bound : ∀ l ∈ la ++ lo, ∀ β : ℂ, x ≤ β.re + 2 * W.ι i → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖pr l (sh (W.chg ξ) β)‖ ≤ M
  source_bound : ∀ β : ℂ, x ≤ β.re + 2 * W.ι i → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖src W a₀ β (Sum.inl ξ.1, ξ.2)‖ ≤ M
  hball : ∀ (u : ℂ) (gs : List (Grp B)), 0 ≤ u.re →
      (∀ g ∈ gs, 0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) → particleCount gs ≤ P₀ →
      ∀ p, ‖(sh a₀ u + TotalGroupData W gs) p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)
  hmB : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ Km
  mean_continuous : ∀ (Z : Type) [TopologicalSpace Z] (S : Set Z) (a : Z → B.P → ℂ) (M' : ℝ),
    (∀ p, ContinuousOn (fun z => a z p) S) → (∀ z ∈ S, ∀ p, ‖a z p‖ ≤ M' * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      ContinuousOn (fun z => W.placewiseMean i 1 (a z)) S
  mdiff : ∀ (U : Set ℂ) (a : ℂ → B.P → ℂ) (M' : ℝ), IsOpen U → (∀ p, DifferentiableOn ℂ (fun z => a z p) U) →
    (∀ z ∈ U, ∀ p, ‖a z p‖ ≤ M' * (nm p : ℝ) ^ (-c.ϑ / 2)) → DifferentiableOn ℂ (fun z => W.placewiseMean i 1 (a z)) U
  hla : la.length ≤ nla
  hlo : lo.length ≤ nlo
  hKm : 0 ≤ Km

variable {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def IsAdmissibleParametricConfiguration (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (x : ℝ) {Z : Type} (S : Set Z) (u : Z → ℂ) (L : List (ParametricGroup B Z)) : Prop :=
  (∀ z ∈ S, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i) ∧
  (∃ G₀ L', L = G₀ :: L' ∧ ∀ z ∈ S, G₀.α z = 0) ∧
  (∀ G ∈ L, (∀ a, W.Pool c i (G.π a)) ∧ G.m ≤ c.R ∧ ∀ z ∈ S, 0 ≤ (G.α z).re ∧ ∀ a, |(G.s z a).re| ≤ x) ∧
  ∀ G ∈ L.tail, ∀ z ∈ S, 2 * x + W.ι i / 2 ≤ (G.α z).re

lemma particleCount_ev {Z : Type} (L : List (ParametricGroup B Z)) (z : Z) : particleCount (L.map (·.ev z)) = (L.map fun G => G.m).sum := by
  simp [particleCount, ParametricGroup.ev, List.map_map, Function.comp_def]

lemma sum_m_le {Z : Type} (L : List (ParametricGroup B Z)) (R : ℕ) (h : ∀ G ∈ L, G.m ≤ R) :
    (L.map fun G => G.m).sum ≤ L.length * R := by
  induction L with
  | nil => simp
  | cons G L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun G' h' => h G' (List.mem_cons_of_mem _ h')
    have := h G (List.mem_cons_self ..)
    nlinarith

section base
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
include H

lemma adm_groups {Z : Type} {S : Set Z} {u : Z → ℂ} {L : List (ParametricGroup B Z)} (hA : IsAdmissibleParametricConfiguration W c i x S u L)
    {z : Z} (hz : z ∈ S) : ∀ g ∈ L.map (·.ev z), 0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x := by
  intro g hg
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hp, -, h⟩ := hA.2.2.1 G hG
  refine ⟨(h z hz).1, fun ξ hξ => ?_⟩
  simp only [ParametricGroup.ev, List.mem_ofFn] at hξ
  obtain ⟨a, rfl⟩ := hξ
  exact ⟨hp a, (h z hz).2 a⟩

theorem base_bound {Z : Type} {S : Set Z} {u : Z → ℂ} {L : List (ParametricGroup B Z)} (hA : IsAdmissibleParametricConfiguration W c i x S u L)
    (hP : L.length * c.R ≤ P₀) :
    ∀ z ∈ S, ‖HighRankIntegrand W c i a₀ la lo (u z) (L.map (·.ev z))‖ ≤ Km * (((P₀ : ℝ) + 1) * M) ^ (P₀ ^ 2 + P₀ + nla + nlo) := by
  intro z hz
  obtain ⟨F, hF⟩ := H.fin
  obtain ⟨G₀, L', rfl, h0⟩ := hA.2.1
  have hg := adm_groups H hA hz
  have hnp : particleCount ((G₀ :: L').map (·.ev z)) ≤ P₀ := by
    rw [particleCount_ev]; exact (sum_m_le _ c.R fun G hG => (hA.2.2.1 G hG).2.1).trans hP
  have e : (G₀ :: L').map (·.ev z) = (((0 : ℂ), (G₀.ev z).2) :: L'.map (·.ev z)) := by
    simp [ParametricGroup.ev, h0 z hz]
  rw [e] at hg hnp ⊢
  have hu := hA.1 z hz
  refine norm_integrand_le₂ H.hB H.hΓ H.hM H.hx (by linarith [H.hι] : (0 : ℝ) ≤ W.ι i / 2) hF (u z) _ _
    (fun g hg' ξ hξ => (hg g hg').2 ξ hξ) ?_ H.pairFactor_bound ?_ ?_ ?_ hnp H.hla H.hlo
  · intro g hg'
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hg'
    exact hA.2.2.2 G (by simpa using hG) z hz
  · intro l hl β hβ ξ h1 h2; exact H.leg_bound l hl β (by linarith) ξ h1 h2
  · intro β hβ ξ h1 h2; exact H.source_bound β (by linarith) ξ h1 h2
  · exact H.hmB _ (H.hball _ _ hu.1 (fun g hg' => hg g hg') hnp)

theorem base_cont {Z : Type} [TopologicalSpace Z] {S : Set Z} {u : Z → ℂ} {L : List (ParametricGroup B Z)}
    (hA : IsAdmissibleParametricConfiguration W c i x S u L) (hP : L.length * c.R ≤ P₀) (hu : ContinuousOn u S)
    (hL : ∀ G ∈ L, ContinuousOn G.α S ∧ ∀ a, ContinuousOn (fun z => G.s z a) S) :
    ContinuousOn (fun z => HighRankIntegrand W c i a₀ la lo (u z) (L.map (·.ev z))) S := by
  obtain ⟨F, hF⟩ := H.fin
  have hC : IsClosedUnderEntireCalculus (fun f : Z → ℂ => ContinuousOn f S) :=
    ⟨fun a => continuousOn_const, fun f g hf hg => hf.add hg, fun f g hf hg => hf.mul hg,
      fun Fn hFn f hf => hFn.continuous.comp_continuousOn hf⟩
  refine integrand_regular hC H.hB S ?_ H.hpf ?_ H.hΓ hF x u hu L hL ?_ ?_ ?_
  · intro Fn D hD hFD f g h hf hg hh hmaps
    exact hFD.continuousOn.comp (hf.prodMk (hg.prodMk hh)) fun z hz => hmaps z hz
  · intro a ha ⟨M', hM'⟩; exact H.mean_continuous Z S a M' ha hM'
  · intro G hG; exact ⟨(hA.2.2.1 G hG).1, fun z hz => (hA.2.2.1 G hG).2.2 z hz⟩
  · intro G hG z hz; have := hA.2.2.2 G hG z hz; linarith [H.hι]
  · refine ⟨Mb, fun z hz p => H.hball _ _ (hA.1 z hz).1 (adm_groups H hA hz) ?_ p⟩
    rw [particleCount_ev]; exact (sum_m_le _ c.R fun G hG => (hA.2.2.1 G hG).2.1).trans hP

theorem base_diff {P : Type} [TopologicalSpace P] {U : Set ℂ} {V : Set P} (hU : IsOpen U)
    {u : ℂ × P → ℂ} {L : List (ParametricGroup B (ℂ × P))}
    (hA : IsAdmissibleParametricConfiguration W c i x (U ×ˢ V) u L) (hP : L.length * c.R ≤ P₀)
    (hu : ∀ p ∈ V, DifferentiableOn ℂ (fun w => u (w, p)) U)
    (hL : ∀ G ∈ L, (∀ p ∈ V, DifferentiableOn ℂ (fun w => G.α (w, p)) U) ∧
      ∀ a, ∀ p ∈ V, DifferentiableOn ℂ (fun w => G.s (w, p) a) U) :
    ∀ p ∈ V, DifferentiableOn ℂ (fun w => HighRankIntegrand W c i a₀ la lo (u (w, p)) (L.map (·.ev (w, p)))) U := by
  obtain ⟨F, hF⟩ := H.fin
  let Gd : (ℂ × P → ℂ) → Prop := fun f => ∀ p ∈ V, DifferentiableOn ℂ (fun w => f (w, p)) U
  have hC : IsClosedUnderEntireCalculus Gd :=
    ⟨fun a p _ => differentiableOn_const a, fun f g hf hg p hp => (hf p hp).add (hg p hp),
      fun f g hf hg p hp => (hf p hp).mul (hg p hp),
      fun Fn hFn f hf p hp => hFn.comp_differentiableOn (hf p hp)⟩
  have := integrand_regular (Gd := Gd) hC H.hB (U ×ˢ V) ?_ H.hpf ?_ H.hΓ hF x u hu L
    (fun G hG => ⟨(hL G hG).1, fun a => (hL G hG).2 a⟩) ?_ ?_ ?_
  · exact this
  · intro Fn D hD hFD f g h hf hg hh hmaps p hp
    exact hFD.comp ((hf p hp).prodMk ((hg p hp).prodMk (hh p hp))) fun w hw => hmaps (w, p) ⟨hw, hp⟩
  · intro a ha ⟨M', hM'⟩ p hp
    exact H.mdiff U (fun w => a (w, p)) M' hU (fun q => ha q p hp) fun w hw q => hM' (w, p) ⟨hw, hp⟩ q
  · intro G hG; exact ⟨(hA.2.2.1 G hG).1, fun z hz => (hA.2.2.1 G hG).2.2 z hz⟩
  · intro G hG z hz; have := hA.2.2.2 G hG z hz; linarith [H.hι]
  · refine ⟨Mb, fun z hz p => H.hball _ _ (hA.1 z hz).1 (adm_groups H hA hz) ?_ p⟩
    rw [particleCount_ev]; exact (sum_m_le _ c.R fun G hG => (hA.2.2.1 G hG).2.1).trans hP

end base

end ArtinGaloisProofs.A6High
