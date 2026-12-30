import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.AuxiliaryLineShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma adm_const {x : ℝ} {Z : Type} {S : Set Z} {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre)
    {u : Z → ℂ} (hu : ∀ z ∈ S, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i) :
    IsAdmissibleParametricConfiguration W c i x S u (pre.map constGroupFamily) := by
  obtain ⟨⟨cf₀, rest, rfl⟩, h2, h3⟩ := hpre
  refine ⟨hu, ⟨constGroupFamily ((0 : ℂ), cf₀), rest.map constGroupFamily, by simp, fun z _ => rfl⟩, ?_, ?_⟩
  · intro G hG
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hG
    obtain ⟨hl, h0, hp⟩ := h2 g hg
    exact ⟨fun a => (hp _ (List.get_mem _ _)).1, hl, fun z _ => ⟨h0, fun a => (hp _ (List.get_mem _ _)).2⟩⟩
  · intro G hG
    simp only [List.map_cons, List.tail_cons] at hG
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hG
    exact fun z _ => h3 g (by simpa using hg)

lemma adm_true {x : ℝ} {Z : Type} {S : Set Z} {u : Z → ℂ} (hu : ∀ z ∈ S, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i)
    {m : ℕ} {π : Fin m → B.Form} {s : Z → Fin m → ℂ} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R)
    (hs : ∀ z ∈ S, ∀ a, |(s z a).re| ≤ x) :
    IsAdmissibleParametricConfiguration W c i x S u [newG (fun _ => 0) π s] := by
  refine ⟨hu, ⟨_, [], rfl, fun z _ => rfl⟩, ?_, by simp⟩
  intro G hG
  simp only [List.mem_singleton] at hG; subst hG
  exact ⟨hπ, hm, fun z hz => ⟨by simp [newG], hs z hz⟩⟩

lemma true_ev {Z : Type} {m : ℕ} (π : Fin m → B.Form) (s : Z → Fin m → ℂ) (z : Z) (gs : List (Grp B)) :
    ([newG (fun _ => (0 : ℂ)) π s] : List (ParametricGroup B Z)).map (fun G : ParametricGroup B Z => G.ev z) ++ gs =
      ((0 : ℂ), List.ofFn fun a => (π a, s z a)) :: gs := rfl

lemma const_ev {Z : Type} (pre : List (Grp B)) (z : Z) (gs : List (Grp B)) :
    (pre.map (constGroupFamily (Z := Z))).map (fun G : ParametricGroup B Z => G.ev z) ++ gs = pre ++ gs := by
  rw [map_constGroupFamily_ev]

lemma ofFn_get_eq (cf : List (Ptc B)) :
    List.ofFn (fun a : Fin cf.length => ((cf.get a).1, (cf.get a).2)) = cf := by
  simp

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo) {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν)
  {Y ρ Lk : ℝ} (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk) (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ ρ) (hσ : |σ| ≤ x)
include H X hkc hLk hkb hρ hσ

theorem appended_group_continuousOn_and_norm_le (k : ℕ) (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
    {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre) (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R)
    (α : ℂ × P → ℂ) (hα : ContinuousOn α (U ×ˢ V)) (hα' : ∀ z ∈ U ×ˢ V, 2 * x + W.ι i / 2 ≤ (α z).re)
    (s : ℂ × P → Fin m → ℂ) (hs : ∀ a, ContinuousOn (fun z => s z a) (U ×ˢ V))
    (hs' : ∀ z ∈ U ×ˢ V, ∀ a, |(s z a).re| ≤ x) (hlen : (pre.length + 1 + k) * c.R ≤ P₀) :
    ContinuousOn (fun z => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ ((α z, List.ofFn fun a => (π a, s z a)) :: gs))) (U ×ˢ V) ∧
      ∀ z ∈ U ×ˢ V, ‖auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ ((α z, List.ofFn fun a => (π a, s z a)) :: gs))‖ ≤
          BdI Km M P₀ nla nlo * (Kν * Lk) ^ k := by
  have hA := adm_pre hpre (S := U ×ˢ V) (u := fun _ => u) (fun _ _ => ⟨hu0, hux⟩) hπ hm H.hx H.hι.le hα' hs'
  have := continuousOn_auxAt_and_norm_le X hkc hLk hkb k P U V _ _ (BdI_nonneg H)
    (highRankIntegrand_iterated_bound H ρ σ hρ hσ k P U V (fun _ => u) _ hA (by simpa using hlen) continuousOn_const (fun G hG => by
      rcases List.mem_append.1 hG with hG | hG
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
        exact ⟨continuousOn_const, fun a => continuousOn_const⟩
      · simp only [List.mem_singleton] at hG; subst hG
        exact ⟨hα, hs⟩))
  simp only [pre_ev] at this
  exact this

theorem ext_DP (k : ℕ) (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
    (hU : IsOpen U) {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre) (u : ℂ) (hu0 : 0 ≤ u.re)
    (hux : x ≤ u.re + 2 * W.ι i)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R)
    (α : ℂ × P → ℂ) (hα : ContinuousOn α (U ×ˢ V)) (hα' : ∀ z ∈ U ×ˢ V, 2 * x + W.ι i / 2 ≤ (α z).re)
    (hαd : ∀ p ∈ V, DifferentiableOn ℂ (fun w => α (w, p)) U)
    (s : ℂ × P → Fin m → ℂ) (hs : ∀ a, ContinuousOn (fun z => s z a) (U ×ˢ V))
    (hsd : ∀ a, ∀ p ∈ V, DifferentiableOn ℂ (fun w => s (w, p) a) U)
    (hs' : ∀ z ∈ U ×ˢ V, ∀ a, |(s z a).re| ≤ x) (hlen : (pre.length + 1 + k) * c.R ≤ P₀) :
    ∀ p ∈ V, DifferentiableOn ℂ (fun w => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ ((α (w, p), List.ofFn fun a => (π a, s (w, p) a)) :: gs))) U := by
  have hA := adm_pre hpre (S := U ×ˢ V) (u := fun _ => u) (fun _ _ => ⟨hu0, hux⟩) hπ hm H.hx H.hι.le hα' hs'
  have := differentiableOn_auxAt X hkc hLk hkb k P U V _ _ hU (BdI_nonneg H)
    (highRankIntegrand_iterated_bound H ρ σ hρ hσ k P U V (fun _ => u) _ hA (by simpa using hlen) continuousOn_const (fun G hG => by
      rcases List.mem_append.1 hG with hG | hG
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
        exact ⟨continuousOn_const, fun a => continuousOn_const⟩
      · simp only [List.mem_singleton] at hG; subst hG
        exact ⟨hα, hs⟩))
    (DP_of H ρ σ hρ hσ k P U V (fun _ => u) _ hU hA (by simpa using hlen) (fun _ _ => differentiableOn_const _)
      (fun G hG => by
        rcases List.mem_append.1 hG with hG | hG
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
          exact ⟨fun _ _ => differentiableOn_const _, fun a _ _ => differentiableOn_const _⟩
        · simp only [List.mem_singleton] at hG; subst hG
          exact ⟨hαd, hsd⟩))
  simp only [pre_ev] at this
  exact this

theorem principal_group_continuousOn_and_norm_le (k : ℕ) (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
    (u : ℂ × P → ℂ) (hu : ContinuousOn u (U ×ˢ V)) (hu' : ∀ z ∈ U ×ˢ V, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R)
    (s : ℂ × P → Fin m → ℂ) (hs : ∀ a, ContinuousOn (fun z => s z a) (U ×ˢ V))
    (hs' : ∀ z ∈ U ×ˢ V, ∀ a, |(s z a).re| ≤ x) (hlen : (1 + k) * c.R ≤ P₀) :
    ContinuousOn (fun z => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo (u z) (((0 : ℂ), List.ofFn fun a => (π a, s z a)) :: gs)) (U ×ˢ V) ∧
      ∀ z ∈ U ×ˢ V, ‖auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo (u z) (((0 : ℂ), List.ofFn fun a => (π a, s z a)) :: gs)‖ ≤
          BdI Km M P₀ nla nlo * (Kν * Lk) ^ k := by
  have hA := adm_true (S := U ×ˢ V) hu' hπ hm hs'
  exact continuousOn_auxAt_and_norm_le X hkc hLk hkb k P U V _ _ (BdI_nonneg H)
    (highRankIntegrand_iterated_bound H ρ σ hρ hσ k P U V u _ hA (by simpa using hlen) hu (fun G hG => by
      simp only [List.mem_singleton] at hG; subst hG
      exact ⟨continuousOn_const, hs⟩))

theorem true_DP (k : ℕ) (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
    (hU : IsOpen U) (u : ℂ × P → ℂ) (hu : ContinuousOn u (U ×ˢ V))
    (hud : ∀ p ∈ V, DifferentiableOn ℂ (fun w => u (w, p)) U)
    (hu' : ∀ z ∈ U ×ˢ V, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R)
    (s : ℂ × P → Fin m → ℂ) (hs : ∀ a, ContinuousOn (fun z => s z a) (U ×ˢ V))
    (hsd : ∀ a, ∀ p ∈ V, DifferentiableOn ℂ (fun w => s (w, p) a) U)
    (hs' : ∀ z ∈ U ×ˢ V, ∀ a, |(s z a).re| ≤ x) (hlen : (1 + k) * c.R ≤ P₀) :
    ∀ p ∈ V, DifferentiableOn ℂ (fun w => auxAt W c i Y ρ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo (u (w, p)) (((0 : ℂ), List.ofFn fun a => (π a, s (w, p) a)) :: gs)) U := by
  have hA := adm_true (S := U ×ˢ V) hu' hπ hm hs'
  exact differentiableOn_auxAt X hkc hLk hkb k P U V _ _ hU (BdI_nonneg H)
    (highRankIntegrand_iterated_bound H ρ σ hρ hσ k P U V u _ hA (by simpa using hlen) hu (fun G hG => by
      simp only [List.mem_singleton] at hG; subst hG
      exact ⟨continuousOn_const, hs⟩))
    (DP_of H ρ σ hρ hσ k P U V u _ hU hA (by simpa using hlen) hud (fun G hG => by
      simp only [List.mem_singleton] at hG; subst hG
      exact ⟨fun _ _ => differentiableOn_const _, hsd⟩))

end

end ArtinGaloisProofs.A6High
