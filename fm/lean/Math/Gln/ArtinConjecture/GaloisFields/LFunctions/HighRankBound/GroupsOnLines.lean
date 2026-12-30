import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.IntegrandHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def lineParametricGroup {P : Type} (ρ σ : ℝ) {m : ℕ} (π : Fin m → B.Form) : ParametricGroup B (ℂ × (P × ℝ × (Fin m → ℝ))) :=
  ⟨m, fun q => (ρ : ℂ) + q.2.2.1 * I, π, fun q a => (σ : ℂ) + q.2.2.2 a * I⟩

def prj {P : Type} {m : ℕ} : ℂ × (P × ℝ × (Fin m → ℝ)) → ℂ × P := fun q => (q.1, q.2.1)

lemma ext_eq {P : Type} (ρ σ : ℝ) {m : ℕ} (π : Fin m → B.Form) (L : List (ParametricGroup B (ℂ × P)))
    (q : ℂ × (P × ℝ × (Fin m → ℝ))) (gs : List (Grp B)) :
    L.map (·.ev (prj q)) ++ (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs) =
      (L.map (fun G : ParametricGroup B (ℂ × P) => G.comp prj) ++ [lineParametricGroup ρ σ π]).map
        (fun G : ParametricGroup B (ℂ × (P × ℝ × (Fin m → ℝ))) => G.ev q) ++ gs := by
  rw [List.map_append, List.map_map, List.append_assoc]; rfl

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
include H

lemma adm_ext {P : Type} {U : Set ℂ} {V : Set P} {u : ℂ × P → ℂ} {L : List (ParametricGroup B (ℂ × P))}
    (hA : IsAdmissibleParametricConfiguration W c i x (U ×ˢ V) u L) {ρ σ : ℝ} (hρ : 2 * x + W.ι i / 2 ≤ ρ) (hσ : |σ| ≤ x)
    {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R) :
    IsAdmissibleParametricConfiguration W c i x (U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m))) (u ∘ prj)
      (L.map (fun G : ParametricGroup B (ℂ × P) => G.comp prj) ++ [lineParametricGroup ρ σ π]) := by
  have hmap : ∀ q ∈ U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m)), prj q ∈ U ×ˢ V :=
    fun q hq => ⟨hq.1, hq.2.1⟩
  obtain ⟨h1, ⟨G₀, L', rfl, h0⟩, h3, h4⟩ := hA
  have hρ0 : 0 ≤ ρ := by linarith [H.hx, H.hι]
  refine ⟨fun q hq => h1 _ (hmap q hq), ⟨G₀.comp prj, L'.map (fun G : ParametricGroup B (ℂ × P) => G.comp prj) ++ [lineParametricGroup ρ σ π], by simp,
    fun q hq => h0 _ (hmap q hq)⟩, ?_, ?_⟩
  · intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
      obtain ⟨a1, a2, a3⟩ := h3 G' hG'
      exact ⟨a1, a2, fun q hq => a3 _ (hmap q hq)⟩
    · simp only [List.mem_singleton] at hG; subst hG
      refine ⟨hπ, hm, fun q _ => ⟨by simp [lineParametricGroup, hρ0], fun a => by simpa [lineParametricGroup] using hσ⟩⟩
  · intro G hG
    simp only [List.map_cons, List.cons_append, List.tail_cons] at hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
      exact fun q hq => h4 G' (by simpa using hG') _ (hmap q hq)
    · simp only [List.mem_singleton] at hG; subst hG
      intro q _; simpa [lineParametricGroup] using hρ

theorem highRankIntegrand_iterated_bound (ρ σ : ℝ) (hρ : 2 * x + W.ι i / 2 ≤ ρ) (hσ : |σ| ≤ x) (k : ℕ) :
    ∀ (P : Type) [TopologicalSpace P] (U : Set ℂ) (V : Set P) (u : ℂ × P → ℂ) (L : List (ParametricGroup B (ℂ × P))),
      IsAdmissibleParametricConfiguration W c i x (U ×ˢ V) u L → (L.length + k) * c.R ≤ P₀ → ContinuousOn u (U ×ˢ V) →
      (∀ G ∈ L, ContinuousOn G.α (U ×ˢ V) ∧ ∀ a, ContinuousOn (fun z => G.s z a) (U ×ˢ V)) →
      IsContinuousBoundedIterated W c i ρ σ (Km * (((P₀ : ℝ) + 1) * M) ^ (P₀ ^ 2 + P₀ + nla + nlo)) k P U V
        (fun z gs => HighRankIntegrand W c i a₀ la lo (u z) (L.map (·.ev z) ++ gs)) := by
  induction k with
  | zero =>
    intro P _ U V u L hA hP hu hL
    simp only [IsContinuousBoundedIterated, List.append_nil]
    exact ⟨base_cont H hA (by simpa using hP) hu hL, base_bound H hA (by simpa using hP)⟩
  | succ k ih =>
    intro P _ U V u L hA hP hu hL m π hπ hm
    have e : (fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs =>
        HighRankIntegrand W c i a₀ la lo (u (q.1, q.2.1)) (L.map (·.ev (q.1, q.2.1)) ++
          (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs))) =
        fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs => HighRankIntegrand W c i a₀ la lo ((u ∘ prj) q)
          ((L.map (fun G : ParametricGroup B (ℂ × P) => G.comp prj) ++ [lineParametricGroup ρ σ π]).map
            (fun G : ParametricGroup B (ℂ × (P × ℝ × (Fin m → ℝ))) => G.ev q) ++ gs) := by
      funext q gs; rw [← ext_eq]; rfl
    show IsContinuousBoundedIterated W c i ρ σ _ k _ U _ (fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs =>
      HighRankIntegrand W c i a₀ la lo (u (q.1, q.2.1)) (L.map (·.ev (q.1, q.2.1)) ++
          (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs)))
    rw [e]
    have hmap : Set.MapsTo prj (U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m))) (U ×ˢ V) :=
      fun q hq => ⟨hq.1, hq.2.1⟩
    have hprj : Continuous (prj (P := P) (m := m)) := by unfold prj; fun_prop
    refine ih _ U _ _ _ (adm_ext H hA hρ hσ hπ hm) ?_ (hu.comp hprj.continuousOn hmap) ?_
    · simp only [List.length_append, List.length_map, List.length_singleton]
      calc (L.length + 1 + k) * c.R = (L.length + (k + 1)) * c.R := by ring
        _ ≤ P₀ := hP
    · intro G hG
      rcases List.mem_append.1 hG with hG | hG
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
        exact ⟨(hL G' hG').1.comp hprj.continuousOn hmap,
          fun a => ((hL G' hG').2 a).comp hprj.continuousOn hmap⟩
      · simp only [List.mem_singleton] at hG; subst hG
        exact ⟨by simp only [lineParametricGroup]; fun_prop, fun a => by simp only [lineParametricGroup]; fun_prop⟩

theorem DP_of (ρ σ : ℝ) (hρ : 2 * x + W.ι i / 2 ≤ ρ) (hσ : |σ| ≤ x) (k : ℕ) :
    ∀ (P : Type) [TopologicalSpace P] (U : Set ℂ) (V : Set P) (u : ℂ × P → ℂ) (L : List (ParametricGroup B (ℂ × P))),
      IsOpen U → IsAdmissibleParametricConfiguration W c i x (U ×ˢ V) u L → (L.length + k) * c.R ≤ P₀ →
      (∀ p ∈ V, DifferentiableOn ℂ (fun w => u (w, p)) U) →
      (∀ G ∈ L, (∀ p ∈ V, DifferentiableOn ℂ (fun w => G.α (w, p)) U) ∧
        ∀ a, ∀ p ∈ V, DifferentiableOn ℂ (fun w => G.s (w, p) a) U) →
      IteratedHolomorphyFirstVariable W c i ρ σ k P U V (fun z gs => HighRankIntegrand W c i a₀ la lo (u z) (L.map (·.ev z) ++ gs)) := by
  induction k with
  | zero =>
    intro P _ U V u L hU hA hP hu hL
    simp only [IteratedHolomorphyFirstVariable, List.append_nil]
    exact base_diff H hU hA (by simpa using hP) hu hL
  | succ k ih =>
    intro P _ U V u L hU hA hP hu hL m π hπ hm
    have e : (fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs =>
        HighRankIntegrand W c i a₀ la lo (u (q.1, q.2.1)) (L.map (·.ev (q.1, q.2.1)) ++
          (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs))) =
        fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs => HighRankIntegrand W c i a₀ la lo ((u ∘ prj) q)
          ((L.map (fun G : ParametricGroup B (ℂ × P) => G.comp prj) ++ [lineParametricGroup ρ σ π]).map
            (fun G : ParametricGroup B (ℂ × (P × ℝ × (Fin m → ℝ))) => G.ev q) ++ gs) := by
      funext q gs; rw [← ext_eq]; rfl
    show IteratedHolomorphyFirstVariable W c i ρ σ k _ U _ (fun (q : ℂ × (P × ℝ × (Fin m → ℝ))) gs =>
      HighRankIntegrand W c i a₀ la lo (u (q.1, q.2.1)) (L.map (·.ev (q.1, q.2.1)) ++
          (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs)))
    rw [e]
    refine ih _ U _ _ _ hU (adm_ext H hA hρ hσ hπ hm) ?_ ?_ ?_
    · simp only [List.length_append, List.length_map, List.length_singleton]
      calc (L.length + 1 + k) * c.R = (L.length + (k + 1)) * c.R := by ring
        _ ≤ P₀ := hP
    · intro q hq; exact hu q.1 hq.1
    · intro G hG
      rcases List.mem_append.1 hG with hG | hG
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
        exact ⟨fun q hq => (hL G' hG').1 q.1 hq.1, fun a q hq => (hL G' hG').2 a q.1 hq.1⟩
      · simp only [List.mem_singleton] at hG; subst hG
        exact ⟨fun q _ => by simp only [lineParametricGroup]; exact differentiableOn_const _, fun a q _ => by
          simp only [lineParametricGroup]; exact differentiableOn_const _⟩

end

end ArtinGaloisProofs.A6High
