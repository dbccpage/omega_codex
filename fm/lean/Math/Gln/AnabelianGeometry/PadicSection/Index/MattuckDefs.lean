import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open Filter Topology ContinuousLinearMap

variable {C E F F' G : Type} [NontriviallyNormedField C] [NormedAddCommGroup E] [NormedSpace C E]
  [NormedAddCommGroup F] [NormedSpace C F] [NormedAddCommGroup F'] [NormedSpace C F']

def HasChartDeriv (c : E → G) (f : F → G) (L : F →L[C] E) : Prop :=
  ∃ φ : F → E, φ 0 = 0 ∧ HasStrictFDerivAt φ L 0 ∧ ∀ᶠ x in 𝓝 0, c (φ x) = f x

def HasTangent (c : E → G) (f : C → G) (v : E) : Prop := HasChartDeriv c f (toSpanSingleton C v)

variable {c : E → G} {f f' : F → G} {L L' : F →L[C] E}

theorem tendsto_zero_of_hasStrictFDerivAt {φ : F → E} (h0 : φ 0 = 0) (h : HasStrictFDerivAt φ L 0) :
    Tendsto φ (𝓝 0) (𝓝 0) := h0 ▸ h.continuousAt.tendsto

theorem hasChartDeriv_self (c : E → G) : HasChartDeriv c c (.id C E) :=
  ⟨id, rfl, hasStrictFDerivAt_id 0, .of_forall fun _ => rfl⟩

theorem HasChartDeriv.congr (h : HasChartDeriv c f L) (hf : ∀ᶠ x in 𝓝 0, f x = f' x) :
    HasChartDeriv c f' L := by
  obtain ⟨φ, h0, hd, he⟩ := h
  exact ⟨φ, h0, hd, EventuallyEq.trans he hf⟩

theorem HasChartDeriv.comp (h : HasChartDeriv c f L) {ψ : F' → F} {T : F' →L[C] F} (hψ0 : ψ 0 = 0)
    (hψ : HasStrictFDerivAt ψ T 0) : HasChartDeriv c (fun x => f (ψ x)) (L.comp T) := by
  obtain ⟨φ, h0, hd, he⟩ := h
  exact ⟨fun x => φ (ψ x), by simp only [hψ0, h0], (hψ0 ▸ hd).comp 0 hψ,
    (tendsto_zero_of_hasStrictFDerivAt hψ0 hψ).eventually he⟩

theorem HasChartDeriv.comp_linear (h : HasChartDeriv c f L) (T : F' →L[C] F) :
    HasChartDeriv c (fun x => f (T x)) (L.comp T) := h.comp (map_zero T) T.hasStrictFDerivAt

theorem HasChartDeriv.eventually_mem (h : HasChartDeriv c f L) {U : Set G}
    (hU : ∀ᶠ a in 𝓝 0, c a ∈ U) : ∀ᶠ x in 𝓝 0, f x ∈ U := by
  obtain ⟨φ, h0, hd, he⟩ := h
  filter_upwards [he, (tendsto_zero_of_hasStrictFDerivAt h0 hd).eventually hU] with x h1 h2
  exact h1 ▸ h2

theorem HasChartDeriv.hasTangent {f : C → G} {L : C →L[C] E} (h : HasChartDeriv c f L) :
    HasTangent c f (L 1) := by
  rwa [HasTangent, show toSpanSingleton C (L 1) = L by ext; simp]

variable [AddCommGroup G]

variable (C) in
structure IsGroupChart (c : E → G) : Prop where
  map_zero : c 0 = 0
  injective : ∀ᶠ q : E × E in 𝓝 0, c q.1 = c q.2 → q.1 = q.2
  law : HasChartDeriv c (fun q : E × E => c q.1 + c q.2) (fst C E E + snd C E E)

theorem IsGroupChart.add (hc : IsGroupChart C c) (h : HasChartDeriv c f L)
    (h' : HasChartDeriv c f' L') : HasChartDeriv c (fun x => f x + f' x) (L + L') := by
  obtain ⟨φ, h0, hd, he⟩ := h
  obtain ⟨φ', h0', hd', he'⟩ := h'
  refine HasChartDeriv.congr (hc.law.comp (by simp [h0, h0']) (hd.prodMk hd')) ?_
  filter_upwards [he, he'] with x h1 h2
  rw [h1, h2]

theorem IsGroupChart.sum (hc : IsGroupChart C c) {I : Type} (s : Finset I) {f : I → F → G}
    {L : I → F →L[C] E} (h : ∀ i, HasChartDeriv c (f i) (L i)) :
    HasChartDeriv c (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ => 0, rfl, hasStrictFDerivAt_const _ _, .of_forall fun _ => hc.map_zero⟩
  | cons i s hi ih => simpa only [Finset.sum_cons] using hc.add (h i) ih

def rationalTangents {p g : ℕ} [Fact p.Prime] (c : (Fin g → ℂ_[p]) → G)
    (Γ : Subgroup (AbsGalois p)) (A : AddSubgroup G) : Set (Fin g → ℂ_[p]) :=
  {v | ∃ f : ℂ_[p] → G, HasTangent c f v ∧ ∀ᶠ t : PadicAlgCl p in 𝓝 0,
    (∀ γ ∈ Γ, γ t = t) → f (algebraMap (PadicAlgCl p) ℂ_[p] t) ∈ A}

def HasGrowth (n e : ℕ) (V : AddSubgroup G) : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, ∃ x : Fin (n ^ (m * e)) → G, (∀ i, x i ∈ V) ∧
    ∀ i j, ∀ z ∈ V, x i - x j = n ^ (m + m₀) • z → i = j

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
