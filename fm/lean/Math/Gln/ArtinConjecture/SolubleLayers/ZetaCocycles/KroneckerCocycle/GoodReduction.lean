import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionSpecialFibre
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L L' : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ : (n × X.Φ → ℂ) → ℂ}

theorem goodHyp (hL : tors L = X.M n) : Good.Hyp L X.ι :=
  ⟨X.odd, ⟨X.j, fun _ => PadicComplex.norm_extends _ _⟩, hL ▸ ⟨1, funext fun a => a.2.1.map_one⟩, by
    rw [hL]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x * y, funext fun a => a.2.1.map_mul _ _⟩⟩

private theorem unit_aux (hL : tors L = X.M n) (h : IsPol L H) (s : Finset (n → k)) :
    ∃ c : Chart X.ι L, c.H = 2 • H ∧ ∀ x ∈ s, emb X.Φ x ∈ c.tube := by
  classical
  obtain ⟨_, ⟨⟨θ, m, rfl⟩, le⟩, u⟩ := (X.goodHyp hL).unit_two h (s.image (emb X.Φ))
    (Finset.forall_mem_image.2 fun x _ => hL.ge ⟨x, rfl⟩)
  exact ⟨⟨_, θ, h.nsmul two_ne_zero, m, le⟩, rfl, fun x hx => ⟨hL.ge ⟨x, rfl⟩, u _ (Finset.mem_image_of_mem _ hx)⟩⟩

theorem exists_max (hL : tors L = X.M n) (h : IsPol L H) (hθ : θ ∈ theta L H) :
    ∃ x, (∃ e : ℕ, 2 ^ e • x ∈ L) ∧ ∀ y ∈ X.M n, ‖X.ι (normalisedValue H θ y)‖ ≤ ‖X.ι (normalisedValue H θ x)‖ :=
  hL ▸ (X.goodHyp hL).exists_max h ⟨θ, hθ, rfl⟩

theorem exists_basis (hL : tors L = X.M n) (h : IsPol L H) :
    ∃ (r : ℕ) (x : Fin r → n × X.Φ → ℂ) (b : Fin r → (n × X.Φ → ℂ) → ℂ),
      (∀ i, (∃ e : ℕ, 2 ^ e • x i ∈ L) ∧ IsInt X.ι L H (b i)) ∧ (∀ i j, normalisedValue H (b i) (x j) = if i = j then 1 else 0) ∧
      ∀ θ ∈ theta L H, θ = ∑ i, normalisedValue H θ (x i) • b i := by
  obtain ⟨r, x, b, m, d, e⟩ := (X.goodHyp hL).exists_basis h le_rfl
  choose c hc q using fun i => (m i).2.1
  obtain rfl : (fun i => Good.nv H (c i)) = b := funext q
  refine ⟨r, x, c, fun i => ⟨(m i).1, hc i, (m i).2.2⟩, d, fun θ hθ => Good.normalisedValueMap_injective H (funext fun z => ?_)⟩
  rw [e _ ⟨θ, hθ, rfl⟩]; simp only [map_sum, map_smul, Finset.sum_apply]; rfl

theorem exists_unit (hL : tors L = X.M n) (h : IsPol L H) : ∃ m : ℕ, m ≠ 0 ∧
    ∀ s : Finset (n → k), ∃ c : Chart X.ι L, c.H = m • H ∧ ∀ x ∈ s, emb X.Φ x ∈ c.tube := ⟨2, two_ne_zero, unit_aux X hL h⟩

theorem tube_inter (hL : tors L = X.M n) (hL' : tors L' = X.M n) (c : Chart X.ι L) (c' : Chart X.ι L')
    (h : c.tube.Nonempty) (h' : c'.tube.Nonempty) : (c.tube ∩ c'.tube).Nonempty := by
  obtain ⟨x, hx⟩ := h; obtain ⟨y, hy⟩ := h'
  have e := hL'.trans hL.symm
  obtain ⟨z, hz, u, v⟩ := (X.goodHyp hL).meet c.pol e c'.pol ⟨⟨_, c.int.mem, rfl⟩, c.int.le⟩ ⟨⟨_, c'.int.mem, rfl⟩, c'.int.le⟩
    hx.1 (e.le hy.1) hx.2 hy.2 (zero_mem _)
  exact ⟨z, ⟨hz, u⟩, e.ge hz, by rwa [add_zero] at v⟩

theorem exists_unit_two (hL : tors L = X.M n) (h : IsPol L H) (s : Finset (n → k)) :
    ∃ c : Chart X.ι L, c.H = 2 • H ∧ ∀ x ∈ s, emb X.Φ x ∈ c.tube := unit_aux X hL h s

theorem exists_field (hL : tors L = X.M n) (h : IsPol L H) : ∃ s : Finset (PadicAlgCl p), ∀ e : ℕ,
    theta L (2 ^ e • H) = Submodule.span ℂ {θ | θ ∈ theta L (2 ^ e • H) ∧ ∀ x, (∃ e : ℕ, 2 ^ e • x ∈ L) →
      X.j (normalisedValue (2 ^ e • H) θ x) ∈
        IntermediateField.adjoin ℚ_[p] ((s : Set (PadicAlgCl p)) ∪ {z | ∃ m : ℕ, ¬ p ∣ m ∧ z ^ m = 1})} :=
  (Good.over_all X.j X.odd (X.goodHyp hL).cm h).exists.imp fun _ hs e =>
    le_antisymm (hs e) (Submodule.span_le.2 fun _ h => h.1)

end ArtinSoluble.Z.K.CMTypeData
