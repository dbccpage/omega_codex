import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {X X₁ : Type} [TopologicalSpace X] [TopologicalSpace X₁] {g g₁ g₂ : ℕ}

theorem not_countable_of_mem_nhds {S : Set ℂ} {s : ℂ} (h : S ∈ 𝓝 s) : ¬ S.Countable := fun hS => by
  obtain ⟨_, h1, h2⟩ := (hS.dense_compl ℂ).inter_nhds_nonempty h
  exact h1 h2

namespace PeriodMap

def NoExtremalDisc (P : PeriodMap X g) (U : Set X) : Prop :=
  ∀ (K : Set X) (φ : ℂ → X) (T : ℂ → Pt g), IsCompact K → K ⊆ U → ContinuousOn φ (ball 0 1) →
    AnalyticOnNhd ℂ T (ball 0 1) → (∀ s ∈ ball (0 : ℂ) 1, φ s ∈ K ∧ T s ∈ P.periods (φ s)) →
    ∀ a, IsExtremal T a → a = 0

def NoWeaklySpecial (P : PeriodMap X g) (U : Set X) : Prop :=
  ∀ 𝔩 τ, Nor 𝔩 τ → (∀ᶠ σ in 𝓝[ws 𝔩 τ] τ, ∃ x ∈ U, σ ∈ orb ⊤ (P.periods x)) → md 𝔩 τ = 0

def IsArc (P : PeriodMap X g) (φ : ℂ → X) : Prop :=
  ContinuousAt φ 0 ∧ ∀ f, P.HolomorphicAt f (φ 0) → AnalyticAt ℂ (f ∘ φ) 0

structure BoundaryEquations (P : PeriodMap X g) (U : Set X) {ι : Type} (O : ι → Set X) (f : ι → X → ℂ) :
    Prop where
  finite : Finite ι
  isOpen : ∀ i, IsOpen (O i)
  holomorphicAt : ∀ i, ∀ x ∈ O i, P.HolomorphicAt (f i) x
  mem_iff : ∀ x, ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∃ i, x ∈ O i ∧ f i y ≠ 0

theorem countable_periods (P : PeriodMap X g) (x : X) : (P.periods x).Countable := by
  obtain ⟨τ, -, e⟩ := P.orbit x
  refine (Set.countable_range fun γ : SymplecticIndex g → SymplecticIndex g → ℤ => act (of γ) τ).mono ?_
  rw [e]
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ.1, rfl⟩

theorem eventually_eq_of_mem_periods {P : PeriodMap X g} {x : X} {σ : Pt g} (h : σ ∈ P.periods x) :
    ∀ᶠ y in 𝓝 x, σ ∈ P.periods y → y = x := by
  obtain ⟨τ, hτ, rfl⟩ := exists_branch h
  obtain ⟨r, hr⟩ := hτ.2
  filter_upwards [hr, ((Continuous.prodMk_left (τ x)).tendsto x).eventually hτ.eventually_eq] with y h1 h2 h3
  exact h1.2.1.symm.trans ((congrArg r (h2 h3).symm).trans hr.self_of_nhds.2.1)

variable {P₁ : PeriodMap X₁ g₁} {U : Set X₁} {ι : Type} {O : ι → Set X₁} {f : ι → X₁ → ℂ}

theorem BoundaryEquations.exists_order [CompactSpace X₁] (contact : BoundedContact)
    (h : P₁.BoundaryEquations U O f) : ∃ N : ℕ, ∀ φ, P₁.IsLine φ →
      (∀ i, φ 0 ∈ O i → (f i ∘ φ) =O[𝓝 0] fun s : ℂ => s ^ N) → ∀ᶠ s in 𝓝 0, φ s ∉ U := by
  have := h.finite
  suffices ∀ᶠ N : ℕ in atTop, ∀ y ∈ Set.univ, ∀ φ, P₁.IsLine φ → φ 0 = y →
      (∀ i, y ∈ O i → (f i ∘ φ) =O[𝓝 0] fun s : ℂ => s ^ N) → ∀ᶠ s in 𝓝 0, φ s ∉ U from
    this.exists.imp fun N hN φ hφ => hN _ trivial φ hφ rfl
  refine isCompact_univ.induction_on (p := fun S => ∀ᶠ N : ℕ in atTop, ∀ y ∈ S, ∀ φ, P₁.IsLine φ → φ 0 = y →
      (∀ i, y ∈ O i → (f i ∘ φ) =O[𝓝 0] fun s : ℂ => s ^ N) → ∀ᶠ s in 𝓝 0, φ s ∉ U)
    (.of_forall fun _ _ h => h.elim) (fun _ _ hs h => h.mono fun _ h y hy => h y (hs hy))
    (fun _ _ h h' => (h.and h').mono fun _ h y hy => hy.elim (h.1 y) (h.2 y)) fun x _ => ?_
  choose N hN using fun i : {i // x ∈ O i} => contact X₁ g₁ P₁ (f i) x (h.holomorphicAt i x i.2)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((h.mem_iff x).eventually_nhds.and
    (eventually_all.2 fun i => (hN i).and ((h.isOpen i).eventually_mem i.2))), ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_gt_atTop (N i)] with M hM
  rintro _ ⟨h1, h2⟩ φ hφ rfl hO
  filter_upwards [hφ.1.eventually h1, eventually_all.2 fun i => (h2 i).1 φ hφ rfl
    ((hO i (h2 i).2).trans (Asymptotics.isLittleO_pow_pow (hM i)).isBigO)] with s hs hz hU
  obtain ⟨i, hi, hne⟩ := hs.1 hU
  exact hne (hz ⟨i, hi⟩)

theorem BoundaryEquations.noWeaklySpecial [CompactSpace X₁] (contact : BoundedContact) (lift : CompactLift)
    (h : P₁.BoundaryEquations U O f) (hU : P₁.NoExtremalDisc U) :
    ∃ N : ℕ, ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (g₂ : ℕ) (P₂ : PeriodMap X g₂)
      (π : X → X₁) (hπ : IsHolomorphic P₁ P₂ π), (∀ x, (π ⁻¹' {x}).Countable) →
      (∀ φ i, P₂.IsArc φ → π (φ 0) ∉ U → π (φ 0) ∈ O i → (f i ∘ π ∘ φ) =O[𝓝 0] fun s : ℂ => s ^ N) →
      hπ.prod.NoWeaklySpecial (π ⁻¹' U) := by
  have := h.finite
  obtain ⟨N, hN⟩ := h.exists_order contact
  refine ⟨N, fun X _ _ _ g₂ P₂ π hπ exists_place_above₆ hram 𝔩₀ τ₀ h₀ hopen => ?_⟩
  obtain ⟨𝔩, τ, K, φ, hn, hd, hK, hKU, hφ, hper⟩ := lift X _ hπ.prod (π ⁻¹' U)
    (fun x => ⟨(f · ∘ π) '' {i | π x ∈ O i}, Set.toFinite _,
      Set.forall_mem_image.2 fun i hi => hπ.holomorphicAt_prod (hπ.comp x _ (h.holomorphicAt i _ hi)),
      by simpa using (hπ.continuous.tendsto x).eventually (h.mem_iff (π x))⟩)
    (fun φ hφ h0 => hN _ (hπ.isLine_comp hφ) fun i =>
      hram φ i ⟨hφ.1, fun _ hf => hφ.analyticAt_comp (hπ.holomorphicAt_prod hf)⟩ h0) 𝔩₀ τ₀ h₀ hopen
  by_contra hne
  have hb : ∀ σ ∈ ws 𝔩 τ, HasBlock (Fin.castAddEmb g₂) σ ∧
      σ.submatrix (Fin.castAddEmb g₂) (Fin.castAddEmb g₂) ∈ P₁.periods (π (φ σ)) := fun σ hσ => by
    obtain ⟨a, ha, b, -, rfl⟩ := (hper σ hσ).2
    exact ⟨hasBlock_directSum a b, by simpa using ha⟩
  obtain ⟨T, hT, hm, hi, hT₁⟩ := geodesicDisc _ _ _ 𝔩 τ hn (by omega) fun σ hσ => (hb σ hσ).1
  have hc := hπ.continuous.comp_continuousOn (hφ.comp hT.continuousOn hm)
  have hball := ball_mem_nhds (0 : ℂ) one_pos
  rcases hT₁ with hconst | ⟨a, h0, ha⟩
  · have h1 := fun s hs => hconst s hs ▸ (hb _ (hm hs)).2
    refine not_countable_of_mem_nhds (inter_mem hball ((hc.continuousAt hball).eventually
      (eventually_eq_of_mem_periods (h1 0 (mem_of_mem_nhds hball))))) ?_
    exact Set.MapsTo.countable_of_injOn (f := T)
      (fun s hs => Set.mem_biUnion (hs.2 (h1 s hs.1)) (hper _ (hm hs.1)).2) (hi.mono Set.inter_subset_left)
      ((exists_place_above₆ (π (φ (T 0)))).biUnion fun x _ => hπ.prod.countable_periods x)
  · exact h0 (hU _ _ _ (hK.image hπ.continuous) (Set.image_subset_iff.2 hKU) hc
      (fun s hs => (analyticAt_submatrix _ _).comp (hT s hs))
      (fun s hs => ⟨⟨_, (hper _ (hm hs)).1, rfl⟩, (hb _ (hm hs)).2⟩) a ha)

end PeriodMap
end MainClauses.AnabelianReciprocity.Forms.Hecke
