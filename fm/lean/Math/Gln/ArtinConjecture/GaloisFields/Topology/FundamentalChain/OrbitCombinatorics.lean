import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4comb
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem tr_one {d : ℕ} (σ : Fin d → X.Z) : tr X 1 σ = σ := funext fun i => RelativeCycle.vertexAction_one X (σ i)

theorem tr_mul {d : ℕ} (g h : GL (Fin N) K) (σ : Fin d → X.Z) : tr X (g * h) σ = tr X g (tr X h σ) :=
  funext fun i => RelativeCycle.vertexAction_mul₂ X g h (σ i)

theorem tr_inv_tr {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) : tr X g⁻¹ (tr X g σ) = σ := by
  rw [← tr_mul, inv_mul_cancel, tr_one]

theorem tr_tr_inv {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) : tr X g (tr X g⁻¹ σ) = σ := by
  rw [← tr_mul, mul_inv_cancel, tr_one]

theorem mem_openSimplexCone_tr {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} {y : X.H} (h : y ∈ X.openSimplexCone σ) :
    X.act g y ∈ X.openSimplexCone (tr X g σ) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [← CapProductCycle.hermitianActionLinear_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (CapProductCycle.hermitianActionLinear X g) _ _

theorem tag_tr {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z}
    (hfree : tr X g σ = σ → g = 1) : X.tag (tr X g σ) = iK K N g • X.tag σ := by
  by_cases hd : 0 < d
  · simp [Setup.tag, hd, tr, Setup.vertexAction₂]
  · have hg : g = 1 := hfree (funext fun i => absurd i.pos hd)
    subst hg
    rw [tr_one, map_one, one_smul]

theorem covers_tr {T : Set (Fin (Fintype.card X.ι) → X.Z)} (hinv : ∀ g, ∀ σ ∈ T, tr X g σ ∈ T)
    (hfree : ∀ σ ∈ T, ∀ g, tr X g σ = σ → g = 1) (g : GL (Fin N) K) {z : X.Z}
    {σ : Fin (Fintype.card X.ι) → X.Z} (h : σ ∈ covers X T z) : tr X g σ ∈ covers X T (X.vertexAction₂ g z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hinv g σ h1, mem_openSimplexCone_tr X g h2, ?_⟩
  rw [tag_tr X g (hfree σ h1 g), ← h3]
  rfl

theorem orient_sq (o : Fin (Fintype.card X.ι) ≃ X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (h : X.orient o σ ≠ 0) :
    X.orient o σ * X.orient o σ = 1 := by
  have key : ∀ s : SignType, (s.cast : ℤ) ≠ 0 → (s.cast : ℤ) * s.cast = 1 := by
    intro s hs
    cases s <;> simp_all
  exact key _ h

section data
variable {X} {T : Set (Fin (Fintype.card X.ι) → X.Z)} {R : Finset (Fin (Fintype.card X.ι) → X.Z)}
  (hinv : ∀ g, ∀ σ ∈ T, tr X g σ ∈ T)
  (hRT : (R : Set (Fin (Fintype.card X.ι) → X.Z)) ⊆ T)
  (hrep : ∀ σ ∈ T, ∃ g, ∃ ρ ∈ R, σ = tr X g ρ)
  (huniq : ∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ')
  (hfree : ∀ σ ∈ T, ∀ g, tr X g σ = σ → g = 1)

include hinv hfree in
theorem mem_hits_iff_mem_covers {ρ : Fin (Fintype.card X.ι) → X.Z} (hρ : ρ ∈ T) (g : GL (Fin N) K) (z : X.Z) :
    g ∈ hits X ρ z ↔ tr X g⁻¹ ρ ∈ covers X T z := by
  constructor
  · rintro ⟨h1, h2⟩
    have h := covers_tr X hinv hfree g⁻¹ (z := X.vertexAction₂ g z) (σ := ρ) ⟨hρ, h1, h2⟩
    rwa [← RelativeCycle.vertexAction_mul₂, inv_mul_cancel, RelativeCycle.vertexAction_one] at h
  · intro h
    have h' := covers_tr X hinv hfree g h
    rw [tr_tr_inv] at h'
    exact h'.2

include hfree in
theorem tr_inj {ρ : Fin (Fintype.card X.ι) → X.Z} (hρ : ρ ∈ T) {g g' : GL (Fin N) K}
    (h : tr X g ρ = tr X g' ρ) : g = g' := by
  have h1 : tr X (g'⁻¹ * g) ρ = ρ := by rw [tr_mul, h, tr_inv_tr]
  exact (inv_mul_eq_one.1 (hfree ρ hρ _ h1)).symm

include huniq in
theorem rep_eq {ρ ρ' : Fin (Fintype.card X.ι) → X.Z} (hρ : ρ ∈ R) (hρ' : ρ' ∈ R) {g g' : GL (Fin N) K}
    (h : tr X g ρ = tr X g' ρ') : ρ = ρ' :=
  huniq ρ hρ ρ' hρ' (g'⁻¹ * g) (by rw [tr_mul, h, tr_inv_tr])

include hinv hRT hfree in
theorem hits_fin {ρ : Fin (Fintype.card X.ι) → X.Z} (hρ : ρ ∈ R) {z : X.Z}
    (hz : (covers X T z).Finite) : (hits X ρ z).Finite := by
  refine Set.Finite.of_finite_image (f := fun g => tr X g⁻¹ ρ) (hz.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (mem_hits_iff_mem_covers hinv hfree (hRT hρ) g z).1 hg
  · intro g _ g' _ h
    exact inv_injective (tr_inj hfree (hRT hρ) h)

include hinv hRT hrep huniq hfree in
theorem hits_count {z : X.Z} (hz : (covers X T z).Finite) :
    ∑ ρ ∈ R, (hits X ρ z).ncard = (covers X T z).ncard := by
  have e : covers X T z = ⋃ ρ ∈ (R : Set (Fin (Fintype.card X.ι) → X.Z)), (fun g => tr X g⁻¹ ρ) '' hits X ρ z := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro h
      obtain ⟨g, ρ, hρ, rfl⟩ := hrep σ h.1
      refine ⟨ρ, hρ, g⁻¹, (mem_hits_iff_mem_covers hinv hfree (hRT hρ) _ z).2 ?_, ?_⟩ <;> rw [inv_inv]
      exact h
    · rintro ⟨ρ, hρ, g, hg, rfl⟩
      exact (mem_hits_iff_mem_covers hinv hfree (hRT hρ) g z).1 hg
  rw [e, Set.Finite.ncard_biUnion R.finite_toSet]
  · rw [finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Set.ncard_image_of_injective]
    intro g g' h
    exact inv_injective (tr_inj hfree (hRT hρ) h)
  · exact fun ρ hρ => (hits_fin hinv hRT hfree hρ hz).image _
  · intro ρ hρ ρ' hρ' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨g, _, rfl⟩ ⟨g', _, h⟩
    exact hne (rep_eq huniq hρ hρ' h.symm)

include hinv hRT hrep huniq in
theorem face_sum {n : ℕ} {o : Fin (Fintype.card X.ι) ≃ X.ι}
    (hor : ∀ g σ, X.orient o (tr X g σ) = X.orient o σ)
    (f : Fin (n + 1) → Fin n → Fin (Fintype.card X.ι)) (t : Fin n → X.Z)
    (hft : ∀ σ ∈ T, ∀ k g, (fun a => σ (f k a)) = t → tr X g t = t → g = 1)
    (S : Finset (Fin (Fintype.card X.ι) → X.Z))
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ T ∧ ∃ k, (fun a => σ (f k a)) = t) :
    ∑ ρ ∈ R, X.orient o ρ * ∑ k : Fin (n + 1),
        (if ∃ g, (fun a => ρ (f k a)) = fun a => X.vertexAction₂ g (t a) then ((-1) ^ k.val : ℤ) else 0) =
      ∑ σ ∈ S, X.orient o σ * ∑ k : Fin (n + 1), (if (fun a => σ (f k a)) = t then ((-1) ^ k.val : ℤ) else 0) := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun x hx => (tr X (Finset.mem_filter.1 hx).2.choose⁻¹ x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    have hg := (Finset.mem_filter.1 hx).2.choose_spec
    have hρ := (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
    have hface : (fun a => tr X (Finset.mem_filter.1 hx).2.choose⁻¹ x.1 (f x.2 a)) = t :=
      (congrArg (tr X (Finset.mem_filter.1 hx).2.choose⁻¹) hg).trans (tr_inv_tr X _ t)
    exact Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨(hS _).2 ⟨hinv _ _ (hRT hρ), x.2, hface⟩, Finset.mem_univ _⟩, hface⟩
  · intro x hx y hy h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (rep_eq huniq (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
      (Finset.mem_product.1 (Finset.mem_filter.1 hy).1).1 h1) h2
  · rintro ⟨σ, k⟩ hx
    obtain ⟨hm, hface⟩ := Finset.mem_filter.1 hx
    have hσT : σ ∈ T := ((hS σ).1 (Finset.mem_product.1 hm).1).1
    obtain ⟨h, ρ, hρ, rfl⟩ := hrep σ hσT
    have h0 : tr X h (fun a => ρ (f k a)) = t := hface
    have hρf : (fun a => ρ (f k a)) = tr X h⁻¹ t := by rw [← h0, tr_inv_tr]
    have hmem : (ρ, k) ∈ (R ×ˢ Finset.univ).filter
        (fun x => ∃ g, (fun a => x.1 (f x.2 a)) = fun a => X.vertexAction₂ g (t a)) :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hρ, Finset.mem_univ k⟩, h⁻¹, hρf⟩
    refine ⟨(ρ, k), hmem, ?_⟩
    have hg := (Finset.mem_filter.1 hmem).2.choose_spec
    generalize (Finset.mem_filter.1 hmem).2.choose = g at hg ⊢
    have h2 : tr X (h * g) t = t := (tr_mul X h g t).trans ((congrArg (tr X h) hg).symm.trans h0)
    have h3 : h = g⁻¹ := eq_inv_of_mul_eq_one_left (hft _ hσT k _ hface h2)
    rw [h3]
  · intro x hx
    show X.orient o x.1 * _ = X.orient o (tr X _ x.1) * _
    rw [hor]

end data

theorem comb : Comb := by
  intro hOr K _ _ N X o c T R _ _ hT
  obtain ⟨hinv, hRT, hrep, huniq, hsupp, hor0, -, hfree, hfaceFree, hlf, hae, hface⟩ := hT
  let ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ :=
    Finsupp.onFinset R (fun σ => if σ ∈ R then X.orient o σ else 0) fun σ h => by
      by_contra h'
      exact h (if_neg h')
  have hch : ∀ ρ ∈ R, ch ρ = X.orient o ρ := fun ρ hρ => if_pos hρ
  have hsup : ch.support = R := by
    ext σ
    rw [Finsupp.mem_support_iff]
    refine ⟨fun h => ?_, fun h => by rw [hch σ h]; exact hor0 σ (hRT h)⟩
    by_contra h'
    exact h (if_neg h')
  refine ⟨ch, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [hsup] at hσ
    exact hsupp σ (hRT hσ)
  · intro e t ht
    rw [hsup, Finset.sum_congr rfl fun ρ hρ => by rw [hch ρ hρ]]
    obtain ⟨hfin, hsum⟩ := hface e t ht
    rw [face_sum hinv hRT hrep huniq (fun g σ => hOr K N X o g σ) (fun k a => e ▸ k.succAbove a) t
      (fun σ hσ k g hk hg => by
        subst hk
        exact hfaceFree e σ hσ k g ht hg)
      hfin.toFinset (fun σ => Set.Finite.mem_toFinset hfin)]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
    exact hsum
  · intro σ hσ z hz
    rw [hsup] at hσ
    exact hits_fin hinv hRT hfree hσ (hlf z hz)
  · filter_upwards [hae] with z hz hzc hzs
    rw [hsup, Finset.sum_congr rfl fun ρ hρ => by rw [hch ρ hρ, orient_sq X o ρ (hor0 ρ (hRT hρ)), one_mul]]
    rw [← Nat.cast_sum, hits_count hinv hRT hrep huniq hfree (hlf z hzc), hz hzc hzs, Nat.cast_one]

end ArtinGaloisProofs.z4comb

theorem ArtinGalois.SmallTriangulationOrientation.comb_holds : ArtinGalois.SmallTriangulationOrientation.Comb := ArtinGaloisProofs.z4comb.comb
