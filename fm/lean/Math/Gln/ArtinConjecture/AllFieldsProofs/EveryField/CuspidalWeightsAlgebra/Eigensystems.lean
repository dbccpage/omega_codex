import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.LevelGroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightsCommutativeAlgebra
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem delta_form {n : ℕ} {A Λ : Type} [CommRing A] [CommRing Λ] [Algebra ℤ_[p] Λ] {P : GPt F n Λ} {e : Eig (n + 1) S Λ}
    (of : e.BelongsTo₂ P) (φ : A →+* Λ) {𝔷 : Ideal A} {k : F.Prime → Fin (n + 1) → ℤ}
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    {w : ArtinSoluble.Place p} (hw : w ∈ ArtinSoluble.pPlaces p) {g : ArtinSoluble.𝔾 p} (hg : g ∈ w.I) (hG : g ∈ F.G) (i : Fin (n + 1)) :
    ∃ a ∈ 𝔷, ∃ x : ℤ_[p], ((e.δ i (S.loc w g) : Λˣ) : Λ) = φ a + algebraMap ℤ_[p] Λ x := by
  obtain ⟨hv, g', hg', hl⟩ := loc_wild S hw hg hG
  have hD : g' ∈ Dec (F.prime w) := Subgroup.mem_subgroupOf.mpr (ArtinSoluble.Place.I_le_D _ hg')
  obtain ⟨a, ha, h⟩ := wt (F.prime w) hv g' hg' i
  refine ⟨a, ha, ↑(F.ε g' ^ k (F.prime w) i), ?_⟩
  rw [hl, of.δ _ hv g' hD i, h]
  ring

theorem weights_sub {n : ℕ} {A Λ : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
    {P : GPt F n Λ} {e : Eig (n + 1) S Λ} (of : e.BelongsTo₂ P) (φ : A →+* Λ) [IsLocalHom φ] (hp : ¬ IsUnit (p : Λ))
    {𝔷 : Ideal A} {k : F.Prime → Fin (n + 1) → ℤ} (η : ∀ v i, e.η v i ∈ φ '' 𝔷)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷) :
    e.weights ⊆ Set.range φ := by
  rintro r (⟨v, j, rfl⟩ | ⟨w, hw, g, hg, i, rfl⟩)
  · obtain ⟨a, -, h⟩ := η v j
    exact ⟨a, h⟩
  · obtain ⟨a, -, x, hx⟩ := delta_form of φ wt hw hg.1 hg.2 i
    obtain ⟨b, hb⟩ := algebraMap_padicInt_mem_range φ hp x
    refine ⟨a + b - 1, ?_⟩
    rw [hx, map_sub, map_add, hb, map_one]

theorem exists_res {N : ℕ} {R Λ : Type} [CommRing R] [CommRing Λ] (f : R →+* Λ) (inj : Function.Injective f)
    (e : Eig N S Λ) (hv : e.values ⊆ Set.range f) (hη : ∀ v i, e.η v i ∈ Set.range f) (sm : e.Small) :
    ∃ e' : Eig N S R, e.Same (e'.map f).toDatum ∧ (∀ v, v ∉ S.primes → e.hecke v = Polynomial.map f (e'.hecke v)) ∧
      e'.Small ∧ (∀ i h, f (e'.δ i h : R) = e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h)) ∧ (∀ v i, f (e'.η v i) = e.η v i) := by
  classical
  have hδ : ∀ i h, ((e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h) : Λˣ) : Λ) ∈ Set.range f := fun i h => hv (Or.inl (Or.inr ⟨i, h, rfl⟩))
  let g : Fin N → S.H → R := fun i h => (hδ i h).choose
  have hg : ∀ i h, f (g i h) = e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h) := fun i h => (hδ i h).choose_spec
  let d : Fin N → S.H →* R := fun i =>
    { toFun := g i
      map_one' := inj (by rw [hg, map_one, map_one, Units.val_one, map_one])
      map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, Units.val_mul, map_mul, hg, hg]) }
  have hs : ∀ v j, e.s v j ∈ Set.range f := fun v j => hv (Or.inl (Or.inl ⟨v, j, rfl⟩))
  have hk : ∀ v, v ∉ S.primes → e.hecke v ∈ Polynomial.lifts f := fun v hv' =>
    (Polynomial.lifts_iff_coeff_lifts _).mpr (fun j => hv (Or.inr ⟨v, hv', j, rfl⟩))
  let e' : Eig N S R :=
    { δ := fun i => (d i).toHomUnits
      η := fun v i => (hη v i).choose
      s := fun v j => (hs v j).choose
      hecke := fun v => if h : v ∉ S.primes then ((Polynomial.mem_lifts _).mp (hk v h)).choose else 0 }
  have hd : ∀ i h, f (e'.δ i h : R) = e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h) := fun i h => hg i h
  have he : ∀ v i, f (e'.η v i) = e.η v i := fun v i => (hη v i).choose_spec
  refine ⟨e', ⟨fun i a => ?_, ?_, ?_⟩, fun v hv' => ?_, ⟨fun i h hu => ?_, fun v i hu => ?_⟩, hd, he⟩
  · apply Units.ext
    show ((e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} a) : Λˣ) : Λ) = f (e'.δ i (S.part {u : S.primes | Wild (u : F.Prime)} a) : R)
    rw [hd, part_part]
  · funext v i; exact (he v i).symm
  · funext v j; exact ((hs v j).choose_spec).symm
  · show e.hecke v = Polynomial.map f (if h : v ∉ S.primes then _ else 0)
    rw [dif_pos hv']
    exact (((Polynomial.mem_lifts _).mp (hk v hv')).choose_spec).symm
  · apply sm.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h)
    have := hu.map f
    rwa [map_sub, map_one, hd] at this
  · apply sm.η v i
    have := hu.map f
    rwa [he] at this

theorem rich_iff_and_poor_iff_comap (D : Num F) {N : ℕ} {R T : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [Algebra ℤ_[p] R]
    [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [Algebra ℤ_[p] T] (dp : S.IsDeep) (hp : ¬ IsUnit (p : R))
    (f : R →+* T) [IsLocalHom f] {eR : Eig N S R} {eT : Eig N S T} (same : eT.Same (eR.map f).toDatum)
    (hk : ∀ v, v ∉ S.primes → eT.hecke v = Polynomial.map f (eR.hecke v)) (smR : eR.Small) (smT : eT.Small)
    (𝔯 : Ideal T) [𝔯.IsPrime] :
    (D.MultiplicityLowerBound eT 𝔯 ↔ D.MultiplicityLowerBound eR (𝔯.comap f)) ∧
      ∀ 𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos D.K), (𝒜 = ⊥ ∨ 𝒜 = ⊤) → (D.MultiplicitySumUpperBound 𝒜 eT 𝔯 ↔ D.MultiplicitySumUpperBound 𝒜 eR (𝔯.comap f)) := by
  have key : ∀ {𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos D.K)}, (𝒜 = ⊥ ∨ 𝒜 = ⊤) → ∀ (V : Set F.Prime) (j : ℤ),
      D.mult 𝒜 V eT 𝔯 j = D.mult 𝒜 V eR (𝔯.comap f) j :=
    fun h𝒜 V j => Num.mult_map D dp hp smR h𝒜 f same (fun v _ hv => hk v hv) 𝔯 smT
  refine ⟨⟨fun h 𝒜 h𝒜 j => ?_, fun h 𝒜 h𝒜 j => ?_⟩, fun 𝒜 h𝒜 => ⟨fun h V hV s => ?_, fun h V hV s => ?_⟩⟩
  · rw [← key h𝒜]; exact h 𝒜 h𝒜 j
  · rw [key h𝒜]; exact h 𝒜 h𝒜 j
  · simp only [← key h𝒜]; exact h V hV s
  · simp only [key h𝒜]; exact h V hV s

end ArtinAllFieldsProofs.WeightsCommutativeAlgebra
