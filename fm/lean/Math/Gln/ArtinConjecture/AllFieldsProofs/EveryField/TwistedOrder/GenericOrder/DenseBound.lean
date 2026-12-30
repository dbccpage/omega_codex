import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.NowhereVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


theorem spreadA_dense_core (anti : StrictAnti w) (pt : IsPt p ι) {b : ℤ} (low : ∀ i, 1 ≤ w i + b) (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ)
    (np : ∃ σ τ, m σ ≠ m τ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f f' : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (c' : 𝒯₂.Continues M t (b - e) (An.ref R (w · + e)) ω (tw a₂ Φ) ⟨C, ι, pt⟩ f')
    (rel : ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ')
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (h₀ : ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r₀)))
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    Dense {r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' |
      ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r) * ((γ'.χ * γ.χ⁻¹).comp (q r) * A))} := by
  classical
  have hex := spreadA_lead_exists anti pt low hb np has small loc dir eq dp P c c' rel r₀ h₀ A hA
  have hP : ∃ j, ∃ r, spreadCoeff (X := X) (S := S) γ γ' q f A j r ≠ 0 := by
    obtain ⟨j, -, hj⟩ := hex
    exact ⟨j, hj⟩
  set j := Nat.find hP with hjdef
  have hjk : j ≤ k := by
    obtain ⟨j', hj'k, hj'⟩ := hex
    exact (Nat.find_min' hP hj').trans hj'k
  have hlow : ∀ i < j, ∀ r, spreadCoeff (X := X) (S := S) γ γ' q f A i r = 0 := by
    intro i hi r
    by_contra hne
    exact Nat.find_min hP hi ⟨r, hne⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra hempty
  have hz : ∀ r ∈ U, spreadCoeff (X := X) (S := S) γ γ' q f A j r = 0 := by
    intro r hr
    by_contra hcr
    apply hempty
    refine ⟨r, hr, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [PowerSeries.X_pow_dvd_iff]
    intro hall
    exact hcr (hall j (Nat.lt_succ_of_le hjk))
  have hall := spreadA_lead_nowhere anti pt low hb np has small loc dir eq dp P c c' rel r₀ h₀ A hA j hlow U hU hne hz
  obtain ⟨r, hr⟩ := Nat.find_spec hP
  exact hr (hall r)

end ArtinAllFieldsProofs.RetractionTameTwist
