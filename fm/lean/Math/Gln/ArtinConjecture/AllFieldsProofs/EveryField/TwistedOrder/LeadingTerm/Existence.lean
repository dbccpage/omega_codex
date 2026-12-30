import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.TwistExtension
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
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

theorem lead_fixed {a : F.G →* Rˣ} (has : S.Has a) {e : ℤ} {γ : Path 𝒯 t C m}
    {γ' : Path 𝒯 t C (m · - e)} (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (triv : ∀ g, (∀ r, q r g = 1) → a₂ g = 1)
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g))
    (g : 𝒯₂.G) (hg : ∀ r, q r g = q r₀ g) :
    ((γ'.χ * γ.χ⁻¹).comp (q r₀) * A) g = 1 := by
  obtain ⟨z, hzz⟩ := 𝒯.onto (q r₀ g)
  set g₀ := π₂ (T'.toCl (B.loc F.K u.emb z)) with hg₀
  have h1 : ∀ r, q r g₀ = 𝒯.π z := fun r => by
    have h := DFunLike.congr_fun (P.fac r) (T'.toCl (B.loc F.K u.emb z))
    rw [hg₀]
    exact h.trans (r.1.here z)
  have h2 : a₂ (g / g₀) = 1 := triv _ fun r => by rw [map_div, h1, hg, ← hzz, div_self']
  rw [map_div, div_eq_one] at h2
  have h3 : a₂ g₀ = a (B.loc F.K u.emb z) := by
    rw [hg₀, ← P.desc, T'.desc_toCl (has.mono (le_sup_right.trans dp.le))]
  have h4 : (A g : C) = restrictToBase ι (a (B.loc F.K u.emb z)) := by rw [hA, h2, h3]
  have hi : γ.χ⁻¹ (𝒯.π z) = (γ.χ (𝒯.π z))⁻¹ := rfl
  apply Units.ext
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul, Units.val_one, h4, ← hzz]
  rw [hi]
  have h5 := eq z
  have h6 := Units.mul_inv (γ.χ (𝒯.π z))
  linear_combination ((↑((γ.χ (𝒯.π z))⁻¹) : C.C)) * h5 + h6

theorem lead_exists_of_triv (anti : StrictAnti w) (pt : IsPt p ι) {b : ℤ} (low : ∀ i, 1 ≤ w i + b) (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ)
    (np : ∃ σ τ, m σ ≠ m τ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {a : F.G →* Rˣ} (has : S.Has a) {e : ℤ}
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (triv : ∀ g, (∀ r, q r g = 1) → a₂ g = 1) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (h₀ : ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r₀)))
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    ∃ i ≤ k, ∃ r, PowerSeries.coeff i (γ.jet fun χ => f (χ.comp (q r) * ((γ'.χ * γ.χ⁻¹).comp (q r) * A))) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (x : C), (γ'.pt x).comp (q r) * A = (γ.pt x).comp (q r) * ((γ'.χ * γ.χ⁻¹).comp (q r) * A) := fun r x => by
    ext g
    have h1 := spreadA_pt_mul γ' γ dir x (q r g)
    have hi : γ.χ⁻¹ (q r g) = (γ.χ (q r g))⁻¹ := rfl
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul, hi]
    have hu := Units.mul_inv (γ.χ (q r g))
    linear_combination (↑(A g) * ↑((γ.χ (q r g))⁻¹) : C.C) * h1 - (↑(A g) * ↑((γ'.pt x) ((q r) g)) : C.C) * hu
  have hz : ∀ r, PowerSeries.X ^ (k + 1) ∣ γ'.jet fun χ => f (χ.comp (q r) * A) := fun r => by
    rw [spreadA_jet_congr γ' γ (fun χ => f (χ.comp (q r) * A)) (fun χ => f (χ.comp (q r) * ((γ'.χ * γ.χ⁻¹).comp (q r) * A)))
      (fun x => congrArg f (key r x))]
    exact PowerSeries.X_pow_dvd_iff.2 fun i hi => hcon i (Nat.lt_succ_iff.1 hi) r
  set ψ : Chars 𝒯₂.G C := (γ'.χ * γ.χ⁻¹).comp (q r₀) * A with hψ
  have h := lead_extend anti pt low hb np dp P c r₀ A hA hz ψ⁻¹ fun g hg => by
    show (ψ g)⁻¹ = 1
    rw [hψ, lead_fixed has eq dp P triv r₀ A hA g hg, inv_one]
  apply h₀
  rw [spreadA_jet_congr γ γ' (fun χ => f (χ.comp (q r₀))) (fun χ => f (χ.comp (q r₀) * A * ψ⁻¹)) fun x => ?_]
  · exact h
  · show f ((γ.pt x).comp (q r₀)) = f ((γ'.pt x).comp (q r₀) * A * ψ⁻¹)
    rw [key r₀ x, ← hψ, mul_inv_cancel_right]

end ArtinAllFieldsProofs.RetractionTameTwist
