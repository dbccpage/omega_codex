import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.Diagonal
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.InfiniteOrderLine
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.IntegralPoints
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

theorem lead_extend (anti : StrictAnti w) (pt : IsPt p ι) {b : ℤ} (low : ∀ i, 1 ≤ w i + b) (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ)
    (np : ∃ σ τ, m σ ≠ m τ) {ω : Rˣ} {k : ℕ} {a : F.G →* Rˣ} {e : ℤ}
    {γ' : Path 𝒯 t C (m · - e)}
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g))
    (hz : ∀ r, PowerSeries.X ^ (k + 1) ∣ γ'.jet fun χ => f (χ.comp (q r) * A))
    (W : Chars 𝒯₂.G C) (hW : ∀ g, (∀ r, q r g = q r₀ g) → W g = 1) :
    PowerSeries.X ^ (k + 1) ∣ γ'.jet fun χ => f (χ.comp (q r₀) * A * W) := by
  obtain ⟨s, Λ, hΛ, hfac, hmove⟩ := lead_coords (C := C) P r₀
  obtain ⟨η, hη, hinf⟩ := lead_inf np γ'
  refine PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_
  show twistedJetCoeff γ' q f r₀ A i W = 0
  clear anti low
  have key : ∀ n, n ≤ k → ∀ W : Chars 𝒯₂.G C, (∀ g, (∀ r, q r g = q r₀ g) → W g = 1) → twistedJetCoeff γ' q f r₀ A n W = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn W hW
      obtain ⟨V, rfl⟩ := hfac W hW
      letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
      refine lead_box (p := p) (h := fun V => twistedJetCoeff γ' q f r₀ A n (V.comp Λ)) (fun ρ hρ => lead_coeff_approx pt hb P c r₀ A hA Λ hΛ n hρ)
        (γ'.χ.comp η) (fun j hj => hinf j hj) (fun cc V hV => ?_) V
      obtain ⟨r, hr⟩ := hmove η hη cc
      refine lead_diag pt hb P c r₀ r A hA (hz r) hn (fun j hj => ih j hj (le_of_lt (lt_of_lt_of_le hj hn))) _ fun g => ?_
      rw [hr g, mul_div_cancel_left]
      exact congrArg Units.val (hV (Λ g))
  exact key i (Nat.lt_succ_iff.1 hi) W hW

end ArtinAllFieldsProofs.RetractionTameTwist
