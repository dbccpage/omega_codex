import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.CharacterExistence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.Twist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CharacterAtUniformizer.Main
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

theorem continues_tw {𝒯₂ : An.Torus u.K} {b : ℤ} {ω : Rˣ} {Φ : MC.𝔸 R 𝒯₂.G} (pt : IsPt p ι) (anti : StrictAnti w) (low : ∀ i, 1 ≤ w i + b)
    {f : Chars 𝒯₂.G C → C} (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f) {e : ℤ} (a₂ : 𝒯₂.G →* Rˣ) (small : ∀ g, (a₂ g).1 - 1 ∈ maximalIdeal R)
    (loc : ∀ s : Blk.weil u.K, a₂ (𝒯₂.S.π (recip s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ e)) :
    ∃ f' : Chars 𝒯₂.G C → C, 𝒯₂.Continues M t (b - e) (An.ref R (w · + e)) ω (tw a₂ Φ) ⟨C, ι, pt⟩ f' ∧
      ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ' := by
  have hk := character_eq_cycPow_on_units_of_reciprocity 𝒯₂ a₂ loc
  obtain ⟨χ₀, hχ₀⟩ := exists_chars_coe_eq_comp (G := 𝒯₂.G) (restrictToBase ι) (by
    obtain ⟨M, ρ, h0, h1, hb⟩ := pt.point
    refine ⟨M, ρ, h0, h1, fun k a ha => hb k _ ?_⟩
    have hle : (maximalIdeal R).map (algebraMap R (𝕆 R)) ≤ maximalIdeal (𝕆 R) := Ideal.map_le_iff_le_comap.2 fun y hy => by
      show _ ∈ maximalIdeal (𝕆 R)
      rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      exact fun h => hy (isUnit_of_map_unit (algebraMap R (𝕆 R)) y h)
    have hm := Ideal.mem_map_of_mem (algebraMap R (𝕆 R)) ha
    rw [Ideal.map_pow] at hm
    exact Ideal.pow_right_mono hle k hm) a₂ small
  have hp0 : ((p : ℕ) : ↥u.K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let z : (↥u.K)ˣ := Units.mk0 (p : ↥u.K) hp0
  have hz : (z : ↥u.K) = p := rfl
  have h := ArtinAllFieldsProofs.ContinuationTwist.Continues_twist (x := ⟨C, ι, pt⟩) c anti low a₂ small hk hz χ₀ (fun g => (hχ₀ g).symm)
  rw [ArtinAllFieldsProofs.TorusCharacterAtP.eta_p 𝒯₂ a₂ loc z hz, one_pow, mul_one] at h
  refine ⟨_, h, fun χ χ' hχ' => ?_⟩
  congr 1
  ext g
  simp [hχ', hχ₀]

end ArtinAllFieldsProofs.RetractionTameTwist
