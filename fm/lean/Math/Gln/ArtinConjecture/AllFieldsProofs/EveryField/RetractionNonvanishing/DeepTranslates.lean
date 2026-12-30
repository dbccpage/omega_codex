import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.Translates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.RetractionTranslatesDensity
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.MC Filter Topology IsLocalRing
open ArtinAllFieldsProofs.RetractionZeroLocus.DenseH (tame_mul tame_div tame_comp div_apply' d_eq_one tw tw_apply exists_small)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {X S T : F.Lev}

variable (𝒯 X) in
structure IsDiffD (τ : T.LevelClassGroup →ₜ* 𝒯.G) : Prop where
  here : ∀ g, τ (T.toCl (B.loc F.K u.emb g)) = 1
  away : Tame (X.set \ (B.place u.emb).prime F.G) ∅ τ
  d : ∀ c, 𝒯.d (τ c) = 1

def mulDiffD (r : CyclotomicRetraction 𝒯 X S T) (τ : T.LevelClassGroup →ₜ* 𝒯.G) (h : IsDiffD 𝒯 X τ) : CyclotomicRetraction 𝒯 X S T :=
  ⟨{ φ := r.1.φ * τ
     here := fun g => by rw [ContinuousMonoidHom.mul_apply, r.1.here g, h.here g, mul_one]
     away := by
       have := tame_mul r.1.away h.away
       simpa only [← ContinuousMonoidHom.mul_apply] using this },
   fun g => by rw [ContinuousMonoidHom.mul_apply, map_mul, r.2 g, h.d, mul_one]⟩

theorem mulDiffD_φ (r : CyclotomicRetraction 𝒯 X S T) (τ : T.LevelClassGroup →ₜ* 𝒯.G) (h : IsDiffD 𝒯 X τ) : (mulDiffD r τ h).1.φ = r.1.φ * τ := rfl

theorem isDiffD_div (r r' : CyclotomicRetraction 𝒯 X S T) : IsDiffD 𝒯 X (r'.1.φ / r.1.φ) where
  here g := by rw [div_apply', r.1.here g, r'.1.here g, div_self']
  away := by
    have := tame_div r'.1.away r.1.away
    simpa only [← div_apply'] using this
  d c := by
    obtain ⟨c, rfl⟩ : ∃ g, T.toCl g = c := Quotient.exists_rep c
    rw [div_apply', map_div, r.2 c, r'.2 c, div_self']

theorem mulDiffD_div (r r' : CyclotomicRetraction 𝒯 X S T) : mulDiffD r _ (isDiffD_div r r') = r' :=
  Subtype.ext (Retr.ext (by rw [mulDiffD_φ, mul_div_cancel]))

theorem isDiffD_tw {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G} (he : 𝒯.d (e (.ofAdd 1)) = 1) (N : ℕ) (ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p])
    {σ : T.LevelClassGroup →ₜ* 𝒯.G} (hσ : IsDiffD 𝒯 X σ) : IsDiffD 𝒯 X (tw e N ψ σ) where
  here g := by rw [tw_apply, hσ.here g, map_one, map_one, one_pow]
  away := by
    have := tame_comp hσ.away (fun y => e (ψ y) ^ (p ^ N)) (by simp)
    simpa only [← tw_apply] using this
  d c := by rw [tw_apply, map_pow, d_eq_one e he, one_pow]

theorem isInducing_dRetr_coeFun : IsInducing fun r : CyclotomicRetraction 𝒯 X S T => (⇑r.1.φ : T.LevelClassGroup → 𝒯.G) :=
  (IsInducing.induced (fun r : Retr 𝒯 X T => (⇑r.φ : T.LevelClassGroup → 𝒯.G))).comp IsInducing.subtypeVal

theorem ballD {U : Set (CyclotomicRetraction 𝒯 X S T)} (hU : IsOpen U) {r₁ : CyclotomicRetraction 𝒯 X S T} (h₁ : r₁ ∈ U) (r₀ : CyclotomicRetraction 𝒯 X S T)
    {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G} (he : 𝒯.d (e (.ofAdd 1)) = 1) :
    ∃ N : ℕ, ∀ ψ : 𝒯.G →ₜ* Multiplicative ℤ_[p], mulDiffD r₁ _ (isDiffD_tw he N ψ (isDiffD_div r₀ r₁)) ∈ U := by
  obtain ⟨W, hW, rfl⟩ := isInducing_dRetr_coeFun.isOpen_iff.1 hU
  have m : Continuous fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f := continuous_const.mul continuous_id
  have : (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W ∈ 𝓝 (1 : T.LevelClassGroup → 𝒯.G) :=
    m.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds h₁)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, hI, t, ht, sub⟩ := this
  have hV : (⋂ i ∈ I, t i) ∈ 𝓝 (1 : 𝒯.G) := (Filter.biInter_mem hI).2 fun i _ => ht i
  obtain ⟨N, hN⟩ := exists_small e hV
  refine ⟨N, fun ψ => ?_⟩
  show (⇑(mulDiffD r₁ _ _).1.φ) ∈ W
  rw [mulDiffD_φ]
  have : (⇑(tw e N ψ (r₁.1.φ / r₀.1.φ)) : T.LevelClassGroup → 𝒯.G) ∈ (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W :=
    sub fun i hi => by
      rw [tw_apply]
      exact Set.mem_iInter₂.1 (hN _) i hi
  have co : (⇑(r₁.1.φ * tw e N ψ (r₁.1.φ / r₀.1.φ)) : T.LevelClassGroup → 𝒯.G) = ⇑r₁.1.φ * ⇑(tw e N ψ (r₁.1.φ / r₀.1.φ)) :=
    funext (ContinuousMonoidHom.mul_apply _ _)
  rw [co]; exact this

end ArtinAllFieldsProofs.RetractionZeroLocus.RetractionTranslatesDensity
