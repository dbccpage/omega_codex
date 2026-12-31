import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.ScalarsOfSum
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.OrderOfProductLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] {m : Emb p K → ℤ} {M : Loc.Model 𝔈 K}

theorem orderLE_append_mul {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero (N₁ + N₂)] [Algebra (ArtinAllFields.EF.Op.Witt p) Λ] [ArtinAllFields.EF.Op.Agree p Λ]
    {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
    {w₁ : Fin N₁ → ℤ} {w₂ : Fin N₂ → ℤ} {ω₁ ω₂ : Λ} {θ₁ θ₂ : 𝒯.E.𝔸 Λ} {ι : Λ →+* C} {γ : Path 𝒯 t C m} {k₁ k₂ : ℕ}
    (pt : IsPt p ι) (hW : ∀ y : ArtinAllFields.EF.Op.Witt p, ι (algebraMap _ Λ y) = algebraMap ℂ_[p] C (y : ℂ_[p]))
    (anti : StrictAnti (Fin.append w₁ w₂)) (hi : High t m (Fin.append w₁ w₂))
    (h₁ : HasOrderLEAlong M w₁ ω₁ θ₁ ι γ k₁) (h₂ : HasOrderLEAlong M w₂ ω₂ θ₂ ι γ k₂) :
    HasOrderLEAlong M (Fin.append w₁ w₂) (ω₁ * ω₂) (An.kap M t Λ 𝒯.S w₁ w₂ * θ₁ * θ₂) ι γ (k₁ + k₂) := by
  obtain ⟨g₁, f₁, ⟨hg₁, hf₁, b₁, l₁, c₁, hb₁, sc₁, ov₁, v₁⟩, ne₁, k₁'⟩ := h₁
  obtain ⟨g₂, f₂, ⟨hg₂, hf₂, b₂, l₂, c₂, hb₂, sc₂, ov₂, v₂⟩, ne₂, k₂'⟩ := h₂
  obtain ⟨b, le₁, le₂, hw, hb⟩ := exists_bound (w := w₂) hb₁ hb₂ fun σ s i => by
    simpa only [Fin.append_right] using hi σ s (Fin.natAdd N₁ i)
  have sc := (sc₁.mono le₁).mul Q root hW (sc₂.mono le₂) pt anti hw
  have e : l₁ * l₂ * Ring.inverse (An.kap M t Λ 𝒯.S w₁ w₂) * (An.kap M t Λ 𝒯.S w₁ w₂ * θ₁ * θ₂) = l₁ * θ₁ * (l₂ * θ₂) := by
    linear_combination (l₁ * l₂ * θ₁ * θ₂) * Ring.inverse_mul_cancel _ (An.isUnit_kap (F := M) (s := t) (Λ := Λ) (S := 𝒯.S) (w := w₁) (w' := w₂) Q root)
  refine ⟨g₁ * g₂, f₁ * f₂, ⟨hg₁.mul hg₂, hf₁.mul hf₂, b, _, _, hb, sc, ?_, ?_⟩, mul_ne_zero ne₁ ne₂, ?_⟩
  · rw [e]; exact ov₁.mul ov₂
  · let : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
    have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
    filter_upwards [v₁, v₂, (𝒯.S.of_near (𝒯.E.val_mul pt.point ov₁ ov₂)).filter_mono (inf_le_left.trans inf_le_left)] with y a₁ a₂ a
    simp only [Pi.mul_apply, a₁, a₂, e, a, map_mul, smul_eq_mul, pow_add, mul_pow]
    ring
  · rw [γ.jet_mul hf₁ hf₂]
    exact not_X_pow_dvd_mul k₁' k₂'

end ArtinAllFieldsProofs.MildCentre
