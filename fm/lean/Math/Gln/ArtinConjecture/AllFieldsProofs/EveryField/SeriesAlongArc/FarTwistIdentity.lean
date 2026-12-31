import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.OverconvergentValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}

theorem extFar (A : FiniteBanachAlgebra C) {ι₀ : 𝕆 R →+* A} (pt₀ : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι₀)
    (cs : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.E.𝔸 R)) (far : IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) cs)
    (es : Retr 𝒯 X T → (Iwasawa (𝕆 R) 𝒯.G)ˣ) {ω : 𝕆 R} {θ : Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)}
    (sel : let Ξ (r : Retr 𝒯 X T) := es r • r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R)))
      ∀ r r' : TameUnramifiedRetraction 𝒯 X S T, θ r.1 * Ξ r'.1 = θ r'.1 * Ξ r.1)
    (Fr : TameUnramifiedRetraction 𝒯 X S T → Chars 𝒯.G C → A) (ext : ∀ r : TameUnramifiedRetraction 𝒯 X S T, Ext t m M w ω (θ r.1) ι₀ 1 (Fr r)) (r r' : TameUnramifiedRetraction 𝒯 X S T) :
    let Xb (r : Retr 𝒯 X T) := r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R)))
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ev ι₀ (es r'.1).1 y.2 * Fr r y.2 * 𝒯.E.val ι₀ (Xb r'.1) y.2 = ev ι₀ (es r.1).1 y.2 * Fr r' y.2 * 𝒯.E.val ι₀ (Xb r.1) y.2 := by
  intro Xb
  have hpt : IsPoint ι₀ := pt₀.point
  obtain ⟨α, hα⟩ := ArtinAllFieldsProofs.OverconvergentValueMap.exists_isUnit_mu_referenceFunction (Λ := 𝕆 R) M t 𝒯.S w
  obtain ⟨-, -, b, l, c, hb, hs, ho, hv⟩ := ext r
  obtain ⟨-, -, b', l', c', hb', hs', ho', hv'⟩ := ext r'
  have hbb : ∀ σ ∈ cmType u.K t, max b b' ≤ m σ := fun σ h => max_le (hb σ h) (hb' σ h)
  obtain ⟨v, -, ov, rfl, hc⟩ := ((hs.mono (le_max_left b b')).iff hpt ⟨α, hα⟩).1 (hs'.mono (le_max_right b b'))
  have hfar : 𝒯.far 𝔈 t C m ≤ An.farOn C.C 𝔈 𝒯.S t (max b b') := (Torus.far_le hbb).trans inf_le_left
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have : IsUltrametricDist C.C := .of_normedAlgebra ℚ_[p]
  have hXb : ∀ r : Retr 𝒯 X T, Bdry.IsOver (Xb r) := fun r => xi_isOver r cs far.isOver
  have hE : ∀ r : Retr 𝒯 X T, Bdry.IsOver (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r : Iwasawa (𝕆 R) 𝒯.G))) :=
    fun r => ⟨0, 0, Bdry.over_algebraMap _⟩
  have key : v * (l * θ r.1) * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r'.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r'.1) =
      v * l * θ r'.1 * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r.1) := by
    have h := sel r r'
    simp only [Units.smul_def, Algebra.smul_def] at h
    calc v * (l * θ r.1) * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r'.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r'.1)
        = v * l * (θ r.1 * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r'.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r'.1)) := by ring
      _ = v * l * (θ r'.1 * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r.1)) := by rw [h]
      _ = _ := by ring
  have n1 := 𝒯.E.val_mul (C := C.C) hpt ov ho
  have n2 := 𝒯.E.val_mul (C := C.C) hpt (hE r.1) (hXb r.1)
  have n2' := 𝒯.E.val_mul (C := C.C) hpt (hE r'.1) (hXb r'.1)
  have n3 := 𝒯.E.val_algebraMap (C := C.C) hpt
  have n4 := 𝒯.E.val_mul (C := C.C) hpt (ov.mul ho) ((hE r'.1).mul (hXb r'.1))
  have n5 := 𝒯.E.val_mul (C := C.C) hpt ho' ((hE r.1).mul (hXb r.1))
  filter_upwards [hv, hv', hfar hc, Torus.far_near.eventually (n1.and (n2.and (n2'.and (n3.and (n4.and n5)))))]
    with y e e' ec ⟨m1, m2, m2', m3, m4, m5⟩
  have hL : 𝒯.E.val ι₀ (v * (l * θ r.1) * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r'.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r'.1)) y.2 =
      𝒯.E.val ι₀ (v) y.2 * 𝒯.E.val ι₀ (l * θ r.1) y.2 * (ev ι₀ (es r'.1).1 y.2 * 𝒯.E.val ι₀ (Xb r'.1) y.2) := by
    rw [m4, m1, m2', m3]
  have hR : 𝒯.E.val ι₀ (v * l * θ r'.1 * (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ((es r.1 : Iwasawa (𝕆 R) 𝒯.G)) * Xb r.1)) y.2 =
      𝒯.E.val ι₀ (v * l * θ r'.1) y.2 * (ev ι₀ (es r.1).1 y.2 * 𝒯.E.val ι₀ (Xb r.1) y.2) := by
    rw [m5, m2, m3]
  have hk : 𝒯.E.val ι₀ (v) y.2 * 𝒯.E.val ι₀ (l * θ r.1) y.2 * (ev ι₀ (es r'.1).1 y.2 * 𝒯.E.val ι₀ (Xb r'.1) y.2) =
      𝒯.E.val ι₀ (v * l * θ r'.1) y.2 * (ev ι₀ (es r.1).1 y.2 * 𝒯.E.val ι₀ (Xb r.1) y.2) := by
    rw [← hL, ← hR, key]
  rw [e, e', ec]
  simp only [Pi.one_apply, one_smul]
  have g : ∀ K : A.A, ev ι₀ (es r'.1).1 y.2 * (K * (c' y.1 * 𝒯.E.val ι₀ (v) y.2) * 𝒯.E.val ι₀ (l * θ r.1) y.2) * 𝒯.E.val ι₀ (Xb r'.1) y.2 =
      K * c' y.1 * (𝒯.E.val ι₀ (v) y.2 * 𝒯.E.val ι₀ (l * θ r.1) y.2 * (ev ι₀ (es r'.1).1 y.2 * 𝒯.E.val ι₀ (Xb r'.1) y.2)) := fun K => by ring
  have g' : ∀ K : A.A, ev ι₀ (es r.1).1 y.2 * (K * c' y.1 * 𝒯.E.val ι₀ (v * l * θ r'.1) y.2) * 𝒯.E.val ι₀ (Xb r.1) y.2 =
      K * c' y.1 * (𝒯.E.val ι₀ (v * l * θ r'.1) y.2 * (ev ι₀ (es r.1).1 y.2 * 𝒯.E.val ι₀ (Xb r.1) y.2)) := fun K => by ring
  rw [g, g', hk]


end ArtinAllFieldsProofs.PowerSeriesAlongArc
