import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.XiFarTwists
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.FarTwistIdentity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.JetTruncation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.VariableSwap
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.TruncationSeparation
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

theorem assemble (γ : Path 𝒯 t C m) (arc : IsArc (baseCoefficientHom j) ι) (pt : IsPoint (ctr ι)) {f : Iwasawa (𝕆 R) 𝒯.G →+* PowerSeries (PowerSeries C)}
    (fq : ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (hq : IsPoint (q.toRingHom.comp ι)) (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
      (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) → Φ.comp f = γ.tay hq)
    {c' : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (PowerSeries (PowerSeries C))} (hc' : IsHalf x f c')
    (lift : ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), IsCoefficientCompatiblePoint (baseCoefficientHom j) (q.toRingHom.comp ι) → ∀ (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
        (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) →
        ∃ hh : Chars 𝒯.G C → Half u × Fin N → Form u.K.fixingSubgroup (Fin N) A,
          ∃ s : Finset (u.K.fixingSubgroup × Fin N), (∀ χ i, (hh χ i).support ⊆ s) ∧ (∀ i a, HolOn (𝒯.hyp t C m) (fun χ => hh χ i a)) ∧ (∀ i a, Φ (c' i a) = γ.jet (fun χ => hh χ i a)) ∧
          ∀ cs : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.E.𝔸 R), IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) cs →
            ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ Mx : Matrix (Half u × Fin N) (Half u × Fin N) A, ∀ i,
              ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase (q.toRingHom.comp ι)))),
                (hh y.2 i).val z = ∑ k, Mx i k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase (q.toRingHom.comp ι)) v y.2 * z a.1 a.2)
    (hT : MC.Small T x) {ω : 𝕆 R} {θ : Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)} (φ : TameUnramifiedRetraction 𝒯 X S T → ℕ → Chars 𝒯.G C → C)
    (hsel : IsSel t S j x θ) (harc : ∀ r : TameUnramifiedRetraction 𝒯 X S T, ArcExt t m M w ω (θ r.1) ι (φ r)) :
    ∃ e : TameUnramifiedRetraction 𝒯 X S T → (PowerSeries (PowerSeries C))ˣ, ∀ r r',
      (e r).1 * .mk (γ.jet <| φ r ·) * r'.1.xi t j x f c' = (e r').1 * .mk (γ.jet <| φ r' ·) * r.1.xi t j x f c' := by
  obtain ⟨cs, es, far, sel⟩ := hsel
  refine ⟨fun r => (Units.map f.toMonoidHom (es r.1))⁻¹, fun r r' => ?_⟩
  have key : f (es r'.1).1 * PowerSeries.mk (γ.jet <| φ r ·) * r'.1.xi t j x f c' =
      f (es r.1).1 * PowerSeries.mk (γ.jet <| φ r' ·) * r.1.xi t j x f c' := by
    apply sep
    intro k
    obtain ⟨A, q, hsurj, hker⟩ := exists_trunc C k
    obtain ⟨Φ, hΦ⟩ := swap q
    refine ⟨A, q, Φ, hker, hΦ, ?_⟩
    have pt₀ : IsCoefficientCompatiblePoint (baseCoefficientHom j) (q.toRingHom.comp ι) := IsArc.isCoefficientCompatiblePoint_comp arc q
    have hf := fq A q pt₀.point Φ hΦ
    obtain ⟨hh, s, sup, hhol, hjet, hkill⟩ := lift A q pt₀ Φ hΦ
    have : IsLocalRing A := trunc_local hsurj hker
    have half₀ : IsHalf x (γ.tay pt₀.point) (fun i => (c' i).map Φ) := by
      rw [← hf]
      exact isHalf_comp hc' Φ (phi_surj hsurj hΦ) (phi_local hker hΦ)
    obtain ⟨D, hX⟩ := xiFar hT γ A pt₀ hh hhol (s := s) (sup := sup) (c₀ := fun i => (c' i).map Φ)
      (fun i a => by simp only [Form.map, Finsupp.mapRange_apply]; exact hjet i a) half₀ cs far (hkill cs far)
    choose Xr hXhol hXjet hXfar using hX
    have ext : ∀ r : TameUnramifiedRetraction 𝒯 X S T, Ext t m M w ω (θ r.1) (q.toRingHom.comp ι) 1
        (fun χ => q (PowerSeries.mk fun k => φ r k χ)) := fun r => (harc r).2 A q
    have hE := extFar A pt₀ cs far es sel (fun r χ => q (PowerSeries.mk fun k => φ r k χ)) ext r r'
    dsimp only at hE
    have e1 : ∀ a, Φ (f a) = γ.jet (ev (q.toRingHom.comp ι) a) := fun a => by
      rw [← RingHom.comp_apply, hf]; rfl
    have e2 : ∀ r : TameUnramifiedRetraction 𝒯 X S T, Φ (PowerSeries.mk (γ.jet <| φ r ·)) = γ.jet (fun χ => q (PowerSeries.mk fun k => φ r k χ)) :=
      fun r => (jet_comm_truncation γ A q (φ r) (harc r).1 Φ hΦ).symm
    have e3 : ∀ r : Retr 𝒯 X T, Φ (r.xi t j x f c') = γ.jet (Xr r) := fun r => by
      rw [Retr.map_xi, hf]; exact (hXjet r).symm
    have hev : ∀ a, HolOn (𝒯.hyp t C m) (ev (q.toRingHom.comp ι) a) := Torus.holOn_ev pt₀.point
    have hF : ∀ r : TameUnramifiedRetraction 𝒯 X S T, HolOn (𝒯.hyp t C m) (fun χ => q (PowerSeries.mk fun k => φ r k χ)) :=
      fun r => (ext r).2.1
    have hmh : ∀ a b c : Chars 𝒯.G C → A, HolOn (𝒯.hyp t C m) a → HolOn (𝒯.hyp t C m) b → HolOn (𝒯.hyp t C m) c →
        HolOn (𝒯.hyp t C m) (a * b * c) := fun a b c ha hb hc => (ha.mul hb).mul hc
    have hm : ∀ a b c : Chars 𝒯.G C → A, HolOn (𝒯.hyp t C m) a → HolOn (𝒯.hyp t C m) b → HolOn (𝒯.hyp t C m) c →
        γ.jet a * γ.jet b * γ.jet c = γ.jet (a * b * c) := fun a b c ha hb hc => by
      rw [γ.jet_mul (f := a * b) (g := c) (ha.mul hb) hc, γ.jet_mul ha hb]
    rw [map_mul, map_mul, map_mul, map_mul, e1, e1, e2, e2, e3, e3,
      hm _ _ _ (hev _) (hF r) (hXhol r'.1), hm _ _ _ (hev _) (hF r') (hXhol r.1)]
    refine γ.jet_congr (Torus.eqOn_of_far (𝔈 := 𝔈) (hmh _ _ _ (hev _) (hF r) (hXhol r'.1)) (hmh _ _ _ (hev _) (hF r') (hXhol r.1)) ?_)
    filter_upwards [hE, hXfar r.1, hXfar r'.1] with y h1 h2 h3
    simp only [Pi.mul_apply]
    rw [h2, h3]
    linear_combination (D y.2) * h1
  set u := Units.map f.toMonoidHom (es r.1)
  set u' := Units.map f.toMonoidHom (es r'.1)
  have hu : (u : PowerSeries (PowerSeries C)) = f (es r.1).1 := rfl
  have hu' : (u' : PowerSeries (PowerSeries C)) = f (es r'.1).1 := rfl
  rw [← hu, ← hu'] at key
  calc (↑u⁻¹ : PowerSeries (PowerSeries C)) * PowerSeries.mk (γ.jet <| φ r ·) * r'.1.xi t j x f c'
      = ↑u⁻¹ * (↑u'⁻¹ * (↑u' * PowerSeries.mk (γ.jet <| φ r ·) * r'.1.xi t j x f c')) := by
        rw [mul_assoc (↑u' : PowerSeries (PowerSeries C)), Units.inv_mul_cancel_left, mul_assoc]
    _ = ↑u⁻¹ * (↑u'⁻¹ * (↑u * PowerSeries.mk (γ.jet <| φ r' ·) * r.1.xi t j x f c')) := by rw [key]
    _ = ↑u'⁻¹ * PowerSeries.mk (γ.jet <| φ r' ·) * r.1.xi t j x f c' := by
        rw [mul_left_comm, mul_assoc (↑u : PowerSeries (PowerSeries C)), Units.inv_mul_cancel_left, mul_assoc]

end ArtinAllFieldsProofs.PowerSeriesAlongArc
