import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.FarTwistRegularity
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesAtPoint
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.LocalForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem far_halves {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → Form u.K.fixingSubgroup Unit (𝒯.E.𝔸 (𝕆 R))} {β : 𝒯.E.𝔸 (𝕆 R)} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (hc : ∀ i g, c i (g, ()) = 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (es i) g)))
    {T' : F.Lev} (dl : S.DeepLE T') (r : TameUnramifiedRetraction 𝒯 X S T')
    {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C} (ee : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) (cf : IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs) :
    ∃ g w : Chars 𝒯.G C → C, HolOn (𝒯.hyp t C m) g ∧ HolOn (𝒯.hyp t C m) w ∧ g γ.χ ≠ 0 ∧ w γ.χ ≠ 0 ∧
      Small T' (.ofChar χ) ∧ (∃ Δ, MC.IsGal (B := B) (r.1.rep (.ofChar χ)) T' Δ) ∧
      ∀ᶠ y in 𝒯.far 𝔈 t C m, Regular (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (fun g => padicIntHom p _ (fixingCyclotomicCharacter g)) ∧
        ∃ P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) C, w y.2 * P.det = g y.2 ∧
          (∀ i, ((fs i).map (ev pt.point y.2)).on (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u)) =
            (∑ l, P i l • hsAt t (j := j) hh H es ι y.2 l).on (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u))) ∧
          ∀ i a, ((fs i).map (ev pt.point y.2)).val (e y.2 (rig u t a, ())) =
            ∑ l, P i l * (hsAt t (j := j) hh H es ι y.2 l).val (e y.2 (rig u t a, ())) := by
  classical
  obtain ⟨z, hz⟩ := cf.indep.indep
  have : IsCNL (MC.𝕀 R 𝒯.G) := MC.Tr.isCNL_integralIwasawaAlgebra
  obtain ⟨w, hw, w0, hwe⟩ := far_det h hδ wt pt hi np γ o hV lh hh H es fs cf z hz
  have sm : MC.Small T' (.ofChar χ) := h.toSmall.mono dl.le
  refine ⟨fun χ' => (Matrix.of fun i k => ((fs i).map (ev pt.point χ')).on (atU (ev pt.point χ'))
    (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det, w, ?_, hw, hz.ne_zero, w0, sm,
    MC.exists_isGal (Retr.isRep r.1 sm) sm.tame, ?_⟩
  · have key : ∀ χ', (Matrix.of fun i k => ((fs i).map (ev pt.point χ')).on (atU (ev pt.point χ'))
        (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det = L.ev ι (Matrix.of fun i k =>
          (fs i).val (fun g x => Iwasawa.mapCoeff 𝒯.G (algebraMap R (𝕆 R)) ((z k).1 g x))).det χ' := by
      intro χ'
      rw [show L.ev ι _ χ' = ev pt.point χ' _ from rfl, RingHom.map_det]
      congr 1; ext i k
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Form.on, Function.comp_def, atU, RingHom.comp_apply]
      exact form_val_map _ _ _
    simp_rw [key]; exact Torus.holOn_ev pt.point _
  · filter_upwards [far_regular h wt pt hi o hV, far_point hδ pt hV lh hh H es ee fs cf, hwe] with y reg pw we
    obtain ⟨P, hon, hval⟩ := pw
    refine ⟨reg, P, ?_, hon, hval⟩
    rw [we, mul_comm, ← Matrix.det_mul]
    congr 1; ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, congrFun (hon i) (z k), form_on_sum_smul]

end ArtinAllFieldsProofs.RankOneLaplace
