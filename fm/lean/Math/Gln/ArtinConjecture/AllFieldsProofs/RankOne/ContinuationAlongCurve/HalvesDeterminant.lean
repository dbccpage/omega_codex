import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesCramerIdentity
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.EdgeValueDeterminant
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

theorem far_det {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) (cf : IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs)
    (z : Fin (2 * hu u) → contCocycles (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt (.ofChar χ) u)).lin ∅)
    (hz : IsUnit (Matrix.of fun i k => ((fs i).map (ev pt.point γ.χ)).on (atU (ev pt.point γ.χ)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det) :
    ∃ w : Chars 𝒯.G C → C, HolOn (𝒯.hyp t C m) w ∧ w γ.χ ≠ 0 ∧
      ∀ᶠ y in 𝒯.far 𝔈 t C m, w y.2 = (Matrix.of fun l k =>
        (hsAt t (j := j) hh H es ι y.2 l).on (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det := by
  classical
  obtain ⟨x, e, he, hP, β, hβ⟩ := far_det_cramer (t := t) h hδ wt lh hh H es fs cf.cycle z
  refine ⟨L.ev ι (e * x), Torus.holOn_ev pt.point _, ?_, ?_⟩
  · have key : ∀ i k, ((fs i).map (ev pt.point γ.χ)).on (atU (ev pt.point γ.χ)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k) =
        ev pt.point γ.χ ((fs i).on (atU (RingHom.id _)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)) := fun i k =>
      form_on_map (ev pt.point γ.χ) (atU (RingHom.id _)) _ (fs i) (z k)
    have hz' : IsUnit (ev pt.point γ.χ (x * β)) := by
      rw [← hβ, RingHom.map_det]
      convert hz using 2
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      exact (key i k).symm
    rw [map_mul] at hz'
    have hx : ev pt.point γ.χ x ≠ 0 := left_ne_zero_of_mul hz'.ne_zero
    have he' : ev pt.point γ.χ e ≠ 0 := (he.map _).ne_zero
    change ev pt.point γ.χ (e * x) ≠ 0
    rw [map_mul]
    exact mul_ne_zero he' hx
  · letI : NormedAlgebra ℚ_[p] C.C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
    set P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) (Edge.𝔸 (𝕆 R) 𝒯.E) := Matrix.of fun l k => ∑ g ∈ (H.c (hsIdx t es l)).support,
          𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g)) *
            algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ())) with hPdef
    have hT : ∀ σ g, (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c σ g))).IsOver := fun σ g =>
      Edge.isOver_twist _ δ hh (Edge.isOver_map (baseCoefficientHom j) (Edge.isHom_id 𝒯.E) (H.over_c σ g))
    have hover : ∀ l k, (P l k).IsOver := fun l k =>
      isOver_sum' _ fun g _ => (hT _ g).mul (Bdry.isOver_algebraMap _)
    have hent : ∀ᶠ χ' in Edge.near C.C 𝒯.E, ∀ l k, 𝒯.E.val ι (P l k) χ' = ∑ g ∈ (H.c (hsIdx t es l)).support,
        𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g))) χ' *
          L.ev ι (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ())) χ' := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      have s1 := 𝒯.E.val_sum (C := C.C) pt.point (H.c (hsIdx t es l)).support
        (x := fun g => 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g)) *
            algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ())))
        (fun g _ => (hT _ g).mul (Bdry.isOver_algebraMap _))
      have s2 : ∀ᶠ χ' in Edge.near C.C 𝒯.E, ∀ g ∈ (H.c (hsIdx t es l)).support,
          𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g)) *
            algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ()))) χ' =
          𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g))) χ' *
            𝒯.E.val ι (algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ()))) χ' :=
        (eventually_all_finset _).2 fun g _ => 𝒯.E.val_mul pt.point (hT _ g) (Bdry.isOver_algebraMap _)
      filter_upwards [s1, s2, 𝒯.E.val_algebraMap (C := C.C) pt.point] with χ' a1 a2 a3
      simp only [P, Matrix.of_apply]
      rw [a1]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [a2 g hg, a3]
    have hfin : ∀ᶠ χ' in Edge.near C.C 𝒯.E, L.ev ι (e * x) χ' = (Matrix.of fun l k =>
        (hsAt t (j := j) hh H es ι χ' l).on (atU (ev pt.point χ')) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det := by
     filter_upwards [edge_val_det (Cc := C.C) pt.point P hover, 𝒯.E.val_algebraMap (C := C.C) pt.point, hent] with χ' h1 h2 h3
     rw [← h2, ← hP, h1]
     congr 1
     ext l k
     simp only [Matrix.of_apply]
     rw [h3 l k]
     simp only [hsAt, Form.on, Form.val]
     rw [← Finsupp.sum_finsetSum_index (by intros; simp) (by intros; ring)]
     refine Finset.sum_congr rfl fun g _ => ?_
     rw [Finsupp.sum_single_index (by simp)]
     rfl
    exact Torus.far_near.eventually hfin

end ArtinAllFieldsProofs.RankOneLaplace
