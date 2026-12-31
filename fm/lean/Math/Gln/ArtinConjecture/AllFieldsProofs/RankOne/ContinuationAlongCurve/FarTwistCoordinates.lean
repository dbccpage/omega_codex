import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.LaplaceSumCoordinateChange
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.XiAlternating
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.RigidBlock
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.XiAtFarTwist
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

theorem far_coord {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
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
      ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ δ' : u.Kˣ →ₜ* Cˣ, (∀ s, (δ' (recip s) : C) = y.2 (𝒯.π (weilToGalois s)) * V (weilToGalois s) () ()) →
        ∀ x, CharacterCase.Ratio D t δ' x →
          w y.2 * xiU t j (.ofChar χ) r.1 pt.point fs e y.2 = g y.2 * (x * 𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) y.2) := by
  obtain ⟨g, w, hg, hw, g0, w0, sm, gal, hev⟩ := far_halves (β := β) (𝔈 := 𝔈) h hδ wt pt hi np γ o hV lh hh H es hc dl r ee fs cf
  have hrig := far_rigid (β := β) (𝔈 := 𝔈) h hδ wt pt hi np γ o hV lh hh H es hc dl r ee
  have hxi := far_xi (β := β) (𝔈 := 𝔈) h hδ wt pt hi np γ o hV lh hh H es hc dl r
  refine ⟨g, w, hg, hw, g0, w0, ?_⟩
  filter_upwards [hev, hrig, hxi] with y ⟨reg, P, hdet, hon, hval⟩ hr hx δ' hδ' x hR
  obtain ⟨hmv, hdx⟩ := hr δ' hδ' x hR
  obtain ⟨L, hL⟩ := xi_alt (t := t) (j := j) (.ofChar χ) r.1 (ev pt.point y.2) gal
  set hs := hsAt t (j := j) hh H es ι y.2 with hs_def
  set φ := ev pt.point y.2 with hφ
  set Bm : Matrix (Fin (2 * hu u)) (Half u) C := Matrix.of fun l a => (hs l).val (e y.2 (rig u t a, ())) with hBm
  have e1 : xiU t j (.ofChar χ) r.1 pt.point fs e y.2 = laplaceSumAlternating L (fun i => (fs i).map φ) (P * Bm) := by
    unfold xiU lap laplaceSumAlternating
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 2
    · congr 1; ext i a; simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Matrix.mul_apply, hBm]; exact hval _ _
    · exact hL _
  have e2 : laplaceSumAlternating L (fun i => (fs i).map φ) (P * Bm) = laplaceSumAlternating L (fun i => ∑ l, P i l • hs l) (P * Bm) := by
    unfold laplaceSumAlternating
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    rw [← hL, ← hL]
    exact xi_on (.ofChar χ) r.1 sm reg fun i => hon _
  set R : {I : Finset (Fin (2 * hu u)) // I.card = hu u} := ⟨Finset.univ.filter fun i => (i : ℕ) < hu u, by
    rw [Finset.card_eq_of_equiv_fin]; exact
      { toFun := fun i => ⟨i.1, by have := (Finset.mem_filter.1 i.2).2; exact this⟩
        invFun := fun i => ⟨⟨i, by have := i.2; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun i => by ext; rfl }⟩ with hR_def
  have top_eq : ∀ i, (R.1.orderEmbOfFin R.2 i) = top i := by
    intro i
    have := Finset.orderEmbOfFin_unique R.2 (f := top) (fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [top]⟩)
      (fun a b hab => by simpa [top] using hab)
    exact (congrFun this i).symm
  have mv_eq : ∀ i, (R.1ᶜ.orderEmbOfFin (card_compl_half R) i) = mv i := by
    intro i
    have := Finset.orderEmbOfFin_unique (card_compl_half R) (f := mv)
      (fun i => by simp [R, mv, Finset.mem_filter])
      (fun a b hab => by simp only [mv, Fin.lt_def] at hab ⊢; omega)
    exact (congrFun this i).symm
  have hb : ∀ i ∉ R.1, ∀ a, Bm i a = 0 := by
    intro i hi a
    have hi' : hu u ≤ (i : ℕ) := by simpa [R] using hi
    have : i = mv ⟨i - hu u, by have := i.2; simp only [hu] at this hi' ⊢; omega⟩ := by ext; simp [mv]; omega
    rw [this]; exact hmv _ a
  have sgn : (lapSign R.1 : C) = 1 := by
    have : ∑ i ∈ R.1, (i : ℕ) = ∑ k ∈ Finset.range (hu u), k := by
      refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => by simpa [R] using hi) (fun a _ b _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.1 hk; omega⟩, by simpa [R] using hk, rfl⟩) (fun _ _ => rfl)
    simp only [lapSign, this, ← two_mul, pow_mul, neg_one_sq, one_pow, Int.cast_one]
  have e3 : laplaceSumAlternating L hs Bm = x * 𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) y.2 := by
    rw [laplaceSumAlternating_of_vanishing_rows L hs Bm R hb, sgn, one_mul, ← hx, hL]
    congr 1
    · rw [← hdx]; congr 1; ext i a; simp [Matrix.submatrix_apply, hBm, top_eq]
    · congr 1; funext i; rw [mv_eq]
  rw [e1, e2, laplaceSumAlternating_change_coordinates, e3, ← hdet]; ring

end ArtinAllFieldsProofs.RankOneLaplace
