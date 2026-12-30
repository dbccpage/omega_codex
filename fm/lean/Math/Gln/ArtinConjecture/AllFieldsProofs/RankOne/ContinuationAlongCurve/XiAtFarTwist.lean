import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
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

theorem far_xi {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → Form u.K.fixingSubgroup Unit (𝒯.E.𝔸 (𝕆 R))} {β : 𝒯.E.𝔸 (𝕆 R)} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (hc : ∀ i g, c i (g, ()) = 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (es i) g)))
    {T' : F.Lev} (dl : S.DeepLE T') (r : TameUnramifiedRetraction 𝒯 X S T') :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, r.1.xi t j (.ofChar χ) (ev pt.point y.2) (fun i => hsAt t (j := j) hh H es ι y.2 (mv i.1)) =
      𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) y.2 := by
  classical
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  have hιp : IsPoint ι := pt.point
  have oc : ∀ i a, Bdry.IsOver (c i a) := by
    rintro i ⟨g, ⟨⟩⟩
    rw [hc]
    exact 𝒯.E.isOver_twist δ hh (𝒯.E.isOver_map (h := 𝒯.E.isHom_id) (baseCoefficientHom j) (H.over_c _ g))
  let Dg := Bdry.dagger (Edge.I (𝕆 R) 𝒯.E) (Edge.T (𝕆 R) 𝒯.E)
  let c' : Half u × Unit → Form u.K.fixingSubgroup Unit Dg := fun i =>
    Finsupp.onFinset (c i).support (fun a => (⟨c i a, oc i a⟩ : Dg)) (fun a h => by
      rw [Finsupp.mem_support_iff]; intro e; exact h (Subtype.ext e))
  have h1 : r.1.xi t j (.ofChar χ) (algebraMap _ _) c = Dg.val (r.1.xi t j (.ofChar χ) (algebraMap _ Dg) c') := by
    rw [show (Dg.val : Dg → 𝒯.E.𝔸 (𝕆 R)) = Dg.val.toRingHom from rfl, Retr.map_xi]
    congr 1
    funext i; ext a; simp [Form.map, c']
  let vg := 𝒯.E.valGerm C.C hιp
  let Fp : Iwasawa (𝕆 R) 𝒯.G →+* (Chars 𝒯.G C.C → C.C) := RingHom.pi fun χ' => hιp.evHom χ'
  let dP : Half u × Unit → Form u.K.fixingSubgroup Unit (Chars 𝒯.G C.C → C.C) := fun i =>
    ∑ g ∈ (H.c (es i)).support, Finsupp.single (g, ()) (fun χ' => 𝒯.E.val ι (c i (g, ())) χ')
  have h3 : vg.comp (algebraMap _ Dg) = (Germ.coeRingHom (𝒯.E.near C.C)).comp Fp := by
    ext a
    show ((𝒯.E.val ι (algebraMap (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 (𝕆 R)) a) : Chars 𝒯.G C.C → C.C) : Germ (𝒯.E.near C.C) C.C) =
      ((fun χ' => hιp.evHom χ' a : Chars 𝒯.G C.C → C.C) : Germ (𝒯.E.near C.C) C.C)
    exact Germ.coe_eq.2 ((𝒯.E.val_algebraMap hιp).mono fun χ' h => (h a).trans (hιp.evHom_apply χ' a).symm)
  have h4 : ∀ i, (c' i).map vg = (dP i).map (Germ.coeRingHom (𝒯.E.near C.C)) := by
    rintro i
    ext ⟨g, ⟨⟩⟩
    simp only [Form.map, Finsupp.mapRange_apply, dP, c', Finsupp.onFinset_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Prod.mk.injEq, and_true]
    by_cases hg : g ∈ (H.c (es i)).support
    · rw [Finset.sum_ite_eq' _ _ _, if_pos hg]; rfl
    · rw [Finset.sum_eq_zero fun g' hg' => if_neg (by intro e; subst e; exact hg hg'), map_zero]
      have z : c i (g, ()) = 0 := by
        rw [show i = (i.1, ()) from rfl, hc, Finsupp.notMem_support_iff.1 hg, map_zero, map_zero]
      have : (⟨c i (g, ()), oc i (g, ())⟩ : Dg) = 0 := Subtype.ext z
      rw [this, map_zero]
  have h5 : (((fun χ' => 𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) χ' : Chars 𝒯.G C.C → C.C)) : Germ (𝒯.E.near C.C) C.C) =
      Germ.coeRingHom (𝒯.E.near C.C) (r.1.xi t j (.ofChar χ) Fp dP) := by
    have e1 := Retr.map_xi (t := t) (j := j) (x := .ofChar χ) r.1 (Germ.coeRingHom (𝒯.E.near C.C)) (f := Fp) (c := dP)
    have e2 := Retr.map_xi (t := t) (j := j) (x := .ofChar χ) r.1 vg (f := algebraMap _ Dg) (c := c')
    rw [e1, ← h3, show (fun i => (dP i).map (Germ.coeRingHom (𝒯.E.near C.C))) = fun i => (c' i).map vg from
      funext fun i => (h4 i).symm, ← e2, h1]
    rfl
  have h6 := Germ.coe_eq.1 h5
  refine (Torus.far_near.eventually h6).mono fun y hy => ?_
  beta_reduce at hy
  rw [hy]
  have e3 := Retr.map_xi (t := t) (j := j) (x := .ofChar χ) r.1 (Pi.evalRingHom (fun _ : Chars 𝒯.G C.C => C.C) y.2) (f := Fp) (c := dP)
  rw [show r.1.xi t j (.ofChar χ) Fp dP y.2 = Pi.evalRingHom (fun _ : Chars 𝒯.G C.C => C.C) y.2 (r.1.xi t j (.ofChar χ) Fp dP) from rfl, e3]
  symm
  congr 1
  funext i
  obtain ⟨i, ⟨⟩⟩ := i
  have hm : hsIdx t es (mv i) = (es (i, ()) : Emb p u.K) := by
    unfold hsIdx mv
    rw [dif_neg (by simp)]
    congr 3
    ext; simp
  simp only [hsAt, hm, dP]
  ext ⟨g, ⟨⟩⟩
  simp only [Form.map, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, map_sum, Finsupp.single_apply, apply_ite,
    map_zero, Pi.evalRingHom_apply, hc]

end ArtinAllFieldsProofs.RankOneLaplace
