import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.FarTwistRegularity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.XiCocycles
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

theorem xiFar (hT : MC.Small T x) (γ : Path 𝒯 t C m) (A : FiniteBanachAlgebra C) [IsLocalRing A] {ι₀ : 𝕆 R →+* A} (pt₀ : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι₀)
    (hh : Chars 𝒯.G C → Half u × Fin N → Form u.K.fixingSubgroup (Fin N) A) (hol : ∀ i a, HolOn (𝒯.hyp t C m) (fun χ => hh χ i a))
    (s : Finset (u.K.fixingSubgroup × Fin N)) (sup : ∀ χ i, (hh χ i).support ⊆ s)
    {c₀ : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (PowerSeries A)} (hc₀ : ∀ i a, c₀ i a = γ.jet (fun χ => hh χ i a))
    (half₀ : IsHalf x (γ.tay pt₀.point) c₀)
    (cs : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.E.𝔸 R)) (far : IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) cs)
    (kill : ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ Mx : Matrix (Half u × Fin N) (Half u × Fin N) A, ∀ i,
              ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase ι₀))),
                (hh y.2 i).val z = ∑ k, Mx i k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase ι₀) v y.2 * z a.1 a.2) :
    ∃ D : Chars 𝒯.G C → A, ∀ r : Retr 𝒯 X T, ∃ Xr : Chars 𝒯.G C → A, HolOn (𝒯.hyp t C m) Xr ∧
      γ.jet Xr = r.xi t j x (γ.tay pt₀.point) c₀ ∧
      ∀ᶠ y in 𝒯.far 𝔈 t C m, Xr y.2 = D y.2 * 𝒯.E.val ι₀ (r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R)))) y.2 := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have pt : IsPoint ι₀ := pt₀.point
  let Q : Chars 𝒯.G C → Matrix (Half u × Fin N) (Half u × Fin N) A → Prop := fun χ Mx => ∀ i,
    ∀ z ∈ Blk.cocycles (fun g => (χ (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase ι₀))),
      (hh χ i).val z = ∑ k, Mx i k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase ι₀) v χ * z a.1 a.2
  refine ⟨fun χ => if h : ∃ Mx, Q χ Mx then (Classical.choose h).det else 0, fun r => ?_⟩
  let fH : Iwasawa (𝕆 R) 𝒯.G →+* 𝒯.hol t C m A :=
    (RingHom.pi fun χ : Chars 𝒯.G C => pt.evHom χ).codRestrict (𝒯.hol t C m A) (Torus.holOn_ev pt)
  let cH : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.hol t C m A) := fun i =>
    Finsupp.onFinset s (fun a => ⟨fun χ => hh χ i a, hol i a⟩) (by
      intro a ha
      by_contra hs
      apply ha
      apply Subtype.ext
      funext χ
      exact Finsupp.notMem_support_iff.1 (fun h => hs (sup χ i h)))
  let evχ (χ : Chars 𝒯.G C) : 𝒯.hol t C m A →+* A :=
    (Pi.evalRingHom (fun _ : Chars 𝒯.G C => A) χ).comp (𝒯.hol t C m A).val.toRingHom
  have hX : ∀ χ, ((r.xi t j x fH cH : 𝒯.hol t C m A) : Chars 𝒯.G C → A) χ = r.xi t j x (pt.evHom χ) (hh χ) := by
    intro χ
    have e := Retr.map_xi (t := t) (j := j) (x := x) r (evχ χ) (f := fH) (c := cH)
    refine e.trans ?_
    congr 1
    funext i
    ext a
    rfl
  refine ⟨fun χ => ((r.xi t j x fH cH : 𝒯.hol t C m A) : Chars 𝒯.G C → A) χ, (r.xi t j x fH cH).2, ?_, ?_⟩
  ·
    have e := Retr.map_xi (t := t) (j := j) (x := x) r (γ.jetHom A).toRingHom (f := fH) (c := cH)
    refine e.trans ?_
    congr 1
    funext i
    exact Finsupp.ext fun a => (hc₀ i a).symm
  ·
    have ov : ∀ i a, ((cs i) a).IsOver := far.isOver
    have ov' : ∀ i a, (𝒯.E.spec (algebraMap R (𝕆 R)) ((cs i) a)).IsOver := by
      intro i a
      obtain ⟨c, m', h⟩ := ov i a
      obtain ⟨n, hn⟩ := Edge.over_map (E := 𝒯.E) (E' := 𝒯.E) (algebraMap R (𝕆 R)) 𝒯.E.isHom_id
      exact ⟨_, _, hn c m' _ h⟩
    let Dg := Bdry.dagger (Edge.I (𝕆 R) 𝒯.E) (Edge.T (𝕆 R) 𝒯.E)
    let fD : Iwasawa (𝕆 R) 𝒯.G →+* Dg :=
      (algebraMap (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 (𝕆 R))).codRestrict Dg fun a => Bdry.isOver_algebraMap a
    let csD : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) Dg := fun i =>
      Finsupp.onFinset (cs i).support (fun a => ⟨𝒯.E.spec (algebraMap R (𝕆 R)) ((cs i) a), ov' i a⟩) (by
        intro a ha
        by_contra hs
        apply ha
        apply Subtype.ext
        simp [Finsupp.notMem_support_iff.1 hs])
    let cF : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (Chars 𝒯.G C → A) := fun i =>
      Finsupp.onFinset (cs i).support (fun a => if a ∈ (cs i).support then fun χ => 𝒯.E.val (restrictToBase ι₀) ((cs i) a) χ else 0) (by
        intro a ha
        by_contra hs
        exact ha (if_neg hs))
    let fF : Iwasawa (𝕆 R) 𝒯.G →+* (Chars 𝒯.G C → A) := RingHom.pi fun χ => pt.evHom χ
    let G := Filter.Germ.coeRingHom (R := A) (𝒯.E.near C)
    let vg := 𝒯.E.valGerm C pt
    have hb : r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) (fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R)))) =
        ((r.xi t j x fD csD : Dg) : 𝒯.E.𝔸 (𝕆 R)) := by
      have e := Retr.map_xi (t := t) (j := j) (x := x) r Dg.val.toRingHom (f := fD) (c := csD)
      refine (e.trans ?_).symm
      congr 1
      funext i
      refine Finsupp.ext fun a => ?_
      show ((csD i a : Dg) : 𝒯.E.𝔸 (𝕆 R)) = 𝒯.E.spec (algebraMap R (𝕆 R)) ((cs i) a)
      rfl
    have h1 : vg.comp fD = G.comp fF := RingHom.ext fun a =>
      Filter.Germ.coe_eq.2 ((𝒯.E.val_algebraMap pt).mono fun χ h => h a)
    have h2 : ∀ i, (csD i).map vg = (cF i).map G := fun i => by
      refine Finsupp.ext fun a => ?_
      show vg (csD i a) = G (cF i a)
      by_cases ha : a ∈ (cs i).support
      · show vg ⟨_, _⟩ = G (if a ∈ (cs i).support then _ else 0)
        rw [if_pos ha]
        exact Filter.Germ.coe_eq.2 (Edge.val_spec (E := 𝒯.E) pt (algebraMap R (𝕆 R)) (ov i a))
      · have z : csD i a = 0 := Subtype.ext (by simp [csD, Finsupp.notMem_support_iff.1 ha])
        have z' : cF i a = 0 := by
          show (if a ∈ (cs i).support then _ else 0) = 0
          rw [if_neg ha]
        rw [z, z', map_zero, map_zero]
    have h3 : (fun χ => (r.xi t j x fF cF) χ) =ᶠ[𝒯.E.near C]
        fun χ => 𝒯.E.val ι₀ (r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) (fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R))))) χ := by
      rw [hb]
      refine Filter.Germ.coe_eq.1 ?_
      have e1 := Retr.map_xi (t := t) (j := j) (x := x) r G (f := fF) (c := cF)
      have e2 := Retr.map_xi (t := t) (j := j) (x := x) r vg (f := fD) (c := csD)
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [h1]
      congr 1
      funext i
      exact (h2 i).symm
    have hev : ∀ χ, (r.xi t j x fF cF) χ = r.xi t j x (pt.evHom χ) fun k => (cF k).map (Pi.evalRingHom (fun _ : Chars 𝒯.G C => A) χ) :=
      fun χ => Retr.map_xi (t := t) (j := j) (x := x) r (Pi.evalRingHom (fun _ : Chars 𝒯.G C => A) χ) (f := fF) (c := cF)
    have hval : ∀ χ k (w : u.K.fixingSubgroup → Fin N → A),
        ((cF k).map (Pi.evalRingHom (fun _ : Chars 𝒯.G C => A) χ)).val w = (cs k).sum fun a v => 𝒯.E.val (restrictToBase ι₀) v χ * w a.1 a.2 := by
      intro χ k w
      simp only [Form.val, Form.map, cF]
      rw [Finsupp.sum_mapRange_index (by simp), Finsupp.onFinset_sum _ (by simp)]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [ha]
    filter_upwards [kill, farReg hT A pt₀, Torus.far_near.eventually h3,
      Torus.far_near.eventually (𝒯.E.eventually_nearSet C 1)] with y hy hr hg hn
    have hy' : ∃ Mx, Q y.2 Mx := hy
    show _ = (if h : ∃ Mx, Q y.2 Mx then (Classical.choose h).det else 0) * _
    rw [dif_pos hy', hX y.2, ← hg, hev y.2]
    refine Retr.xi_change (t := t) (j := j) r hT hr (Classical.choose hy') fun i => funext fun z => ?_
    have w := contCocycle_map_character pt (𝒯.E.norm_t_lt y.2) (near_ball hn) z
    simp only [Form.on, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval]
    exact Classical.choose_spec hy' i _ w

end ArtinAllFieldsProofs.PowerSeriesAlongArc
