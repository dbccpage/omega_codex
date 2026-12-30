import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.TwoVariableSeries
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

theorem lift (h : Good X S x) (arc : IsArc (baseCoefficientHom j) ι) (pt : IsPoint (ctr ι)) (disc : IsDisc u w (x.map (restrictToBase ι))) (hi : High t m w) (γ : Path 𝒯 t C m)
    {c : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (PowerSeries C)}
    (half : IsHalf x (γ.tay pt) c) (lim : ∀ i, γ.IsLim 𝔈 ((cpt x u).map (restrictToBase (ctr ι))) (c i))
    {f : Iwasawa (𝕆 R) 𝒯.G →+* PowerSeries (PowerSeries C)} (f0 : ctr f = γ.tay pt) (fs : ∀ a, f (algebraMap _ _ a) = (ι a).map PowerSeries.C)
    (fq : ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (hq : IsPoint (q.toRingHom.comp ι)) (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
      (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) → Φ.comp f = γ.tay hq) :
    ∃ c' : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (PowerSeries (PowerSeries C)),
      IsHalf x f c' ∧ (∀ i, (c' i).map PowerSeries.constantCoeff = c i) ∧
      ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), IsCoefficientCompatiblePoint (baseCoefficientHom j) (q.toRingHom.comp ι) → ∀ (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
        (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) →
        ∃ hh : Chars 𝒯.G C → Half u × Fin N → Form u.K.fixingSubgroup (Fin N) A,
          ∃ s : Finset (u.K.fixingSubgroup × Fin N), (∀ χ i, (hh χ i).support ⊆ s) ∧
          (∀ i a, HolOn (𝒯.hyp t C m) (fun χ => hh χ i a)) ∧ (∀ i a, Φ (c' i a) = γ.jet (fun χ => hh χ i a)) ∧
          ∀ cs : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.E.𝔸 R), IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) cs →
            ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ Mx : Matrix (Half u × Fin N) (Half u × Fin N) A, ∀ i,
              ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase (q.toRingHom.comp ι)))),
                (hh y.2 i).val z = ∑ k, Mx i k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase (q.toRingHom.comp ι)) v y.2 * z a.1 a.2 := by
  classical
  obtain ⟨J, J1, hJ⟩ := disc.const
  have : IsLocalHom (PowerSeries.constantCoeff : PowerSeries (PowerSeries C) →+* _) :=
    ⟨fun a h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩
  have fG : ∀ g : 𝒯.G, f (Iwasawa.of _ g) = PowerSeries.C (PowerSeries.coeff 0 (f (Iwasawa.of _ g))) := by
    intro g
    refine eq_C_of_trunc _ fun k => ?_
    obtain ⟨A, q, -, hq⟩ := exists_trunc C k
    have hw := arc.isCoefficientCompatiblePoint_comp q
    refine ⟨A, q, hq, fun n => ?_⟩
    let Φ : PowerSeries (PowerSeries C) →+* PowerSeries A := (PowerSeries.map q.toRingHom).comp swapPowerSeriesVariables
    have hΦ : ∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n) := by
      intro s n; simp [Φ, coeff_swapPowerSeriesVariables]
    have e := congrArg (fun φ => PowerSeries.coeff n (φ (Iwasawa.of _ g))) (fq A q hw.toIsPt.point Φ hΦ)
    simp only [RingHom.comp_apply, hΦ] at e
    rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff n (γ.jet (ev (q.toRingHom.comp ι) (Iwasawa.of _ g))) =
      algebraMap C A (PowerSeries.coeff n ((ctr f) (Iwasawa.of _ g)))
    rw [f0]
    change _ = algebraMap C A (PowerSeries.coeff n (γ.jet (ev (ctr ι) (Iwasawa.of _ g))))
    have h1 : ev (C := C) (q.toRingHom.comp ι) (Iwasawa.of (𝕆 R) g) = fun χ => algebraMap C A (ev (C := C) (ctr ι) (Iwasawa.of (𝕆 R) g) χ) := by
      letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
      funext χ; rw [ev_of, ev_of]; rfl
    rw [h1, jet_alg γ (Torus.holOn_ev pt _), PowerSeries.coeff_map]
  have hc0 : atU (γ.tay pt) = PowerSeries.constantCoeff.comp (atU f) := by rw [← f0]; rfl
  have e1 : ∀ g i k, ((MC.locTw 𝒯.π (cpt x u)) g).map (atU f) i k =
      PowerSeries.C (PowerSeries.coeff 0 (f (Iwasawa.of _ (𝒯.π g)))) * PowerSeries.map PowerSeries.C ((cpt x u g).map (restrictToBase ι) i k) := by
    intro g i k
    change atU f ((Iwasawa.of R (𝒯.π g)) * algebraMap R _ (cpt x u g i k)) = _
    rw [map_mul, ← fG]
    simp only [atU, RingHom.comp_apply, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_algebraMap, fs, Matrix.map_apply]
  have e0 : ∀ g i k, ((MC.locTw 𝒯.π (cpt x u)) g).map (atU (γ.tay pt)) i k =
      PowerSeries.coeff 0 (f (Iwasawa.of _ (𝒯.π g))) * PowerSeries.C (PowerSeries.constantCoeff ((cpt x u g).map (restrictToBase ι) i k)) := by
    intro g i k
    rw [hc0]
    change PowerSeries.constantCoeff ((((MC.locTw 𝒯.π (cpt x u)) g).map (atU f)) i k) = _
    rw [e1, map_mul, PowerSeries.constantCoeff_C, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _), PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hJ2 : ∀ g, J.map (PowerSeries.map PowerSeries.C) * ((MC.locTw 𝒯.π (cpt x u)) g).map (atU f) =
      (((MC.locTw 𝒯.π (cpt x u)) g).map (atU (γ.tay pt))).map PowerSeries.C * J.map (PowerSeries.map PowerSeries.C) := by
    intro g
    have h := congrArg (Matrix.map · (PowerSeries.map (PowerSeries.C (R := C)))) (hJ g)
    simp only [Matrix.map_mul] at h
    have m1 : ((MC.locTw 𝒯.π (cpt x u)) g).map (atU f) =
        PowerSeries.C (PowerSeries.coeff 0 (f (Iwasawa.of _ (𝒯.π g)))) • ((cpt x u g).map (restrictToBase ι)).map (PowerSeries.map PowerSeries.C) := by
      refine Matrix.ext fun i k => ?_; rw [e1]; rfl
    have m0 : (((MC.locTw 𝒯.π (cpt x u)) g).map (atU (γ.tay pt))).map PowerSeries.C =
        PowerSeries.C (PowerSeries.coeff 0 (f (Iwasawa.of _ (𝒯.π g)))) •
          (((cpt x u g).map (restrictToBase ι)).map fun x => PowerSeries.C (PowerSeries.constantCoeff x)).map (PowerSeries.map PowerSeries.C) := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.map_apply, e0, map_mul]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, PowerSeries.map_C]
    rw [m1, m0, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ h
  refine ⟨fun i => mv J (c i), ⟨?_, ⟨?_, ?_⟩, ?_⟩, fun i => mv_const J1 _, ?_⟩
  · exact regular_of_comp PowerSeries.constantCoeff (hc0 ▸ half.reg)
  · intro i v
    exact cycle_mv (c i) (fun g => ((MC.locTw 𝒯.π (cpt x u)) g).map (atU (γ.tay pt))) (fun v => half.cond.cycle i v) _ _ hJ2 v
  · obtain ⟨z, hz⟩ := half.cond.indep
    refine ⟨z, PowerSeries.isUnit_iff_constantCoeff.2 ?_⟩
    have : (Matrix.of fun i k => (mv J (c i)).on (atU f) (MC.locTw 𝒯.π (cpt x u)) (z k)).map PowerSeries.constantCoeff =
        Matrix.of fun i k => (c i).on (atU (γ.tay pt)) (MC.locTw 𝒯.π (cpt x u)) (z k) := by
      ext i k; simp only [Matrix.map_apply, Matrix.of_apply, Form.on]; rw [MC.CohomologyPosition.Fn.map_val, mv_const J1, hc0]; rfl
    rw [RingHom.map_det, RingHom.mapMatrix_apply, this]; exact hz
  · obtain ⟨g, hg, hu⟩ := half.moves
    refine ⟨g, hg, fun n hn => PowerSeries.isUnit_iff_constantCoeff.2 ?_⟩
    have := hu n hn
    rw [← f0] at this
    simpa using this
  · intro A q hw Φ hΦ
    choose S H hS hH hK using lim
    have ΦC : ∀ s : PowerSeries C, Φ (PowerSeries.C s) = PowerSeries.map (algebraMap C A) s := by
      intro s; ext n
      rw [hΦ, PowerSeries.coeff_map]
      have : (PowerSeries.mk fun k => PowerSeries.coeff n (PowerSeries.coeff k (PowerSeries.C s))) =
          PowerSeries.C (PowerSeries.coeff n s) := by
        ext k; rcases k with _ | k <;> simp [PowerSeries.coeff_C]
      rw [this, ← PowerSeries.algebraMap_eq, AlgHom.commutes]
    have ΦJ : ∀ s : PowerSeries C, Φ (PowerSeries.map PowerSeries.C s) = PowerSeries.C (q s) := by
      intro s; ext n
      rw [hΦ, PowerSeries.coeff_C]
      rcases n with _ | n
      · congr 1; ext k; simp [PowerSeries.coeff_map]
      · have : (PowerSeries.mk fun k => PowerSeries.coeff (n + 1) (PowerSeries.coeff k (PowerSeries.map PowerSeries.C s))) = 0 := by
          ext k; simp [PowerSeries.coeff_map, PowerSeries.coeff_C]
        rw [this, map_zero]; simp
    refine ⟨fun χ i => liftFormComp (H i χ) (J.map q), (Finset.univ.biUnion S).image Prod.fst ×ˢ Finset.univ,
      ?_, ?_, ?_, ?_⟩
    · intro χ i
      exact liftFormComp_support _ _ fun b hb => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hS i χ hb⟩
    · intro i a
      simp only [liftFormComp_apply]
      exact holOn_sum _ fun l => (holOn_alg (hH i _).1).mul (holOn_const' _)
    · intro i a
      simp only [liftFormComp_apply, Matrix.map_apply]
      unfold mv
      rw [form_comp_apply, map_sum, jet_comb γ (fun l => (hH i _).1)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Matrix.map_apply, ΦJ, Form.map, Finsupp.mapRange_apply, ΦC, (hH i _).2]
    · intro cs hcs
      letI : NormedAlgebra (PadicAlgCl p) A := NormedAlgebra.restrictScalars (PadicAlgCl p) C A
      have ptA : IsPoint (restrictToBase (q.toRingHom.comp ι)) := hw.toIsPt.point.comp (algebraMap R (𝕆 R))
      have ptC : IsPoint (restrictToBase (ctr ι)) := pt.comp (algebraMap R (𝕆 R))
      have ptA' : IsPoint ((algebraMap C A).comp (restrictToBase (ctr ι))) := isPoint_alg ptC
      have wiC : ∀ a, (restrictToBase (ctr ι)) (j (CharacterCase.CharacterBoundary.unr u.K a)) = algebraMap (PadicAlgCl p) C a.1 := by
        intro a
        have := arc.wi (CharacterCase.CharacterBoundary.unr u.K a)
        change PowerSeries.constantCoeff (ι (baseCoefficientHom j _)) = _
        rw [this, PowerSeries.constantCoeff_C]
        exact (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C a.1).symm
      have jC : (restrictToBase (ctr ι)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K)) = algebraMap (Blk.Unr p) C := by
        ext a; exact wiC a
      have jA' : ((algebraMap C A).comp (restrictToBase (ctr ι))).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K)) = algebraMap (Blk.Unr p) A := by
        ext a; simp only [RingHom.comp_apply, wiC]; rfl
      have jA : (restrictToBase (q.toRingHom.comp ι)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K)) = algebraMap (Blk.Unr p) A := by
        ext a
        have := hw.wi (CharacterCase.CharacterBoundary.unr u.K a)
        change (q.toRingHom.comp ι) (baseCoefficientHom j _) = _
        rw [this, IsScalarTower.algebraMap_apply ℂ_[p] C A]
        change algebraMap C A (algebraMap ℂ_[p] C (algebraMap (PadicAlgCl p) ℂ_[p] a.1)) = _
        rw [← IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]
        rfl
      obtain ⟨ζ, hζ⟩ := Torus.far_far 𝔈 𝒯 t C m
      have FC := hζ.eventually ((Edge.far_iff _).1 (hcs.far C C ζ (restrictToBase (ctr ι)) ptC jC))
      have FA := hζ.eventually ((Edge.far_iff _).1 (hcs.far C A ζ _ ptA jA))
      have F' := hζ.eventually ((Edge.far_iff _).1 (hcs.far C A ζ _ ptA' jA'))
      have K := Filter.eventually_all.2 fun i => hK i
      filter_upwards [FC, FA, F', K] with y hC hA h' hk
      simp only [mul_div_cancel] at hC hA h'
      have st1 : ∀ i, ∃ M' : Half u × Fin N → C, ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (ctr ι))),
          (H i y.2).val z = ∑ k, M' k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase (ctr ι)) v y.2 * z a.1 a.2 := by
        intro i
        refine exists_comb _ (LinearMap.pi fun k => finsuppLinearForm (cs k) fun v => 𝒯.E.val (restrictToBase (ctr ι)) v y.2) (finsuppLinearForm (H i y.2) id) hC.1 ?_
        intro z hz hv
        exact hk i z ⟨hz, fun ρ hρ => ((hC.2 ρ hρ).2 z hz).2 hv⟩
      choose M' hM' using st1
      let b := Module.finBasis C A
      letI : NontriviallyNormedField C := ⟨let ⟨a, ha⟩ := NormedField.exists_one_lt_norm (PadicAlgCl p)
        ⟨algebraMap _ C a, by rwa [norm_algebraMap']⟩⟩
      have cont : ∀ k, Continuous (b.coord k) := fun k => (b.coord k).continuous_of_finiteDimensional
      have dec : ∀ w ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map ((algebraMap C A).comp (restrictToBase (ctr ι)))),
          ∀ k, (fun g i => b.repr (w g i) k) ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (ctr ι))) := by
        intro w hw k
        refine ⟨continuous_pi fun i => (cont k).comp ((continuous_apply i).comp hw.1), fun g g' => ?_⟩
        funext i
        have := congrFun (hw.2 g g') i
        simp only [Pi.add_apply] at this ⊢
        rw [this, map_add, Finsupp.add_apply]
        congr 1
        have key : ∀ (s d : C) (a : A), b.repr ((s • algebraMap C A d) * a) k = (s • d) * b.repr a k := by
          intro s d a
          rw [show (s • algebraMap C A d) * a = (s • d) • a by rw [Algebra.smul_def, Algebra.smul_def (s • d), smul_eq_mul, map_mul],
            map_smul, Finsupp.smul_apply, smul_eq_mul]
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, map_sum,
          Finsupp.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ => key _ _ _
      have st2 : ∀ i, ∀ w ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map ((algebraMap C A).comp (restrictToBase (ctr ι)))),
          ((H i y.2).map (algebraMap C A)).val w = ∑ k, algebraMap C A (M' i k) *
            (cs k).sum fun a v => 𝒯.E.val ((algebraMap C A).comp (restrictToBase (ctr ι))) v y.2 * w a.1 a.2 := by
        intro i w hw
        have e1 : ((H i y.2).map (algebraMap C A)).val w = finsuppLinearForm (H i y.2) (fun v => algebraMap C A (id v)) w := by
          rw [MC.CohomologyPosition.Fn.val_map]; rfl
        have e2 : ∀ k, ((cs k).sum fun a v => 𝒯.E.val ((algebraMap C A).comp (restrictToBase (ctr ι))) v y.2 * w a.1 a.2) =
            finsuppLinearForm (cs k) (fun v => algebraMap C A (𝒯.E.val (restrictToBase (ctr ι)) v y.2)) w := by
          letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
          intro k; simp only [finsuppLinearForm, LinearMap.coe_mk, AddHom.coe_mk, val_alg _ ptC]
        rw [e1, finsuppLinearForm_eq_sum_basis b]
        simp only [e2, finsuppLinearForm_eq_sum_basis b, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show finsuppLinearForm (H i y.2) id (fun g i => b.repr (w g i) β) = (H i y.2).val (fun g i => b.repr (w g i) β) from rfl,
          hM' i _ (dec w hw β), Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Algebra.smul_def, map_mul, mul_assoc]
        rfl
      have inter : ∀ g, J.map q * (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (q.toRingHom.comp ι)) =
          ((y.2 (𝒯.π g) : C) • ((cpt x u) g).map ((algebraMap C A).comp (restrictToBase (ctr ι)))) * J.map q := by
        intro g
        have hq := congrArg (Matrix.map · q) (hJ g)
        simp only [Matrix.map_mul] at hq
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        convert hq using 2
        all_goals refine Matrix.ext fun i k => ?_
        all_goals first
          | rfl
          | (simp only [Matrix.map_apply, RingHom.comp_apply]; rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]; rfl)
      have st3 : ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (q.toRingHom.comp ι))),
          (fun g => J.map q *ᵥ z g) ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map ((algebraMap C A).comp (restrictToBase (ctr ι)))) := by
        intro z hz
        refine ⟨continuous_const.matrix_mulVec hz.1, fun g g' => ?_⟩
        simp only []
        rw [hz.2 g g', Matrix.mulVec_add, Matrix.mulVec_mulVec, inter, ← Matrix.mulVec_mulVec]
      obtain ⟨ρA, hρA⟩ := exists_wRep_twist (cpt x u) (cont_cpt h.toSmall u) ptA (y.2.comp 𝒯.π)
      obtain ⟨ρ', hρ'⟩ := exists_wRep_twist (cpt x u) (cont_cpt h.toSmall u) ptA' (y.2.comp 𝒯.π)
      have per : Blk.IsPeriod ((J.map q).map (algebraMap A (Blk.Per p A))) ρA ρ' :=
        isPeriod_const _ fun w => by rw [← hρA, ← hρ']; exact inter (weilToGalois w)
      have st3' : ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (q.toRingHom.comp ι))),
          ((fun k => (cs k).sum fun a v => 𝒯.E.val (restrictToBase (q.toRingHom.comp ι)) v y.2 * z a.1 a.2) = 0) →
          (fun k => (cs k).sum fun a v => 𝒯.E.val ((algebraMap C A).comp (restrictToBase (ctr ι))) v y.2 * (J.map q *ᵥ z a.1) a.2) = 0 := by
        intro z hz hv
        have hpos := ((hA.2 ρA hρA).2 z hz).2 hv
        have := per.mul_pos hpos
        rw [Blk.ofGal, per.mul_cls (MC.CohomologyPosition.Fn.mem_rankOneForms_of_mem_cocycles hz hρA)] at this
        have e : (fun w => (J.map q).map (algebraMap A (Blk.Per p A)) *ᵥ fun i => algebraMap A (Blk.Per p A) (z (weilToGalois w) i)) =
            fun w i => algebraMap A (Blk.Per p A) ((J.map q *ᵥ z (weilToGalois w)) i) := by
          funext w i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        rw [e] at this
        exact ((h'.2 ρ' hρ').2 _ (st3 z hz)).1 this
      have st4 : ∀ k' : Half u × Fin N, ∃ P : Half u × Fin N → A,
          ∀ z ∈ Blk.cocycles (fun g => (y.2 (𝒯.π g) : C) • ((cpt x u) g).map (restrictToBase (q.toRingHom.comp ι))),
          ((cs k').sum fun a v => 𝒯.E.val ((algebraMap C A).comp (restrictToBase (ctr ι))) v y.2 * (J.map q *ᵥ z a.1) a.2) =
            ∑ k, P k * (cs k).sum fun a v => 𝒯.E.val (restrictToBase (q.toRingHom.comp ι)) v y.2 * z a.1 a.2 := by
        intro k'
        refine exists_comb _ (LinearMap.pi fun k => finsuppLinearForm (cs k) fun v => 𝒯.E.val (restrictToBase (q.toRingHom.comp ι)) v y.2)
          ((finsuppLinearForm (cs k') fun v => 𝒯.E.val ((algebraMap C A).comp (restrictToBase (ctr ι))) v y.2).comp
            (LinearMap.pi fun g => (J.map q).mulVecLin.comp (LinearMap.proj g))) hA.1 ?_
        intro z hz hv
        exact congrFun (st3' z hz hv) k'
      choose P hP using st4
      refine ⟨fun i k => ∑ k', algebraMap C A (M' i k') * P k' k, fun i z hz => ?_⟩
      rw [liftFormComp, MC.CohomologyPosition.Fn.val_comp, st2 i _ (st3 z hz)]
      simp only [hP _ z hz, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

end ArtinAllFieldsProofs.PowerSeriesAlongArc
