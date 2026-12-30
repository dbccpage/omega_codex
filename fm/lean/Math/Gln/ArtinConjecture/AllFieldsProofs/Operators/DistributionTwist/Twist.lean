import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.DistributionTwist
open ArtinAllFields.EF.Op ArtinAllFields.EF.Op.LocalMeasure ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open ArtinAllFields.Cx (integ)

variable {Z B A : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z]
  [CommRing B] [CommRing A] [Algebra B A] {I : Ideal B}

theorem smooth_indicator {U : Set Z} (c : IsClopen U) : IsLocallyConstant (U.indicator (1 : Z → B)) := by
  rw [← LocallyConstant.coe_charFn B c]
  exact (LocallyConstant.charFn B c).isLocallyConstant

theorem cont_twist {ψ : Z → B} (hψ : IsCont I ψ) {F : Z → B} (hF : IsCont I F) : IsCont I fun z => ψ z * F z :=
  hF.mul_left hψ.2

theorem cont_ind {ψ : Z → B} (hψ : IsCont I ψ) {U : Set Z} (c : IsClopen U) : IsCont I fun z => ψ z * U.indicator 1 z :=
  cont_twist hψ (.of_isSchwartz (isSch_of_isLocallyConstant (smooth_indicator c)))

theorem smooth_alg {n : ℕ} (le : I ^ n ≤ RingHom.ker (algebraMap B A)) {ψ : Z → B} (hψ : IsCont I ψ) :
    IsLocallyConstant fun z => algebraMap B A (ψ z) := by
  have := (hψ.2 n).comp (Ideal.Quotient.lift (I ^ n) (algebraMap B A) fun a ha => RingHom.mem_ker.1 (le ha))
  simpa [Function.comp_def] using this

variable [IsAdicComplete I B]

theorem alg_adic {κ : Set Z → B} (d : IsDist .univ κ) {n : ℕ} (le : I ^ n ≤ RingHom.ker (algebraMap B A)) {g : Z → B}
    (h : IsCont I g) : algebraMap B A (adic I κ g) = integ κ fun z => algebraMap B A (g z) := by
  obtain ⟨g', s, k, -⟩ := h.approx n
  have e1 : algebraMap B A (adic I κ g) = algebraMap B A (integ κ g') :=
    (RingHom.sub_mem_ker_iff _).1 (le (adic_sub_integ d h s k))
  have e2 : (fun z => algebraMap B A (g z)) = fun z => algebraMap B A (g' z) :=
    funext fun z => (RingHom.sub_mem_ker_iff _).1 (le (k z))
  rw [e1, e2]
  exact (integ_map d (s.mono (Set.subset_univ _)) (Algebra.linearMap B A)).symm

theorem dist_tw {κ : Set Z → B} (d : IsDist .univ κ) {ψ : Z → B} (hψ : IsCont I ψ) :
    IsDist .univ (fun U => adic I κ fun z => ψ z * U.indicator 1 z) := fun U U' t t' dj => by
  show adic I κ _ = adic I κ _ + adic I κ _
  rw [← adic_add d (cont_ind hψ t.isClopen) (cont_ind hψ t'.isClopen)]
  congr 1
  funext z
  simp only [Set.indicator_union_of_disjoint dj, mul_add]

theorem integ_tw {κ : Set Z → B} (d : IsDist .univ κ) {ψ : Z → B} (hψ : IsCont I ψ) {n : ℕ}
    (le : I ^ n ≤ RingHom.ker (algebraMap B A)) {f : Z → A} (hf : IsSch .univ f) :
    integ (fun U => adic I κ fun z => ψ z * U.indicator 1 z) f = integ κ fun z => algebraMap B A (ψ z) * f z := by
  have dv := dist_tw d hψ
  have sm := smooth_alg le hψ
  refine isSchwartz_induction₂ hf (P := fun f => integ (fun U => adic I κ fun z => ψ z * U.indicator 1 z) f =
    integ κ fun z => algebraMap B A (ψ z) * f z) ?_ ?_
  · intro f g a b x y
    have sa : IsSch .univ fun z => algebraMap B A (ψ z) * f z := a.smul sm
    have sb : IsSch .univ fun z => algebraMap B A (ψ z) * g z := b.smul sm
    show integ _ (fun z => f z + g z) = integ κ fun z => algebraMap B A (ψ z) * (f z + g z)
    simp only [mul_add]
    rw [integ_add dv a b, integ_add d sa sb, x, y]
  · intro U w t
    show integ _ (fun y => if y ∈ U then w else 0) = integ κ fun z => algebraMap B A (ψ z) * (if z ∈ U then w else 0)
    rw [integ_ite dv.empty, Algebra.smul_def, alg_adic d le (cont_ind hψ t.isClopen)]
    have ss : IsSch .univ fun z => algebraMap B A (ψ z * U.indicator 1 z) :=
      isSch_of_isLocallyConstant (by simp only [map_mul]; exact sm.mul ((smooth_indicator t.isClopen).comp (algebraMap B A)))
    have := integ_map d ss (LinearMap.mulRight B w)
    simp only [LinearMap.mulRight_apply] at this
    rw [← this]
    congr 1
    funext z
    by_cases hz : z ∈ U <;> simp [hz]

theorem adic_tw {κ : Set Z → B} (d : IsDist .univ κ) {ψ : Z → B} (hψ : IsCont I ψ) {F : Z → B} (hF : IsCont I F) :
    (adic I (fun U => adic I κ fun z => ψ z * U.indicator 1 z) F) = adic I κ fun z => ψ z * F z := by
  refine eq_of_mk I fun e => ?_
  rw [mk_adic (dist_tw d hψ) hF e, mk_adic d (cont_twist hψ hF) e]
  have le : I ^ e ≤ RingHom.ker (algebraMap B (B ⧸ I ^ e)) := by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  have := integ_tw d hψ le (hF.isSchwartz_quotient_pow e)
  refine this.trans ?_
  congr 1

theorem unit_tw {κ : Set Z → B} (h : IsUnitDist κ) (ψ : Z →* Bˣ) (hψ : IsCont I fun z => (ψ z : B)) :
    IsUnitDist fun U => adic I κ fun z => (ψ z : B) * U.indicator 1 z := by
  refine isUnitDist_of_field (dist_tw h.1 hψ) fun k _ _ hM χ s => ?_
  have le : I ^ 1 ≤ RingHom.ker (algebraMap B k) := by
    rw [pow_one]; exact (IsAdicComplete.le_jacobson_bot I).trans fun x hx => Ideal.mem_sInf.1 hx ⟨bot_le, hM⟩
  rw [integ_tw h.1 hψ le (isSch_of_isLocallyConstant s)]
  let χ' : Z →* k := ((algebraMap B k).toMonoidHom.comp ((Units.coeHom B).comp ψ)) * χ
  have s' : IsLocallyConstant χ' := (smooth_alg le hψ).mul s
  exact (h.isUnit_integ (A := k) s').ne_zero

end ArtinAllFieldsProofs.DistributionTwist
