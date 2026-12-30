import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreClosedPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.MovingCorner
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC
open ArtinAllFields.Pat (OO)
open LocalAtP (PlainUniversalRingEmpty)
open Smo (sat_iff)

theorem sat_witness {R : Type} [CommRing R] {I J 𝔭 : Ideal R} [IsNoetherianRing (R ⧸ I)] [𝔭.IsPrime] (IJ : I ≤ J) (_J𝔭 : J ≤ 𝔭)
    (le : 𝔭 ≤ sat J 𝔭) : ∃ u ∉ 𝔭, ∀ r ∈ 𝔭, u * r ∈ J := by
  set π := Ideal.Quotient.mk I
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (𝔭.map π)
  have pre : ∀ x ∈ s, ∃ g ∈ 𝔭, π g = x := fun x hx =>
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 (hs ▸ Ideal.subset_span hx)
  choose! g hg eg using pre
  choose! u hu hr using fun x (hx : x ∈ s) => sat_iff.1 (le (hg x hx))
  refine ⟨s.prod u, 𝔭.primeCompl.prod_mem hu, fun r h => ?_⟩
  have : 𝔭.map π ≤ Submodule.comap (LinearMap.mulLeft (R ⧸ I) (π (s.prod u))) (J.map π) := by
    rw [← hs]
    refine Submodule.span_le.2 fun x hx => ?_
    show π (s.prod u) * x ∈ J.map π
    rw [← eg x hx, ← map_mul]
    exact Ideal.mem_map_of_mem _ (J.mem_of_dvd (mul_dvd_mul_right (s.dvd_prod_of_mem u hx) _) (hr x hx))
  have h' : π (s.prod u) * π r ∈ J.map π := this (Ideal.mem_map_of_mem _ h)
  rw [← map_mul] at h'
  exact (Ideal.mem_quotient_iff_mem IJ).1 h'

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W]

theorem pointO {C : CompleteFieldOverPadicComplex p} (e : 𝕆 (OO W) →+* C) (h : IsPoint e) : IsPoint (e.comp (algebraMap (OO W) (𝕆 (OO W)))) := by
  obtain ⟨M, ρ, h0, h1, H⟩ := h
  have hp : ‖(p : C)‖ < 1 := Corner.norm_p
  have hle : (maximalIdeal (OO W)).map (algebraMap (OO W) (𝕆 (OO W))) ≤ maximalIdeal (𝕆 (OO W)) := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => (IsLocalRing.mem_maximalIdeal _).2 fun ux => ?_
    haveI : IsDiscreteValuationRing (OO W) := IsScal.isDVR (p := p)
    haveI : IsDomain (OO W) := IsScal.isDomain (p := p)
    haveI : CharZero (OO W) := IsScal.charZero (p := p)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (OO W)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ] at hx
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul] at ux
    have uπ := isUnit_of_mul_isUnit_right ux
    obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : OO W) ≠ 0) hπ
    have up : IsUnit (p : 𝕆 (OO W)) := by
      rw [← map_natCast (algebraMap (OO W) (𝕆 (OO W))) p, hj, map_mul, map_pow]
      exact (u.isUnit.map _).mul (uπ.pow j)
    obtain ⟨v, hv⟩ := up.exists_right_inv
    have e1 : (p : C) * e v = 1 := by rw [← map_natCast e, ← map_mul, hv, map_one]
    have b : ∀ m : ℕ, ‖e v‖ ^ m ≤ M := fun m => by
      rw [← norm_pow, ← map_pow]; simpa using H 0 (v ^ m) (by simp)
    have ev : ‖e v‖ ≤ 1 := by
      by_contra! hgt
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M hgt
      exact (b m).not_gt hm
    have := congrArg (fun t : C => ‖t‖) e1
    simp only [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (p : C), norm_nonneg (e v)]
  refine ⟨M, ρ, h0, h1, fun k a ha => H k _ (Ideal.pow_right_mono hle k ?_)⟩
  rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha

variable {D : Setting p} {n : ℕ} {O : Type} [CommRing O] [IsScal p O] {C : CompleteFieldOverPadicComplex p} [Algebra O C]

theorem ker_finite (N : LocalAtP.Num O (C : Type)) (y : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ) :
    ((Ideal.Quotient.mk (RingHom.ker (N.Λ.val.toRingHom.comp y.toRingHom))).comp (algebraMap O (PlainUniversalRingEmpty O D n))).Finite := by
  set I := RingHom.ker (N.Λ.val.toRingHom.comp y.toRingHom)
  let g : (PlainUniversalRingEmpty O D n ⧸ I) →ₐ[O] N.Λ := Ideal.Quotient.liftₐ I y (fun a ha => Subtype.ext ha)
  have gi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    show ((y r : N.Λ) : C) = 0
    rw [show y r = 0 from hx]; rfl
  haveI := N.fin
  haveI : IsNoetherianRing O := inferInstance
  have : Module.Finite O (PlainUniversalRingEmpty O D n ⧸ I) := Module.Finite.of_injective g.toLinearMap gi
  exact RingHom.finite_algebraMap.2 this

theorem const_algebraMap_padicInt {R : Type} [CommRing R] [Algebra (OO W) R] [Algebra ℤ_[p] W] (b : ℤ_[p]) :
    MC.const W R (algebraMap ℤ_[p] W b) = algebraMap (OO W) R (padicIntHom p (OO W) b) :=
  congrArg (algebraMap (OO W) R) (RingHom.congr_fun (padicIntHom_unique ((MC.const W (OO W)).comp (algebraMap ℤ_[p] W))) b)
