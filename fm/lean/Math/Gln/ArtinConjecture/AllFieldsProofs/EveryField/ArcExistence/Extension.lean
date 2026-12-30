import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundaryExtension
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundaryUniformizer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem extend [Big D W] {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} (z : ParallelLocusPoint 𝔣 𝔫 𝔓)
    (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C) (he : Function.Injective e) (hp : IsPoint e) (ι₀ : z.R →+* C⟦X⟧)
    (compat : ι₀.comp (algebraMap (OO W) z.R) = (PowerSeries.C : C →+* C⟦X⟧).comp (e.comp (algebraMap (OO W) (𝕆 (OO W)))))
    (hc : ∀ c, ι₀ (MC.const W z.R c) = PowerSeries.C (algebraMap ℂ_[p] C (Ints.e c)))
    (fin : ((Ideal.Quotient.mk (RingHom.ker (ctr ι₀))).comp (algebraMap (OO W) z.R)).Finite)
    (bd : ∀ n, ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ r ∈ maximalIdeal z.R ^ k, ‖PowerSeries.coeff n (ι₀ r)‖ ≤ M * ρ ^ k) :
    ∃ ι : 𝕆 z.R →+* C⟦X⟧, restrictToBase ι = ι₀ ∧ ∀ u : D.B.PrimesAboveP D.K.K, IsArc (baseCoefficientHom (z.j u)) ι := by
  classical
  have hP : RingHom.ker (ctr ι₀) ≠ ⊤ := RingHom.ker_ne_top _
  have hPm := IsLocalRing.le_maximalIdeal hP
  obtain ⟨d, g, hg⟩ : ∃ (d : ℕ) (g : Fin d → z.R), ∀ r, ∃ c : Fin d → OO W, r - ∑ j, c j • g j ∈ RingHom.ker (ctr ι₀) := by
    have hfin : Module.Finite (OO W) (z.R ⧸ RingHom.ker (ctr ι₀)) := RingHom.finite_algebraMap.1 fin
    obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := OO W) (M := z.R ⧸ RingHom.ker (ctr ι₀))
    choose g hg using fun j => Ideal.Quotient.mk_surjective (s j)
    refine ⟨d, g, fun r => ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OO W)).1 (hs.ge (Submodule.mem_top (x := Ideal.Quotient.mk _ r)))
    refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Ideal.Quotient.mkₐ_eq_mk (OO W), map_smul, Ideal.Quotient.mkₐ_eq_mk, hg]
  have := ArtinAllFieldsProofs.ArcExistence.isLocalHom_of_span hPm hg
  have small : ∃ x : C, x ≠ 0 ∧ ‖x‖ < 1 := by
    refine ⟨algebraMap ℂ_[p] C (p : ℂ_[p]), ?_, ?_⟩
    · exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    · rw [norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  obtain ⟨ι, hι, hιe, hpt⟩ := ArtinAllFieldsProofs.ArcExistence.exists_bdry_ext small e hp ι₀ compat hPm hg bd
  have hιa : ∀ r, ι (algebraMap z.R (𝕆 z.R) r) = ι₀ r := fun r => RingHom.congr_fun hι r
  have hconst : ∀ c, ι (algebraMap z.R (𝕆 z.R) (MC.const W z.R c)) = PowerSeries.C (algebraMap ℂ_[p] C (Ints.e c)) := fun c => by
    rw [hιa, hc]
  refine ⟨ι, hι, fun u => ⟨⟨hpt, fun a => ?_⟩, fun a => ?_, ?_⟩⟩
  · change PowerSeries.constantCoeff (ι (algebraMap (Z2 p) (𝕆 z.R) a)) = _
    rw [show algebraMap (Z2 p) (𝕆 z.R) a = algebraMap z.R (𝕆 z.R) (algebraMap (Z2 p) z.R a) from rfl, ParallelLocusPoint.z2, hconst,
      PowerSeries.constantCoeff_C, Fits.e_witt]
    rfl
  · change ι (algebraMap z.R (𝕆 z.R) (MC.const W z.R (Big.j u a))) = _
    rw [hconst, Big.e_j]
  · obtain ⟨π, hπ, hdom, hdvr⟩ := ArtinAllFieldsProofs.ArcExistence.exists_bdry_uniformizer (p := p) (OO W)
    refine ⟨𝕆 (OO W), _, inferInstance, hdom, hdvr, 𝕆.map (algebraMap (OO W) z.R), e, hιe, ?_⟩
    have hfe : (ctr ι).comp (𝕆.map (algebraMap (OO W) z.R)) = e := RingHom.ext fun x => by
      change PowerSeries.constantCoeff (ι (𝕆.map (algebraMap (OO W) z.R) x)) = _
      rw [show ι (𝕆.map (algebraMap (OO W) z.R) x) = PowerSeries.C (e x) from RingHom.congr_fun hιe x, PowerSeries.constantCoeff_C]
    have hker : (ctr ι).comp (algebraMap z.R (𝕆 z.R)) = ctr ι₀ := RingHom.ext fun r => congrArg PowerSeries.constantCoeff (hιa r)
    let φ := (Ideal.Quotient.mk (RingHom.ker (ctr ι))).comp (𝕆.map (algebraMap (OO W) z.R))
    let : Algebra (𝕆 (OO W)) (𝕆 z.R ⧸ RingHom.ker (ctr ι)) := φ.toAlgebra
    refine (⟨⟨Finset.univ.image fun j => Ideal.Quotient.mk _ (algebraMap z.R (𝕆 z.R) (g j)), eq_top_iff.2 fun x _ => ?_⟩⟩ :
      Module.Finite (𝕆 (OO W)) (𝕆 z.R ⧸ RingHom.ker (ctr ι)))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨A, hA⟩ := ArtinAllFieldsProofs.ArcExistence.exists_span_bdry hπ e hp (ctr ι) hpt hfe (g := g) (fun r => by rw [hker]; exact hg r) x
    have hx : Ideal.Quotient.mk (RingHom.ker (ctr ι)) x = ∑ j, A j • Ideal.Quotient.mk _ (algebraMap z.R (𝕆 z.R) (g j)) := by
      have : x - ∑ j, 𝕆.map (algebraMap (OO W) z.R) (A j) * algebraMap z.R (𝕆 z.R) (g j) ∈ RingHom.ker (ctr ι) := by
        rw [RingHom.sub_mem_ker_iff, hA, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, show ctr ι (𝕆.map (algebraMap (OO W) z.R) (A j)) = e (A j) from RingHom.congr_fun hfe _]
      rw [Ideal.Quotient.eq.2 this, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
    rw [hx]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end ArtinAllFieldsProofs.ArcExistence
