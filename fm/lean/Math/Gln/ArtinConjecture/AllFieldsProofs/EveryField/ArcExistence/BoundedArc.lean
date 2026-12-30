import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.Puiseux
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentrePrime
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ArcCentre
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ArcLocus
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundedPuiseux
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

theorem exists_bounded_arc [Big D W] (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e → IsPoint e →
      (∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c)) →
    ∀ d ≠ (0 : z.R), ∃ ι₀ : z.R →+* C⟦X⟧,
      ι₀ d ≠ 0 ∧
      ι₀.comp (algebraMap (OO W) z.R) = (PowerSeries.C : C →+* C⟦X⟧).comp (e.comp (algebraMap (OO W) (𝕆 (OO W)))) ∧
      (∀ c, ι₀ (MC.const W z.R c) = PowerSeries.C (algebraMap ℂ_[p] C (Ints.e c))) ∧
      (∃ 𝔯 : Ideal z.R, 𝔯.IsPrime ∧ 𝔯.comap z.s = centreOf 𝔅 a S ∧ 𝔯 ≤ RingHom.ker (ctr ι₀)) ∧
      (∀ i, ctr ι₀ (z.sol.t i) = 0) ∧ (∀ i, ι₀ (z.sol.t i) ≠ 0) ∧
      ((Ideal.Quotient.mk (RingHom.ker (ctr ι₀))).comp (algebraMap (OO W) z.R)).Finite ∧
      (∀ n, ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ r ∈ maximalIdeal z.R ^ k, ‖PowerSeries.coeff n (ι₀ r)‖ ≤ M * ρ ^ k) ∧
      (∀ a : Matrix (Fin D.N) (Fin D.N) C, a ∈ Submodule.span C (Set.range fun g => ((z.sol.x g).y).map (ctr ι₀))) ∧
      ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V →
        (∀ dual i g, ι₀ (An.chars 𝔣 z.g u dual i g) = PowerSeries.C (ctr ι₀ (An.chars 𝔣 z.g u dual i g))) ∧
        IsOrd ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) D.h ∧
        V2 ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) ⊤ (D.h 0 - D.h ⊤) ∧
        ∃ J : Matrix _ _ C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧
          ∀ g, J * cpt ((z.rep !An.inP u).map ι₀) u g = (cpt ((z.rep !An.inP u).map ι₀) u g).map (PowerSeries.C ·.constantCoeff) * J := by
  filter_upwards [arc_centre (𝔫 := 𝔫) (W := W) 𝔅 a, arc_locus (𝔫 := 𝔫) 𝔅 a] with S hCen hLoc
  intro 𝔣 z hz C e einj epoint econst d hd
  have hkerS : RingHom.ker z.s.toRingHom = 𝔅.P a _ 0 S := hz.ker
  have hsfin : z.s.toRingHom.Finite := hz.finite
  obtain ⟨g₀, hg₀, hdown⟩ := hCen 𝔣 z hz
  obtain ⟨f, hf, y, hy⟩ : ∃ f : PlainUniversalRingEmpty (OO W) D (2 * D.b), f ∉ 𝔅.P a _ 0 S ∧ ∃ y, z.s f = y * d := by
    let _ : Algebra (PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ RingHom.ker z.s.toRingHom) z.R := (RingHom.kerLift z.s.toRingHom).toAlgebra
    have hcomp : (algebraMap (PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ RingHom.ker z.s.toRingHom) z.R).comp (Ideal.Quotient.mk _) = z.s.toRingHom :=
      RingHom.ext fun x => RingHom.kerLift_mk z.s.toRingHom x
    have hint : IsIntegral (PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ RingHom.ker z.s.toRingHom) d := by
      obtain ⟨q, hq, hq0⟩ := hsfin.to_isIntegral d
      exact ⟨q.map (Ideal.Quotient.mk _), hq.map _, by rw [Polynomial.eval₂_map, hcomp]; exact hq0⟩
    have : Nontrivial (PlainUniversalRingEmpty (OO W) D (2 * D.b) ⧸ RingHom.ker z.s.toRingHom) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have hne := Ideal.comap_ne_bot_of_integral_mem hd (Ideal.mem_span_singleton_self d) hint
    obtain ⟨q, hqmem, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨f, fun h => hq0 ?_, ?_⟩
    · rw [Ideal.Quotient.eq_zero_iff_mem, hkerS]; exact h
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hqmem
      exact ⟨y, hy.symm⟩
  obtain ⟨α, hαP, hαf, hαg, hαc, hαW, hαt0, hαt, hαfin, hα1, hαm, hαrest⟩ :=
    hLoc 𝔣 z hz C e einj epoint econst f hf g₀ hg₀
  have hk : RingHom.ker z.s.toRingHom ≤ RingHom.ker α := by rw [hkerS]; exact hαP
  have hloc := z.loc
  have : IsLocalHom z.s.toRingHom := ⟨fun x hx => IsLocalHom.map_nonunit (f := z.s) x hx⟩
  obtain ⟨n₀, c, φ, β, hn₀, hc, hφ1, hφ2, hβ, hβ1, ρ, hρ0, hρ1, hβm⟩ :=
    puiseux_norm_coeff_le C z.s.toRingHom hsfin α hk hα1 hαm
  have hβx : ∀ x, β (z.s x) = φ (α x) := fun x => RingHom.congr_fun hβ x
  have hφcc : ∀ g, PowerSeries.constantCoeff (φ g) = PowerSeries.constantCoeff g := by
    intro g
    have h := hφ1 g 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hφC : ∀ x : C, φ (PowerSeries.C x) = PowerSeries.C x := by
    intro x
    ext m
    by_cases hm : n₀ ∣ m
    · obtain ⟨k, rfl⟩ := hm
      rw [hφ1]
      rcases k with _ | k
      · simp
      · have h1 : n₀ * (k + 1) ≠ 0 := Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hn₀) (Nat.succ_ne_zero k)
        simp [PowerSeries.coeff_C, h1]
    · rw [hφ2 _ _ hm, PowerSeries.coeff_C, if_neg]
      rintro rfl
      exact hm (dvd_zero _)
  have hφinj : ∀ g, φ g = 0 → g = 0 := by
    intro g h
    ext n
    have h' := hφ1 g n
    rw [h, map_zero] at h'
    simpa [hc] using h'.symm
  have hd' : β d ≠ 0 := by
    intro h0
    apply hαf
    apply hφinj
    rw [← hβx, hy, map_mul, h0, mul_zero]
  have hOO : β.comp (algebraMap (OO W) z.R) = (PowerSeries.C : C →+* C⟦X⟧).comp (e.comp (algebraMap (OO W) (𝕆 (OO W)))) := by
    ext x
    rw [RingHom.comp_apply, ← z.s.commutes x, hβx, ← RingHom.comp_apply α, hαW, RingHom.comp_apply, hφC]
  have hconst : ∀ c, β (MC.const W z.R c) = PowerSeries.C (algebraMap ℂ_[p] C (Ints.e c)) := by
    intro c
    rw [← econst c]
    exact RingHom.congr_fun hOO _
  have hker : (RingHom.ker (ctr β)).comap z.s = RingHom.ker (ctr α) := by
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker, ctr, RingHom.comp_apply]
    rw [hβx, hφcc]
  have hQ : (RingHom.ker (ctr β)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔯, h𝔯, h𝔯c, h𝔯le⟩ := hdown _ hQ (by rw [hker]; exact hαc) (by rw [hker, RingHom.mem_ker]; exact hαg)
  have hfin : ((Ideal.Quotient.mk (RingHom.ker (ctr β))).comp (algebraMap (OO W) z.R)).Finite := by
    have hle : RingHom.ker (ctr α) ≤ (RingHom.ker (ctr β)).comap z.s.toRingHom := by
      intro x hx
      have : x ∈ (RingHom.ker (ctr β)).comap z.s := by rw [hker]; exact hx
      exact this
    have h1 : ((Ideal.quotientMap _ z.s.toRingHom hle).comp (Ideal.Quotient.mk _)).Finite := by
      rw [Ideal.quotientMap_comp_mk]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hsfin
    have h2 := RingHom.Finite.of_comp_finite h1
    have h3 : algebraMap (OO W) z.R = z.s.toRingHom.comp (algebraMap (OO W) _) := RingHom.ext fun x => (z.s.commutes x).symm
    rw [h3, ← RingHom.comp_assoc, ← Ideal.quotientMap_comp_mk hle, RingHom.comp_assoc]
    exact h2.comp hαfin
  have hadd : ∀ (x y : C⟦X⟧) (r : ℝ), (∀ n, ‖PowerSeries.coeff n x‖ ≤ r) → (∀ n, ‖PowerSeries.coeff n y‖ ≤ r) →
      ∀ n, ‖PowerSeries.coeff n (x + y)‖ ≤ r := fun x y r hx hy n => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx n) (hy n))
  have hmul : ∀ (x y : C⟦X⟧) (r s : ℝ), 0 ≤ r → 0 ≤ s → (∀ n, ‖PowerSeries.coeff n x‖ ≤ r) → (∀ n, ‖PowerSeries.coeff n y‖ ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (x * y)‖ ≤ r * s := by
    intro x y r s hr hs hx hy n
    rw [PowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun q _ => by
      rw [norm_mul]
      exact mul_le_mul (hx _) (hy _) (norm_nonneg _) hr
  have hpow : ∀ k, ∀ r ∈ maximalIdeal z.R ^ k, ∀ n, ‖PowerSeries.coeff n (β r)‖ ≤ ρ ^ k := by
    intro k
    induction k with
    | zero => intro r _ n; simpa using hβ1 r n
    | succ k ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr (fun x hx y hy => ?_) (fun x y hx hy => ?_)
      · rw [map_mul, pow_succ]
        exact hmul _ _ _ _ (pow_nonneg hρ0 _) hρ0 (ih x hx) (hβm y hy)
      · rw [map_add]
        exact hadd _ _ _ hx hy
  obtain ⟨hspan, hu⟩ := hαrest β φ hβ hφcc hφC
  refine ⟨β, hd', hOO, hconst, ⟨𝔯, h𝔯, h𝔯c, h𝔯le⟩, fun i => ?_, fun i h => hαt i (hφinj _ ?_), hfin,
    fun n => ⟨1, ρ, hρ0, hρ1, fun k r hr => by rw [one_mul]; exact hpow k r hr n⟩, hspan, hu⟩
  · show PowerSeries.constantCoeff (β (z.s _)) = 0
    rw [hβx, hφcc]
    exact hαt0 i
  · rw [← hβx]
    exact h

end ArtinAllFieldsProofs.ArcExistence
