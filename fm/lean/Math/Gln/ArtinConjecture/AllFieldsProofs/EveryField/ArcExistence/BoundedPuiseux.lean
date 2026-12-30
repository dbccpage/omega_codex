import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.Puiseux
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.GeometricBounds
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

theorem puiseux_norm_coeff_le {R B : Type} [CommRing R] [CommRing B] [IsDomain B] [IsLocalRing R] [IsLocalRing B] [IsNoetherianRing B]
    (C : CompleteFieldOverPadicComplex p) (s : R →+* B) [IsLocalHom s] (hs : s.Finite) (α : R →+* C⟦X⟧) (hk : RingHom.ker s ≤ RingHom.ker α)
    (h1 : ∀ r n, ‖PowerSeries.coeff n (α r)‖ ≤ 1) (hm : ∀ r ∈ maximalIdeal R, ‖PowerSeries.constantCoeff (α r)‖ < 1) :
    ∃ (e : ℕ) (c : C) (φ : C⟦X⟧ →+* C⟦X⟧) (β : B →+* C⟦X⟧), 0 < e ∧ c ≠ 0 ∧
      (∀ f n, PowerSeries.coeff (e * n) (φ f) = c ^ n * PowerSeries.coeff n f) ∧ (∀ f m, ¬ e ∣ m → PowerSeries.coeff m (φ f) = 0) ∧
      β.comp s = φ.comp α ∧ (∀ b n, ‖PowerSeries.coeff n (β b)‖ ≤ 1) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ b ∈ maximalIdeal B, ∀ n, ‖PowerSeries.coeff n (β b)‖ ≤ ρ := by
  classical
  obtain ⟨e, φ0, β0, he, hφ1, hφ2, hβ⟩ := puiseux C s hs α hk
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  have hφα : ∀ r n, ‖PowerSeries.coeff n (φ0 (α r))‖ ≤ 1 := by
    intro r n
    by_cases h : e ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [hφ1]; exact h1 r k
    · rw [hφ2 _ _ h, norm_zero]; exact zero_le_one
  have hc0 : ∀ f, PowerSeries.constantCoeff (φ0 f) = PowerSeries.constantCoeff f := by
    intro f
    have := hφ1 f 0
    simpa using this
  have hβs : ∀ r, β0 (s r) = φ0 (α r) := fun r => by
    have := congrArg (fun g => g r) hβ
    simpa using this
  have hint : s.IsIntegral := hs.to_isIntegral
  let κ0 : B →+* C := PowerSeries.constantCoeff.comp β0
  have hκs : ∀ r, κ0 (s r) = PowerSeries.constantCoeff (α r) := fun r => by
    simp [κ0, hβs, hc0]
  have hκ1 : ∀ b, ‖κ0 b‖ ≤ 1 := by
    intro b
    obtain ⟨P, hPm, hP⟩ := hint b
    apply norm_root_le_one_of_monic (κ0 b) (P.map (PowerSeries.constantCoeff.comp α)) (hPm.map _)
    · intro i
      rw [Polynomial.coeff_map]
      simpa using h1 (P.coeff i) 0
    · rw [Polynomial.eval_map, ← show κ0.comp s = PowerSeries.constantCoeff.comp α from RingHom.ext hκs,
        ← Polynomial.hom_eval₂, hP, map_zero]
  let P0 : Ideal B :=
    { carrier := {b | ‖κ0 b‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        calc ‖κ0 c‖ * ‖κ0 x‖ ≤ 1 * ‖κ0 x‖ := mul_le_mul_of_nonneg_right (hκ1 c) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hx }
  have hmemP0 : ∀ b, b ∈ P0 ↔ ‖κ0 b‖ < 1 := fun b => Iff.rfl
  have hbasePrime : P0.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmemP0]
      simp
    · intro x y hxy
      rw [hmemP0, map_mul, norm_mul] at hxy
      rw [hmemP0, hmemP0]
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      nlinarith [hc.1, hc.2, norm_nonneg (κ0 x)]
  let _ : Algebra R B := s.toAlgebra
  have : Algebra.IsIntegral R B := ⟨hint⟩
  have hmax : maximalIdeal B ≤ P0 := by
    have hcm : P0.comap (algebraMap R B) = maximalIdeal R := by
      symm
      apply (maximalIdeal.isMaximal R).eq_of_le
      · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, hmemP0]
        simp
      · intro r hr
        rw [Ideal.mem_comap, hmemP0]
        show ‖κ0 (s r)‖ < 1
        rw [hκs]; exact hm r hr
    have hPm : P0.IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P0 (by rw [hcm]; exact maximalIdeal.isMaximal R)
    rw [IsLocalRing.eq_maximalIdeal hPm]
  obtain ⟨T, hT⟩ : (maximalIdeal B).FG := IsNoetherian.noetherian _
  obtain ⟨ρ0, hρ00, hρ01, hρ0⟩ := exists_bound_lt_one_of_finite T (fun g => ‖κ0 g‖) (fun g hg =>
    (hmemP0 g).mp (hmax (hT ▸ Ideal.subset_span (Finset.mem_coe.mpr hg))))
  have hκm : ∀ b ∈ maximalIdeal B, ‖κ0 b‖ ≤ ρ0 := by
    intro b hb
    rw [← hT] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hρ0 x (Finset.mem_coe.mp hx)
    | zero => simpa using hρ00
    | add x y _ _ hx hy =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖κ0 a‖ * ‖κ0 x‖ ≤ 1 * ρ0 := mul_le_mul (hκ1 a) hx (norm_nonneg _) zero_le_one
        _ = ρ0 := one_mul _
  have hfin : Module.Finite R B := hs
  obtain ⟨Tb, hTb⟩ := hfin.fg_top
  have hgeo : ∀ b, β0 b ∈ (pcS : Subring C⟦X⟧) := by
    intro b
    obtain ⟨P, hPm, hP⟩ := hint b
    let g : R →+* (pcS : Subring C⟦X⟧) :=
      (φ0.comp α).codRestrict (pcS : Subring C⟦X⟧) (fun r => mem_geomGrowth_of_norm_coeff_le_one _ (hφα r))
    refine mem_geomGrowth_of_monic_root (β0 b) _ (P.map g) rfl (hPm.map g) ?_
    rw [Polynomial.map_map, Polynomial.eval_map]
    have hg : (pcS : Subring C⟦X⟧).subtype.comp g = β0.comp s := by
      rw [hβ]; exact RingHom.ext fun r => rfl
    rw [hg, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨M, L, hM, hL, hML⟩ := exists_uniform_geometric_bound Tb (fun b => β0 b) (fun b _ => hgeo b)
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 2) / (M * L) by positivity) ht1
  obtain ⟨c0, hyp372⟩ : ∃ c0 : C, c0 = algebraMap ℂ_[p] C t ^ k := ⟨_, rfl⟩
  have hc0n : ‖c0‖ = ‖t‖ ^ k := by rw [hyp372, norm_pow, norm_algebraMap']
  have hyp375 : c0 ≠ 0 := by
    rw [← norm_ne_zero_iff, hc0n]; exact (pow_pos ht0 k).ne'
  have hcML : ‖c0‖ * (M * L) ≤ 1 / 2 := by
    rw [hc0n]
    have := hk'.le
    rwa [le_div_iff₀ (by positivity)] at this
  have hML1 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le hM hL
  have hcn : ‖c0‖ ≤ 1 / 2 := by
    calc ‖c0‖ = ‖c0‖ * 1 := (mul_one _).symm
      _ ≤ ‖c0‖ * (M * L) := mul_le_mul_of_nonneg_left hML1 (norm_nonneg _)
      _ ≤ 1 / 2 := hcML
  have hcL : ‖c0‖ * L ≤ 1 := by
    calc ‖c0‖ * L = ‖c0‖ * (1 * L) := by ring
      _ ≤ ‖c0‖ * (M * L) := by gcongr
      _ ≤ 1 / 2 := hcML
      _ ≤ 1 := by norm_num
  have hgoodφ : ∀ r, pcGood (1 / 2 : ℝ) (PowerSeries.rescale c0 (φ0 (α r))) := by
    intro r n
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow]
    constructor
    · calc ‖c0‖ ^ n * ‖PowerSeries.coeff n (φ0 (α r))‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) (by linarith)) (hφα r n) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · intro hn
      calc ‖c0‖ ^ n * ‖PowerSeries.coeff n (φ0 (α r))‖ ≤ ‖c0‖ * 1 :=
            mul_le_mul (pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)) (hφα r n)
              (norm_nonneg _) (norm_nonneg _)
        _ ≤ 1 / 2 := by rw [mul_one]; exact hcn
  have hgoodg : ∀ g ∈ Tb, pcGood (1 / 2 : ℝ) (PowerSeries.rescale c0 (β0 g)) := by
    intro g hg n
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, one_mul]
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hκ1 g
    · have hb := hML g hg n
      have key : ‖c0‖ ^ n * ‖PowerSeries.coeff n (β0 g)‖ ≤ 1 / 2 := by
        calc ‖c0‖ ^ n * ‖PowerSeries.coeff n (β0 g)‖ ≤ ‖c0‖ ^ n * (M * L ^ n) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = M * (‖c0‖ * L) ^ n := by ring
          _ ≤ M * (‖c0‖ * L) := by
              gcongr
              exact pow_le_of_le_one (by positivity) hcL (by omega)
          _ = ‖c0‖ * (M * L) := by ring
          _ ≤ 1 / 2 := hcML
      exact ⟨key.trans (by norm_num), fun _ => key⟩
  have hgood : ∀ b, pcGood (1 / 2 : ℝ) (PowerSeries.rescale c0 (β0 b)) := by
    intro b
    have hb : b ∈ Submodule.span R (Tb : Set B) := by rw [hTb]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx => exact hgoodg x (Finset.mem_coe.mp hx)
    | zero => rw [map_zero, map_zero]; exact coeffBound_zero (by norm_num)
    | add x y _ _ hx hy => rw [map_add, map_add]; exact coeffBound_add hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul]
      have hax : β0 (algebraMap R B a) = φ0 (α a) := hβs a
      rw [hax]
      exact coeffBound_mul (by norm_num) (hgoodφ a) hx
  refine ⟨e, c0 ^ e, (PowerSeries.rescale c0).comp φ0, (PowerSeries.rescale c0).comp β0, he,
    pow_ne_zero _ hyp375, ?_, ?_, ?_, ?_, ?_⟩
  · intro f n
    rw [RingHom.comp_apply, PowerSeries.coeff_rescale, hφ1, pow_mul]
  · intro f m hm'
    rw [RingHom.comp_apply, PowerSeries.coeff_rescale, hφ2 _ _ hm', mul_zero]
  · rw [RingHom.comp_assoc, hβ, ← RingHom.comp_assoc]
  · intro b n
    exact (hgood b n).1
  · refine ⟨max ρ0 (1 / 2), le_max_of_le_left hρ00, max_lt hρ01 (by norm_num), fun b hb n => ?_⟩
    rw [RingHom.comp_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (hκm b hb).trans (le_max_left _ _)
    · exact ((hgood b n).2 hn).trans (le_max_right _ _)

end ArtinAllFieldsProofs.ArcExistence
