import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRankStatement
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.SpanRankBound
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodPairing
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem selfMapPeriodPairing_of_rankBound (hR : PeriodPairingRankBound) (hL0 : LogVanishesOnLevelZeroTorsion) (hH1 : H1) (hD2 : D2) : SelfMapPeriodPairing := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    ζ s'' hZ hex hIn hcl ω hOm hω x hx
  obtain ⟨m, x', θw, w, hPe, hLi, hpair, hrank⟩ := hR l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' s s' V g n gV j J J'
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ζ s'' hZ hex hIn hcl ω hOm hω
  have hss : ∀ u, S.at u 0 = 0 → s'' u = s' u := fun u hu => by
    obtain ⟨y, hy⟩ := exists_picardSystem_of_levelComponent_zero hD2 X u hu
    exact picardSystem_image_unique X (hIn y u hy) (h5 y u hy)
  have hsV : ∀ z, S.at z 0 = 0 → s'' z - z ∈ V := fun z hz => by
    rw [hss z hz, h6]; exact Submodule.subset_span ⟨z, hz, rfl⟩
  have hLV : ∀ z ∈ V, S.V.L (S.at z 0) = 0 := fun z hz => by
    obtain ⟨N, hN⟩ := exists_pow_smul_at_eq_zero_of_mem_span S V _ h6 (by
      rintro _ ⟨u, hu, rfl⟩
      rw [bundledCover_levelComponent_sub, levelComponent_zero_of_push_compatible hD2 X s s' h5 u hu, hu, sub_zero]) z hz
    exact hL0 l f r k ρ R Ω κ P b S F M τ X z N hN
  have hH := hH1 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X ζ s'' V g w gV h1 hZ hsV hLV h7 h8 h9 hPe hLi
  let vec : S.K → LaurentCoefficientFamily r ℂ_[l] := fun a => S.C.co (S.C.h (ζ.symm a - a))
  have hdep : ∀ v : Fin (g + 1) → LaurentCoefficientFamily r ℂ_[l], (∀ i, v i ∈ Set.range vec) → ¬ LinearIndependent ℂ_[l] v := by
    intro v hv hli
    choose a ha using hv
    apply hH (fun i => ζ.symm (a i))
    have e : (fun i => S.C.co (S.C.h (ζ (ζ.symm (a i)) - ζ.symm (a i)))) = (LinearEquiv.neg ℂ_[l]).toLinearMap ∘ v := by
      funext i; simp only [RingEquiv.apply_symm_apply, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.neg_apply, ← ha i, vec]
      rw [← neg_sub, map_neg, map_neg]
    rw [e]; exact hli.map' _ (LinearEquiv.ker _)
  let sv : Set (LaurentCoefficientFamily r ℂ_[l]) := insert (vec x) (Set.range fun i => vec (x' i))
  have hsvf : sv.Finite := (Set.finite_range _).insert _
  have hsvg : Module.finrank ℂ_[l] (Submodule.span ℂ_[l] sv) ≤ g := by
    refine finrank_span_le_of_not_linearIndependent sv hsvf g fun v hv => hdep v fun i => ?_
    rcases hv i with h | ⟨i', h⟩
    · exact ⟨x, h.symm⟩
    · exact ⟨x' i', h⟩
  let A := Fintype.linearCombination ℂ_[l] (fun i => vec (x' i))
  let B := Fintype.linearCombination ℂ_[l] (fun i => fun v : V => θw i v.1)
  let e : (Fin m → ℂ_[l]) → S.K := fun c => ∑ i, S.C.c (c i) * S.C.h (ζ.symm (x' i) - x' i)
  have hcoe : ∀ c, S.C.co (e c) = A c := by
    intro c; simp only [e, A, Fintype.linearCombination_apply, map_sum, coeff_const_mul_eq_smul, vec]
  have hre : ∀ c u, S.at u 0 = 0 → S.C.re (e c * ω u) = ∑ i, c i * θw i (s' u - u) := by
    intro c u hu
    simp only [e, Finset.sum_mul, bundledCover_residue_sum, mul_assoc, re_const_mul, hpair _ u hu]
  have hB0 : ∀ c, (∀ u, S.at u 0 = 0 → ∑ i, c i * θw i (s' u - u) = 0) → B c = 0 := by
    intro c hc
    let Φ : S.Z →ₗ[ℚ_[l]] ℂ_[l] := ∑ i, c i • θw i
    have hΦ : ∀ z, Φ z = ∑ i, c i * θw i z := by intro z; simp [Φ, LinearMap.sum_apply]
    have hV : V ≤ LinearMap.ker Φ := by
      rw [h6, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΦ]; exact hc u hu
    funext v
    simp only [B, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hΦ]; exact hV v.2
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : e c = 0 := bundledCover_eq_zero_of_co_eq_zero S (by rw [hcoe]; exact hc)
    apply hB0; intro u hu; rw [← hre c u hu, h0, zero_mul]
    simp [Lr.re]
  have hrA := LinearMap.finrank_range_add_finrank_ker A
  have hrB := LinearMap.finrank_range_add_finrank_ker B
  have hkAB := Submodule.finrank_mono hker
  have hgB : g ≤ Module.finrank ℂ_[l] (LinearMap.range B) := by
    rw [Fintype.range_linearCombination]; exact hrank
  have hAle : LinearMap.range A ≤ Submodule.span ℂ_[l] sv := by
    rw [Fintype.range_linearCombination]; exact Submodule.span_mono (Set.subset_insert _ _)
  have : FiniteDimensional ℂ_[l] (Submodule.span ℂ_[l] sv) := FiniteDimensional.span_of_finite ℂ_[l] hsvf
  have hAs := Submodule.finrank_mono hAle
  have hAeq : LinearMap.range A = Submodule.span ℂ_[l] sv := Submodule.eq_of_le_of_finrank_eq hAle (by omega)
  have hkeq : LinearMap.ker A = LinearMap.ker B := Submodule.eq_of_le_of_finrank_eq hker (by omega)
  have hxA : vec x ∈ LinearMap.range A := by rw [hAeq]; exact Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨c, hc⟩ := hxA
  have hY : S.C.h (ζ.symm x - x) = e c := by
    rw [← sub_eq_zero]; apply bundledCover_eq_zero_of_co_eq_zero S; rw [map_sub, hcoe, hc, sub_self]
  have hcB : c ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker]; apply hB0; intro u hu; rw [← hre c u hu, ← hY]; exact hx u hu
  rw [← hkeq, LinearMap.mem_ker, hc] at hcB
  exact bundledCover_eq_zero_of_co_eq_zero S hcB

end PadicSections.G.LocalCurveModels
