import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SplitTorusCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
namespace SplitTorusWhittaker
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem unram_inv {w : Pl E} {φ : AddChar (Fv E w) Circle} (h : Unram w φ) : Unram w φ⁻¹ := by
  obtain ⟨h1, x, hx, e⟩ := h
  refine ⟨fun y hy => ?_, x, hx, fun e' => e ?_⟩
  · rw [AddChar.inv_apply, h1 _ (by simpa using hy)]
  · rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, inv_eq_one] at e'
    exact e'
theorem main (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (w : Ov v) (hψ : Unram w.1 (ψ w)) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hW : IsUnitaryWhittakerModel ψ 𝒲)
    {W} (hm : W ∈ 𝒲) (hS : IsNormalizedSphericalOddUnitary W) {ρ} {α} (hI : IsIsomorphicViaPlace w 𝒲 ρ) (hα : AutomorphicRepresentationsGL.HeckeM ρ α) (μ : LocalCocharacter n v) :
    W (mG (tA μ)) = (δG μ : ℂ) * LocalHarmonicAnalysis.Sph.dominantSchur (mix (μ w) (μ (cO w))) α := by
  obtain ⟨T, Ti, Tr, Te⟩ := hI
  have Tm : ∀ y, T y ∈ 𝒲 := fun y => Tr ▸ LinearMap.mem_range_self T y
  obtain ⟨y, rfl⟩ : W ∈ LinearMap.range T := Tr ▸ hm
  have Te' : ∀ γ y, T (ρ.π γ y) = rt ((splitPlaceGLEquiv hs w).symm γ) (T y) := fun γ y => by
    rw [← Te, toGL_symm]
  have sm : Smooth ρ.π := fun ξ => by
    have : {γ | ρ.π γ ξ = ξ} = (splitPlaceGLEquiv hs w).symm ⁻¹' {g | rt g (T ξ) = T ξ} := Set.ext fun γ => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← Te']
      exact Ti.eq_iff.symm
    rw [this]
    exact (hW.1.2.2.1 _ (Tm ξ)).preimage (splitPlaceGLEquiv hs w).symm.continuous
  have hK : ∀ k ∈ IntegralGLSubgroup w.1 (Fin (2 * n + 1)), (splitPlaceGLEquiv hs w).symm k ∈ OddUnitaryIntegralPoints n v := fun k hk =>
    (toGL_mem_integralGLSubgroup w).1 (by rw [toGL_symm]; exact hk)
  have hy : ∀ k ∈ IntegralGLSubgroup w.1 (Fin (2 * n + 1)), ρ.π k y = y := fun k hk => Ti (by rw [Te']; exact hS.2 _ (hK k hk))
  have hD : dg (dS n (Fv E w.1)) ∈ IntegralGLSubgroup w.1 (Fin (2 * n + 1)) := diagonal_mem_integralGL_iff.2 fun i => by simp [dS]
  set D := dg (dS n (Fv E w.1)) with hDd
  set D' : LocalOddUnitary n v := (splitPlaceGLEquiv hs w).symm D with hD'
  let Λ : ρ.Y →ₗ[ℂ] ℂ := LinearMap.proj D' ∘ₗ T
  have hΛ : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL ρ.π (ψ w)⁻¹ Λ := fun u hu ξ => by
    show T (ρ.π u ξ) D' = _
    have xN : D' * (splitPlaceGLEquiv hs w).symm u * D'⁻¹ ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := (unitriangular_toGL_iff_mem_borelRadical w).1 (by
      rw [map_mul, map_mul, map_inv, toGL_symm, toGL_symm]; exact hu.conj_diagonalGL _)
    have e := hW.2.1 _ (Tm ξ) _ xN D'
    rw [inv_mul_cancel_right] at e
    rw [Te', rt, e, semilocalChar_whittakerArg_of_split h hs w xN, map_mul, map_mul, map_inv, toGL_symm, toGL_symm, sup_conj,
      AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv]
    rfl
  obtain ⟨W0, h0⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (unram_inv hψ) α
  have key := RankinSelbergTheory.hecke_cs sm hα (unram_inv hψ) hΛ hy h0
  have L1 : Λ y = 1 := by
    show T y D' = 1
    have := congrFun (hS.2 _ (hK _ hD)) 1
    rw [rt, one_mul] at this
    rw [this]; exact hS.1
  obtain ⟨t, et, nt⟩ := toGL_oddLevi_torusElement_eq_diagonal w μ
  set ν := mix (μ w) (μ (cO w)) with hν
  let k0 : Fin (2 * n + 1) → (Fv E w.1)ˣ := fun a => (dS n _ a)⁻¹ * (unif w.1 ^ (ν a))⁻¹ * t a
  have ek : D⁻¹ * toGL w (mG (tA μ)) = tμ _ w.1 ν * dg k0 := by
    rw [et, tμ, ← diagonalGL_mul₂, hDd, eq_comm]
    rw [eq_inv_mul_iff_mul_eq, ← diagonalGL_mul₂]
    congr 1; funext a
    have e : ∀ x y z : (Fv E w.1)ˣ, x * (y * (x⁻¹ * y⁻¹ * z)) = z := fun x y z => by
      rw [mul_assoc x⁻¹, mul_left_comm y, mul_inv_cancel_left, mul_inv_cancel_left]
    exact e _ _ _
  have hk0 : dg k0 ∈ IntegralGLSubgroup w.1 (Fin (2 * n + 1)) := diagonal_mem_integralGL_iff.2 fun a => by
    have d1 : ‖((dS n (Fv E w.1) a)⁻¹).val‖ = 1 := by simp [dS]
    have d2 : ‖((unif w.1 ^ ν a)⁻¹).val‖ = qv w.1 ^ ν a := by
      rw [← _root_.zpow_neg, norm_unif_zpow, neg_neg]
    simp only [k0, Units.val_mul, norm_mul, nt a, d1, d2, one_mul]
    rw [← zpow_add₀ (residueCard_pos₃ w.1).ne']
    simp
  have f := key (tμ _ w.1 ν * dg k0)
  rw [RankinSelbergTheory.cs_t h0 ν hk0, L1, one_mul, ← ek] at f
  have e2 : Λ (ρ.π (D⁻¹ * toGL w (mG (tA μ))) y) = T y (mG (tA μ)) := by
    show T (ρ.π _ y) D' = _
    have e3 : (splitPlaceGLEquiv hs w).symm (D⁻¹ * toGL w (mG (tA μ))) = D'⁻¹ * mG (tA μ) := toGL_inj w (by
      rw [toGL_symm, map_mul, map_inv, hD', toGL_symm])
    rw [Te', rt, e3, mul_inv_cancel_left]
  rw [← e2, f, δnh_mix hs w μ]
end SplitTorusWhittaker
open SplitTorusWhittaker in
theorem csSplit : ForAllCMPlaces fun _ _ _ _ n v ψ => Odd ψ → ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ), IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, IsNormalizedSphericalOddUnitary W → Split v → ∀ ρ α,
    IsIsomorphicViaPlace (chosenPlaceAbove₂ v) 𝒲 ρ → AutomorphicRepresentationsGL.HeckeM ρ α →
    UnitaryCasselmanShalikaFormula (fun w a => open Classical in if w = chosenPlaceAbove₂ v then α a else (α a)⁻¹) W := by
  intro E _ _ _ n v ψ hn h ho 𝒲 hW W hm hS hs ρ α hI hα
  have ne : cO (chosenPlaceAbove₂ v) ≠ chosenPlaceAbove₂ v := (split_iff' _).1 hs
  rw [UnitaryCasselmanShalikaFormula, if_pos hs]
  refine ⟨fun w a => ⟨?_, ?_⟩, fun μ => ?_⟩
  · have := RankinSelbergTheory.hecke_ne hα a
    split_ifs
    exacts [this, inv_ne_zero this]
  · rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · simp [ne]
    · simp [ne]
  · have e : Antitone (mix (μ (chosenPlaceAbove₂ v)) (μ (cO (chosenPlaceAbove₂ v)))) ↔ IsDominantCocharacter μ := (mix_anti_iff hn _ _).trans
      ⟨fun hh w => by
        rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
        exacts [hh.1, hh.2], fun hh => ⟨hh _, hh _⟩⟩
    rw [main h hs (chosenPlaceAbove₂ v) (ho _).2 hW hm hS hI hα μ, LocalHarmonicAnalysis.Sph.dominantSchur]
    by_cases d : IsDominantCocharacter μ
    · rw [if_pos d, if_pos (e.2 d)]
      simp
    · rw [if_neg d, if_neg (mt e.1 d), mul_zero]
end UnitaryLift
