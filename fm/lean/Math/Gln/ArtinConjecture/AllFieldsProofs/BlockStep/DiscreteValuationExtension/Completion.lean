import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

theorem exists_complete (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] :
    ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : ArtinSoluble.CA.IsCNL 𝔒) (g : W →+* 𝔒),
      Function.Injective g ∧ IsLocalHom g := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hfg : (maximalIdeal W).FG := IsNoetherian.noetherian _
  let C := AdicCompletion (maximalIdeal W) W
  let g : W →+* C := algebraMap W (AdicCompletion (maximalIdeal W) W)
  have hloc : IsLocalHom g := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have hinj : Function.Injective g := AdicCompletion.of_injective (maximalIdeal W) W
  have hcomp : IsAdicComplete (maximalIdeal C) C := AdicCompletion.isAdicComplete_of_fg hfg
  have hmax : maximalIdeal C = Ideal.span {g p} := by
    have h1 : maximalIdeal C = (maximalIdeal W).map g := AdicCompletion.maximalIdeal_eq_map (R := W)
    rw [h1, congrArg (Ideal.map g) hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hnz : g p ≠ 0 := fun h => hp.ne_zero (hinj (h.trans (map_zero g).symm))
  have hfac : ∀ x : C, x ≠ 0 → ∃ (n : ℕ) (u : Cˣ), x = g p ^ n * u := by
    intro x hx
    by_contra hcon
    apply hx
    refine IsHausdorff.haus hcomp.toIsHausdorff x fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have : t ∈ maximalIdeal C := fun hu => hcon ⟨n, hu.unit, ht.trans (by simp)⟩
      rw [hmax, Ideal.mem_span_singleton] at this
      rw [ht, pow_succ]
      exact mul_dvd_mul_left _ this
  have hpow : ∀ n : ℕ, g p ^ n ≠ 0 := fun n h => pow_ne_zero n hp.ne_zero (hinj (by rw [map_pow, h, map_zero]))
  have : NoZeroDivisors C := ⟨fun {a b} hab => by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, u, rfl⟩ := hfac a hcon.1
    obtain ⟨n, v, rfl⟩ := hfac b hcon.2
    apply hpow (m + n)
    rw [show g p ^ m * u * (g p ^ n * v) = g p ^ (m + n) * ↑(u * v) by push_cast; ring] at hab
    exact (Units.mul_left_eq_zero _).1 hab⟩
  have : IsDomain C := NoZeroDivisors.to_isDomain C
  have hnoeth : IsNoetherianRing C := ArtinSoluble.CA.isNoetherianRing_adicCompletion _
  have hnf : ¬ IsField C := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact hnz
  have hdvr : IsDiscreteValuationRing C :=
    ((IsDiscreteValuationRing.TFAE C hnf).out 1 5).2 (show (maximalIdeal C).IsPrincipal from ⟨⟨g p, hmax⟩⟩)
  exact ⟨C, inferInstance, ‹IsDomain C›, hdvr, ⟨⟩, g, hinj, hloc⟩

end ArtinAllFieldsProofs.TraitExistence
