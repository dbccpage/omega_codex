import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.AlgebraicClosureIsomorphism
import Gln.AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.ConjugationTransport

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

theorem exists_finite_intermediateField_conj_fixes {F kk O1 O2 : Type} [Field F] [Field kk] [Finite kk] [Field O1] [Field O2]
    [Algebra (RatFunc F) O1] [Algebra (RatFunc kk) O2] [Algebra.IsAlgebraic (RatFunc F) O1]
    (ψ : O1 ≃+* O2)
    (hX : ψ (algebraMap (RatFunc F) O1 RatFunc.X) = algebraMap (RatFunc kk) O2 RatFunc.X)
    (E2 : IntermediateField (RatFunc kk) O2) [FiniteDimensional (RatFunc kk) E2] :
    ∃ E1 : IntermediateField (RatFunc F) O1, FiniteDimensional (RatFunc F) E1 ∧
      ∀ h : O1 ≃ₐ[RatFunc F] O1, (∀ x ∈ E1, h x = x) → ∀ x ∈ E2, ψ (h (ψ.symm x)) = x := by
  let b := Module.finBasis (RatFunc kk) E2
  let S : Set O1 := Set.range (fun i => ψ.symm (b i : O2)) ∪
    Set.range (fun x : kk => ψ.symm (algebraMap (RatFunc kk) O2 (RatFunc.C x)))
  have hSf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hSf.to_subtype
  refine ⟨IntermediateField.adjoin (RatFunc F) S,
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc F) x).isIntegral, fun h hh x hx => ?_⟩
  let σ : O2 →+* O2 := ((ψ.symm.trans h.toRingEquiv).trans ψ).toRingHom
  have hσ : ∀ z, σ z = ψ (h (ψ.symm z)) := fun _ => rfl
  have hS : ∀ s ∈ S, h s = s := fun s hs => hh s (IntermediateField.subset_adjoin _ _ hs)
  have hrat : ∀ r, σ (algebraMap (RatFunc kk) O2 r) = algebraMap _ O2 r :=
    map_algebraMap_ratFunc_eq_self_of_fixes_X σ (fun x => by rw [hσ, hS _ (Or.inr ⟨x, rfl⟩), RingEquiv.apply_symm_apply])
      (by rw [hσ, ← hX, RingEquiv.symm_apply_apply, AlgEquiv.commutes])
  have hb : ∀ i, σ (b i) = b i := fun i => by
    rw [hσ, hS _ (Or.inl ⟨i, rfl⟩), RingEquiv.apply_symm_apply]
  rw [← hσ]
  have hx' : x = ∑ i, algebraMap (RatFunc kk) O2 (b.repr ⟨x, hx⟩ i) * (b i : O2) := by
    calc x = ((∑ i, b.repr ⟨x, hx⟩ i • b i : E2) : O2) := by rw [b.sum_repr]
      _ = _ := by simp [Algebra.smul_def]
  rw [hx', map_sum]
  simp only [map_mul, hrat, hb]

theorem trans_holds : TransferStatement₂ := by
  intro p _ F kk _ _ _ _ _ _ c c' om n a epF yF gaF hG hc
  obtain ⟨-, -, hEp, hy, hgaq⟩ := hG
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP (Cl (RatFunc F)) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc F) (Cl (RatFunc F))).injective p
  obtain ⟨eF, heF1, heF2, heF3⟩ := exists_ringHom_inverse_of_constantsRingBijection epF hEp
  have hA : ∀ u : AlgebraicClosure kk, ∃ m, 1 ≤ m ∧ u ^ (p ^ m) = u := fun u => by
    obtain ⟨m, hm, hu⟩ := heF1 u
    exact ⟨m, hm, eF.injective (by rw [map_pow, hu])⟩
  let ι : AlgebraicClosure kk →ₐ[kk] Cl (RatFunc kk) := IsAlgClosed.lift
  have hιk : ∀ u, ∃ m, 1 ≤ m ∧ ι.toRingHom u ^ (p ^ m) = ι.toRingHom u := fun u => by
    obtain ⟨m, hm, hu⟩ := hA u
    exact ⟨m, hm, by rw [← map_pow, hu]⟩
  have hFC : ∀ x : F, algebraMap F (Cl (RatFunc F)) x =
      algebraMap (RatFunc F) (Cl (RatFunc F)) (RatFunc.C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F), RatFunc.algebraMap_eq_C]
  have hιalg : ∀ x : kk, ι (algebraMap kk (AlgebraicClosure kk) x) =
      algebraMap (RatFunc kk) (Cl (RatFunc kk)) (RatFunc.C x) := fun x => by
    rw [ι.commutes, IsScalarTower.algebraMap_apply kk (RatFunc kk), RatFunc.algebraMap_eq_C]
  obtain ⟨jF, hjFC, hjFX⟩ := exists_ratFunc_ringHom_of_eval2_ne_zero eF (algebraMap (RatFunc F) (Cl (RatFunc F)) RatFunc.X)
    (fun P hP => eval2_ratFunc_X_ne_zero_of_pow_pow_eq_self (p := p) (F0 := F) eF (fun x => heF1 x) P hP)
  obtain ⟨jV, hjVC, hjVX⟩ := exists_ratFunc_ringHom_of_eval2_ne_zero ι.toRingHom
    (algebraMap (RatFunc kk) (Cl (RatFunc kk)) RatFunc.X)
    (fun P hP => eval2_ratFunc_X_ne_zero_of_pow_pow_eq_self (p := p) (F0 := kk) ι.toRingHom hιk P hP)
  have h0 : epF 0 = 0 := by rw [← map_zero eF, heF2]
  let φF : F →+* AlgebraicClosure kk :=
    { toFun := fun x => epF (algebraMap (RatFunc F) (Cl (RatFunc F)) (RatFunc.C x))
      map_one' := by simp only [map_one, hEp.2.1]
      map_mul' := fun x y => by
        simp only [map_mul]
        exact (hEp.2.2 _ (algebraMap_ratFunc_C_mem_kO (p := p) x) _ (algebraMap_ratFunc_C_mem_kO (p := p) y)).2
      map_zero' := by simp only [map_zero, h0]
      map_add' := fun x y => by
        simp only [map_add]
        exact (hEp.2.2 _ (algebraMap_ratFunc_C_mem_kO (p := p) x) _ (algebraMap_ratFunc_C_mem_kO (p := p) y)).1 }
  obtain ⟨laF, hlaF⟩ := exists_ratFunc_ringHom_comp_eq_algebraMap φF jF (fun x => by
      rw [hjFC]; exact heF3 _ (algebraMap_ratFunc_C_mem_kO (p := p) x)) hjFX
  obtain ⟨laV, hlaV⟩ := exists_ratFunc_ringHom_comp_eq_algebraMap (algebraMap kk (AlgebraicClosure kk)) jV (fun x => by
      rw [hjVC]; exact hιalg x) hjVX
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_compatible_of_algebraic jF jV (exists_eval2_eq_zero_of_comp_eq_algebraMap jF laF hlaF) (exists_eval2_eq_zero_of_comp_eq_algebraMap jV laV hlaV)
  have hψC : ∀ u, ψ (eF u) = ι u := fun u => by rw [← hjFC, hψ, hjVC]; rfl
  have hψX : ψ (algebraMap (RatFunc F) (Cl (RatFunc F)) RatFunc.X) =
      algebraMap (RatFunc kk) (Cl (RatFunc kk)) RatFunc.X := by rw [← hjFX, hψ, hjVX]
  have hψX' : ψ.symm (algebraMap (RatFunc kk) (Cl (RatFunc kk)) RatFunc.X) =
      algebraMap (RatFunc F) (Cl (RatFunc F)) RatFunc.X := by rw [← hψX, RingEquiv.symm_apply_apply]
  have hCk : ∀ x : kk, algebraMap (RatFunc kk) (Cl (RatFunc kk)) (RatFunc.C x) =
      ψ (eF (algebraMap kk (AlgebraicClosure kk) x)) := fun x => by rw [hψC, hιalg]
  have hQ : ∀ x : kk, x ^ (Nat.card kk ^ n) = x := fun x => by
    have := Fintype.ofFinite kk
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_pow n x
  have Hga : ConjugateFixesBase (RatFunc kk) ψ gaF := fun k =>
    map_algebraMap_ratFunc_eq_self_of_fixes_X ((ψ.symm.trans gaF.toRingEquiv).trans ψ).toRingHom (fun x => by
        show ψ (gaF (ψ.symm _)) = _
        rw [hCk, RingEquiv.symm_apply_apply, hgaq _ (heF1 _), ← map_pow, ← map_pow, hQ])
      (by show ψ (gaF (ψ.symm _)) = _; rw [hψX', AlgEquiv.commutes, hψX]) k
  refine ⟨fun x => epF (ψ.symm x), ψ yF, ConjugateAlgEquiv (RatFunc kk) ψ gaF Hga, ⟨⟨inferInstance,
    inferInstance, ⟨⟨fun _ _ => trivial, fun x hx y hy hxy => ψ.symm.injective
      (hEp.1.injOn ((ringEquiv_apply_mem_kO_iff ψ.symm x).2 hx) ((ringEquiv_apply_mem_kO_iff ψ.symm y).2 hy) hxy),
      fun u _ => ⟨ψ (eF u), (ringEquiv_apply_mem_kO_iff ψ _).2 (heF1 u), by
        simp only [RingEquiv.symm_apply_apply, heF2]⟩⟩, by simp only [map_one, hEp.2.1],
      fun x hx y hy => by
        simp only [map_add, map_mul]
        exact hEp.2.2 _ ((ringEquiv_apply_mem_kO_iff ψ.symm x).2 hx) _ ((ringEquiv_apply_mem_kO_iff ψ.symm y).2 hy)⟩,
    ?_, fun x hx => ?_⟩, fun x => ?_⟩, ?_⟩
  · rw [← map_pow, hy]
    unfold fz
    simp only [map_mul, map_pow, map_sub, map_one, hψX]
    rw [← hFC, ← heF3 (algebraMap F (Cl (RatFunc F)) c) (by rw [hFC]; exact algebraMap_ratFunc_C_mem_kO (p := p) c),
      hc, hψC, hιalg]
  · rw [conjugateAlgEquiv_apply, hgaq _ ((ringEquiv_apply_mem_kO_iff ψ.symm x).2 hx), map_pow, RingEquiv.apply_symm_apply]
  · rw [RatFunc.algebraMap_eq_C, hCk]
    simp only [RingEquiv.symm_apply_apply, heF2]
  · intro l io B'
    refine kummerCharacters_transport om io epF yF ψ gaF _ (fun _ => rfl) ?_ ?_ ?_ B'
    · intro g hg k
      exact map_algebraMap_ratFunc_eq_self_of_fixes_X ((ψ.symm.trans g.toRingEquiv).trans ψ).toRingHom (fun x => by
          show ψ (g (ψ.symm _)) = _
          rw [hg _ ((ringEquiv_apply_mem_kO_iff ψ.symm _).2 (algebraMap_ratFunc_C_mem_kO (p := p) x)), RingEquiv.apply_symm_apply])
        (by show ψ (g (ψ.symm _)) = _; rw [hψX', AlgEquiv.commutes, hψX]) k
    · intro g hg k
      simp only [RingEquiv.symm_symm]
      exact map_algebraMap_ratFunc_eq_self_of_fixes_X ((ψ.trans g.toRingEquiv).trans ψ.symm).toRingHom (fun x => by
          show ψ.symm (g (ψ _)) = _
          rw [hg _ ((ringEquiv_apply_mem_kO_iff ψ _).2 (algebraMap_ratFunc_C_mem_kO (p := p) x)), RingEquiv.symm_apply_apply])
        (by show ψ.symm (g (ψ _)) = _; rw [hψX, AlgEquiv.commutes, hψX']) k
    · intro E2 hf
      exact exists_finite_intermediateField_conj_fixes ψ hψX E2

end LFunctionModPrime
end G
end PadicSections
