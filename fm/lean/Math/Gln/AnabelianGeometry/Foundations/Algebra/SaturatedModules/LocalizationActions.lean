import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.LocalizationAtPrime
import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.Basic

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem exists_sub_algebraMap_mem_span_p_localizationAtP (hX : X.IsFrobeniusLevelData) (R : ℕ) (hR : 1 < R) (x : X.LocalizationAtP hX)
    (hx : x ^ R - x ∈ Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk}) :
    ∃ a : X.Wk, x - algebraMap X.Wk (X.LocalizationAtP hX) a ∈
      Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk} := by
  rw [mem_span_p_iff_localizationReduction_eq_zero] at hx
  rw [map_sub, map_pow] at hx
  have halg : IsAlgebraic X.k (X.LocalizationReduction hX x) :=
    ⟨Polynomial.X ^ R - Polynomial.X, FiniteField.X_pow_card_sub_X_ne_zero X.k hR, by simp [hx]⟩
  obtain ⟨c, hc⟩ := (isFunField_of_ax X hX).2.2 _ halg
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective c
  refine ⟨w, ?_⟩
  rw [mem_span_p_iff_localizationReduction_eq_zero, map_sub, localizationReduction_algebraMap_Wk, hc, sub_self]

theorem pow_sub_pow_mem_ideal_of_sub_mem (I : Ideal X.A) (a b : X.A) (h : a - b ∈ I) (N : ℕ) : a ^ N - b ^ N ∈ I := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b N
  rw [hc]
  exact I.mul_mem_right _ h

theorem si_iterate_sub_pow_mem_pA (hX : X.IsFrobeniusLevelData) (n : ℕ) (a : X.A) :
    X.Dt.si^[n] a - a ^ (X.q ^ n) ∈ X.pA := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := frobeniusLift_sub_pow_mem X hX (X.Dt.si^[n] a)
    have h2 := pow_sub_pow_mem_ideal_of_sub_mem X X.pA _ _ ih X.q
    rw [← pow_mul, ← pow_succ] at h2
    have := X.pA.add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

theorem si_iterate_mem_primeComplP (hX : X.IsFrobeniusLevelData) (n : ℕ) (s : X.A) (hs : s ∈ X.PrimeComplP hX) :
    X.Dt.si^[n] s ∈ X.PrimeComplP hX := by
  intro h
  apply hs
  have h1 := si_iterate_sub_pow_mem_pA X hX n s
  have h2 : s ^ (X.q ^ n) ∈ X.pA := by
    have := X.pA.sub_mem h h1
    rwa [sub_sub_cancel] at this
  exact (isPrime_ideal_of_isFrobeniusLevelData X hX).mem_of_pow_mem _ h2

def LocalizedFrobeniusPow (hX : X.IsFrobeniusLevelData) (n0 : ℕ) : X.LocalizationAtP hX →+* X.LocalizationAtP hX :=
  IsLocalization.map (X.LocalizationAtP hX) (X.Dt.si ^ n0)
    (show X.PrimeComplP hX ≤ (X.PrimeComplP hX).comap (X.Dt.si ^ n0) from fun s hs => by
      show (X.Dt.si ^ n0) s ∈ X.PrimeComplP hX
      rw [RingHom.coe_pow]
      exact si_iterate_mem_primeComplP X hX n0 s hs)

theorem localizedFrobeniusPow_alg (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (a : X.A) :
    X.LocalizedFrobeniusPow hX n0 (algebraMap X.A (X.LocalizationAtP hX) a) =
      algebraMap X.A (X.LocalizationAtP hX) (X.Dt.si^[n0] a) := by
  rw [LocalizedFrobeniusPow, IsLocalization.map_eq, RingHom.coe_pow]

def LocalizedFrobeniusAlgHom (hX : X.IsFrobeniusLevelData) (n0 : ℕ) : X.LocalizationAtP hX →ₐ[X.Wk] X.LocalizationAtP hX where
  toRingHom := X.LocalizedFrobeniusPow hX n0
  commutes' := fun c => by
    show X.LocalizedFrobeniusPow hX n0 (algebraMap X.Wk (X.LocalizationAtP hX) c) = _
    rw [IsScalarTower.algebraMap_apply X.Wk X.A, localizedFrobeniusPow_alg,
      si_iterate_algebraMap_Wk X (frobenius_algebraMap_of_isFrobeniusLevelData X hX)]

theorem localizedFrobeniusAlgHom_apply (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x : X.LocalizationAtP hX) :
    X.LocalizedFrobeniusAlgHom hX n0 x = X.LocalizedFrobeniusPow hX n0 x := rfl

theorem red_siC (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x : X.LocalizationAtP hX) :
    X.LocalizationReduction hX (X.LocalizedFrobeniusPow hX n0 x) = X.LocalizationReduction hX x ^ (X.q ^ n0) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (X.PrimeComplP hX) x
  simp only
  rw [LocalizedFrobeniusPow, IsLocalization.map_mk', localizationReduction_mk, localizationReduction_mk, div_pow]
  have e : ∀ b : X.A, X.red ((X.Dt.si ^ n0) b) = X.red b ^ (X.q ^ n0) := by
    intro b
    rw [RingHom.coe_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← mem_pA_iff_red_eq_zero X hX]
    exact si_iterate_sub_pow_mem_pA X hX n0 b
  simp only [e]

theorem localizedFrobenius_sub_pow_mem (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x : X.LocalizationAtP hX) :
    X.LocalizedFrobeniusAlgHom hX n0 x - x ^ (X.q ^ n0) ∈
      Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk} := by
  rw [mem_span_p_iff_localizationReduction_eq_zero, map_sub, localizedFrobeniusAlgHom_apply, red_siC, map_pow, sub_self]

theorem act_mem_primeComplP (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (s : X.A) (hs : s ∈ X.PrimeComplP hX) :
    X.act de s ∈ X.PrimeComplP hX := by
  intro h
  apply hs
  rw [mem_pA_iff_red_eq_zero X hX] at h ⊢
  rw [(act_fixes_coordinate_and_commutes X hX de).2.2] at h
  exact (map_eq_zero_iff de de.injective).mp h

def LocalizedGaloisAction (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) : X.LocalizationAtP hX →+* X.LocalizationAtP hX :=
  IsLocalization.map (X.LocalizationAtP hX) ((X.act de : X.A ≃ₐ[X.Wk] X.A) : X.A →+* X.A)
    (show X.PrimeComplP hX ≤ (X.PrimeComplP hX).comap ((X.act de : X.A ≃ₐ[X.Wk] X.A) : X.A →+* X.A)
      from fun s hs => act_mem_primeComplP X hX de s hs)

theorem localizedGaloisAction_alg (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (a : X.A) :
    X.LocalizedGaloisAction hX de (algebraMap X.A (X.LocalizationAtP hX) a) =
      algebraMap X.A (X.LocalizationAtP hX) (X.act de a) := by
  rw [LocalizedGaloisAction, IsLocalization.map_eq]
  rfl

theorem localizedGaloisAction_mul (hX : X.IsFrobeniusLevelData) (de de' : X.LevelGaloisGroup) (x : X.LocalizationAtP hX) :
    X.LocalizedGaloisAction hX (de * de') x = X.LocalizedGaloisAction hX de (X.LocalizedGaloisAction hX de' x) := by
  have : X.LocalizedGaloisAction hX (de * de') = (X.LocalizedGaloisAction hX de).comp (X.LocalizedGaloisAction hX de') := by
    apply IsLocalization.ringHom_ext (X.PrimeComplP hX)
    ext a
    simp only [RingHom.comp_apply, localizedGaloisAction_alg, map_mul, AlgEquiv.mul_apply]
  rw [this, RingHom.comp_apply]

theorem localizedGaloisAction_one (hX : X.IsFrobeniusLevelData) (x : X.LocalizationAtP hX) : X.LocalizedGaloisAction hX 1 x = x := by
  have : X.LocalizedGaloisAction hX 1 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (X.PrimeComplP hX)
    ext a
    simp only [RingHom.comp_apply, localizedGaloisAction_alg, map_one, AlgEquiv.one_apply, RingHom.id_apply]
  rw [this, RingHom.id_apply]

theorem localizedGaloisAction_algebraMap_Wk (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (c : X.Wk) :
    X.LocalizedGaloisAction hX de (algebraMap X.Wk (X.LocalizationAtP hX) c) = algebraMap X.Wk (X.LocalizationAtP hX) c := by
  rw [IsScalarTower.algebraMap_apply X.Wk X.A, localizedGaloisAction_alg, AlgEquiv.commutes]

theorem act_si_iterate_comm (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (n : ℕ) (a : X.A) :
    X.act de (X.Dt.si^[n] a) = X.Dt.si^[n] (X.act de a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (act_fixes_coordinate_and_commutes X hX de).2.1, ih]

theorem localizedGaloisAction_siC (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (n0 : ℕ) (x : X.LocalizationAtP hX) :
    X.LocalizedGaloisAction hX de (X.LocalizedFrobeniusPow hX n0 x) = X.LocalizedFrobeniusPow hX n0 (X.LocalizedGaloisAction hX de x) := by
  have : (X.LocalizedGaloisAction hX de).comp (X.LocalizedFrobeniusPow hX n0) =
      (X.LocalizedFrobeniusPow hX n0).comp (X.LocalizedGaloisAction hX de) := by
    apply IsLocalization.ringHom_ext (X.PrimeComplP hX)
    ext a
    simp only [RingHom.comp_apply, localizedGaloisAction_alg, localizedFrobeniusPow_alg, act_si_iterate_comm X hX]
  exact congrArg (fun f => f x) this

theorem red_actC (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (x : X.LocalizationAtP hX) :
    X.LocalizationReduction hX (X.LocalizedGaloisAction hX de x) = de (X.LocalizationReduction hX x) := by
  have : (X.LocalizationReduction hX).comp (X.LocalizedGaloisAction hX de) =
      ((de : X.K ≃ₐ[X.K0] X.K) : X.K →+* X.K).comp (X.LocalizationReduction hX) := by
    apply IsLocalization.ringHom_ext (X.PrimeComplP hX)
    ext a
    simp only [RingHom.comp_apply, localizedGaloisAction_alg, localizationReduction_alg, (act_fixes_coordinate_and_commutes X hX de).2.2]
    rfl
  exact congrArg (fun f => f x) this

end FrobeniusLevelData
end Hzk
end G
end PadicSections
