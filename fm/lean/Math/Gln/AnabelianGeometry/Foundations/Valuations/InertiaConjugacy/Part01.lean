import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.PermutationAction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup

namespace PadicSections
namespace G

theorem inertiaConjugacy_lemma1 {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime]
    (hG : WildInertiaNormalSubgroup p ka E A) (hC : InertiaCommutatorIsWild p ka E A) (hD : FiniteLevelInertiaDetection p ka E A r)
    (hWd : WildInertiaIsProP p ka E A) : WildConjugacyToKummerPowerOnFinsets p ka E A r := by
  classical
  intro hS hrp W hW τ t s ζ hI hR hK x hx hxR b hb S
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have hr : r.Prime := Fact.out
  obtain ⟨w1, wmul, winv, wconj⟩ := hG hS W hW
  obtain ⟨T, M, hT0, hM, hTs, hdet⟩ :=
    hD hS hrp W hW τ t s ζ hI hK (S.image Prod.fst) (S.sup Prod.snd)
  obtain ⟨y, hy⟩ : ∃ y : GaloisClosureAutGroup E A, y = τ ^ PadicInt.appr b M := ⟨_, rfl⟩
  have hIy : IsInertiaElement y W := hy ▸ (ClosureInertiaSubgroup W).pow_mem hI _
  have hIyi : IsInertiaElement y⁻¹ W := isInertiaElement_inv hIy
  have hyR : IsProPrimeElement r y := by
    have := isProPrimeElement_zpow hR (PadicInt.appr b M : ℤ)
    rw [zpow_natCast] at this
    rw [hy]; exact this
  have hζ : τ (ζ M) = ζ M := inert_fix_root hI (pow_ne_zero _ hr.ne_zero)
    (valuation_natCast_prime_pow_eq_one W hr hrp M) ((hK.2.2 M).2.1.pow_eq_one)
  have hys : y (s M) = ζ M ^ PadicInt.appr b M * s M := by
    rw [hy]; exact closureAut_pow_apply_eigenvector hζ (hK.2.2 M).2.2 _
  have hIg : IsInertiaElement (y⁻¹ * x) W := (ClosureInertiaSubgroup W).mul_mem hIyi hx
  have hgs : (y⁻¹ * x) (s M) = s M := by
    show y.symm (x (s M)) = s M
    rw [hb M, ← hys]; exact y.symm_apply_apply _
  obtain ⟨k1, hk1⟩ := exists_pow_fixes_finset_of_isProPrimeElement T hxR
  obtain ⟨k2, hk2⟩ := exists_pow_fixes_finset_of_isProPrimeElement T hyR
  have hyiR : IsProPrimeElement r y⁻¹ := by simpa using isProPrimeElement_zpow hyR (-1)
  obtain ⟨k3, hk3⟩ := exists_pow_fixes_finset_of_isProPrimeElement T hyiR
  obtain ⟨q, hq, hqe⟩ := exists_mul_pow_eq_pow_mul_pow_mul_of_commutator (fun g => IsInertiaElement g W) (IsWildInertiaElement W)
    (fun g h hg hh => (ClosureInertiaSubgroup W).mul_mem hg hh) (fun g hg => isInertiaElement_inv hg)
    wmul w1 wconj (hC hS W hW) hIyi hx (r ^ max k1 k3)
  have hpow : ∃ (k : ℕ) (u : GaloisClosureAutGroup E A), IsWildInertiaElement W u ∧
      ∀ a ∈ T, ((y⁻¹ * x) ^ (r ^ k)) a = u a := by
    refine ⟨max k1 k3, q, hq, fun a ha => ?_⟩
    have hqa := hTs q a ha
    rw [hqe, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      isProPrimeElement_up (hk1 _ hqa) _ (le_max_left _ _), isProPrimeElement_up (hk3 _ hqa) _ (le_max_right _ _)]
  obtain ⟨u1, hu1, hgu1⟩ := hdet _ hIg hgs hpow
  let Pw : Subgroup (GaloisClosureAutGroup E A) :=
    { carrier := {u | IsWildInertiaElement W u}
      one_mem' := w1
      mul_mem' := fun ha hb => wmul _ _ ha hb
      inv_mem' := fun ha => winv _ ha }
  have hP : ∀ z ∈ Pw.map (PermHomOfStableFinset T hTs), ∃ m : ℕ, z ^ (p ^ m) = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨m, hm⟩ := exists_pow_fixes_finset_of_isProPrimeElement T (hWd hS W hW u hu)
    exact ⟨m, by rw [← map_pow]; exact permHomOfStableFinset_one hm⟩
  have hyN : ∀ z ∈ Pw.map (PermHomOfStableFinset T hTs), (PermHomOfStableFinset T hTs) y * z * ((PermHomOfStableFinset T hTs) y)⁻¹ ∈ Pw.map (PermHomOfStableFinset T hTs) ∧ ((PermHomOfStableFinset T hTs) y)⁻¹ * z * (PermHomOfStableFinset T hTs) y ∈ Pw.map (PermHomOfStableFinset T hTs) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨y * u * y⁻¹, wconj _ _ hIy hu, by simp⟩, ⟨y⁻¹ * u * y⁻¹⁻¹, wconj _ _ hIyi hu, by simp⟩⟩
  have hxy : (PermHomOfStableFinset T hTs) x * ((PermHomOfStableFinset T hTs) y)⁻¹ ∈ Pw.map (PermHomOfStableFinset T hTs) := by
    have e : (PermHomOfStableFinset T hTs) x * ((PermHomOfStableFinset T hTs) y)⁻¹ = (PermHomOfStableFinset T hTs) y * (PermHomOfStableFinset T hTs) u1 * ((PermHomOfStableFinset T hTs) y)⁻¹ := by
      rw [← permHomOfStableFinset_eq hgu1, map_mul, map_inv]; group
    rw [e]; exact (hyN _ ⟨u1, hu1, rfl⟩).1
  obtain ⟨_, ⟨u, hu, rfl⟩, hzx⟩ := sylow_exists_conj_eq_of_normalized_pGroup (Γ := Equiv.Perm T) (fun h => hrp h.symm)
    (Pw.map (PermHomOfStableFinset T hTs)) hP ((PermHomOfStableFinset T hTs) x) ((PermHomOfStableFinset T hTs) y) hyN (a := k1) (b := k2) (by rw [← map_pow]; exact permHomOfStableFinset_one hk1) (by rw [← map_pow]; exact permHomOfStableFinset_one hk2) hxy
  have e : (PermHomOfStableFinset T hTs) (x * u) = (PermHomOfStableFinset T hTs) (u * y) := by rw [map_mul, map_mul, ← hzx]; group
  have key := permHomOfStableFinset_app e
  refine ⟨u, hu, ?_⟩
  intro i hi hfix
  have haT : i.1 ∈ T := hT0 (Finset.mem_image_of_mem _ hi)
  have hNM : i.2 ≤ M := (Finset.le_sup (f := Prod.snd) hi).trans hM
  have k0 := key _ haT
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hy] at k0
  rw [k0]
  congr 1
  obtain ⟨d, hd⟩ := PadicInt.dvd_appr_sub_appr b i.2 M hNM
  have hmono := PadicInt.appr_mono b hNM
  have e2 : PadicInt.appr b M = PadicInt.appr b i.2 + r ^ i.2 * d := by omega
  rw [e2, closureAut_pow_add_mul_apply_of_period hfix]

end G
end PadicSections
