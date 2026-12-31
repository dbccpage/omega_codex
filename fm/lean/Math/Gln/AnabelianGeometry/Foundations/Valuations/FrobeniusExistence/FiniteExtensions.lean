import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SylowRestrictScalars
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisOpenSubgroupFixing
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

theorem inertAt_mul {K : Type} [Field K] {s : ValuationSubring (Cl K)} {a b : GK K}
    (ha : InertAt a s) (hb : InertAt b s) : InertAt (a * b) s := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [AlgEquiv.mul_apply, ha.1, hb.1]
  · rw [AlgEquiv.mul_apply]
    have hbx : b x ∈ s := (hb.1 x).mpr hx
    have : a (b x) - x = (a (b x) - b x) + (b x - x) := by ring
    rw [this]
    exact Valuation.map_add_lt _ (ha.2 _ hbx) (hb.2 x hx)

theorem algEquiv_pow_apply_eq_pow_mod {C E : Type} [Field C] [Field E] [Algebra E C] (σ : C ≃ₐ[E] C) (L : ℕ)
    (a : C) (ha : (σ ^ L) a = a) (j : ℕ) : (σ ^ j) a = (σ ^ (j % L)) a := by
  have hq : ∀ q : ℕ, (σ ^ (L * q)) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, ha, ih]
  conv_lhs => rw [← Nat.mod_add_div j L, pow_add, AlgEquiv.mul_apply, hq]

theorem exists_pow_succ_mem_of_isOpen {K : Type} [Field K] (H : Subgroup (GK K)) (hH : IsOpen (H : Set (GK K)))
    (g0 : GK K) : ∃ k : ℕ, g0 ^ (k + 1) ∈ H := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : Finite (GK K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  obtain ⟨i, j, hij, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => (QuotientGroup.mk (g0 ^ j) : GK K ⧸ H))
  have key : ∀ i j : ℕ, i < j →
      (QuotientGroup.mk (g0 ^ i) : GK K ⧸ H) = QuotientGroup.mk (g0 ^ j) → ∃ k : ℕ, g0 ^ (k + 1) ∈ H := by
    intro i j hlt he
    rw [QuotientGroup.eq] at he
    refine ⟨j - i - 1, ?_⟩
    have h1 : g0 ^ j = g0 ^ i * g0 ^ (j - i - 1 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, inv_mul_cancel_left] at he
    exact he
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm


theorem cN4Bridge_of_frob (hFr : FrobeniusExistsAtValuationRing) : InertiaTransferFiniteExt := by
  intro p l ka K _ _ _ _ _ hK hp hl hpl hN4 H hH s hs y hyH hyI hyL
  have : Fact l.Prime := ⟨hl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hch : CharP (Cl K) p := charP_closure_of_charP_base (K := K) p ka
  have hchK : CharP K p := (Algebra.charP_iff ka K p).1 inferInstance
  obtain ⟨F, hFd, hFH⟩ := exists_fixingSubgroup_eq_of_isOpen K H hH
  have hyF : y ∈ F.fixingSubgroup := by rw [hFH]; exact hyH
  obtain ⟨τ, -, hτi, hτr, hconj, hdec⟩ := hN4 F hFd l (Ne.symm hpl) s hs
  obtain ⟨w1, hw1i, -, b, hb⟩ := hconj (liftFixingSubgroupElement F y hyF)
    ((isInertiaElement_iff_inertAt_restrictScalars F _ s).mpr (by rwa [restrictScalarsGaloisHom_lift]))
    ((isProPrimeElement_restrictScalars_iff F l _).mpr (by rw [restrictScalarsGaloisHom_lift]; exact (proL_iff_isProPrimeElement l y).mp hyL))
  obtain ⟨g0, n0, hg0⟩ := hFr p ka K hK hp s hs
  obtain ⟨k, hk⟩ := exists_pow_succ_mem_of_isOpen H hH g0
  have hg : Fr p (g0 ^ (k + 1)) s (n0 * (k + 1)) := frobenius_pow_succ hg0 k
  have hgF : g0 ^ (k + 1) ∈ F.fixingSubgroup := by rw [hFH]; exact hk
  obtain ⟨w2, h2, hw2i, -, hgeq, c, -, hrel, hcyc⟩ :=
    hdec (liftFixingSubgroupElement F _ hgF) (fixesValuationSubring_iff.mpr fun a => hg.2.1 a)
  have hh2 : h2 = w2⁻¹ * liftFixingSubgroupElement F _ hgF := by rw [hgeq]; group
  have hW1 : InertAt (restrictScalarsGaloisHom F w1) s := (isInertiaElement_iff_inertAt_restrictScalars F w1 s).mp hw1i
  have hW2 : InertAt (restrictScalarsGaloisHom F w2) s := (isInertiaElement_iff_inertAt_restrictScalars F w2 s).mp hw2i
  have hT : InertAt (restrictScalarsGaloisHom F τ) s := (isInertiaElement_iff_inertAt_restrictScalars F τ s).mp hτi
  have hmod : ∀ N : ℕ, PadicInt.appr c N ≡ p ^ (n0 * (k + 1)) [MOD l ^ N] := by
    intro N
    have : NeZero (l : K) := ⟨by
      rw [Ne, CharP.cast_eq_zero_iff K p l]
      intro hdvd
      exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp hdvd)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) (l ^ N)
    have hcop : Nat.Coprime p (l ^ N) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).mpr hpl)
    have hzc : ζ ∈ kSet (K := K) p :=
      mem_kSet_of_pow_eq_one (pow_pos hl.pos N) hcop hζ.pow_eq_one
    have h1 := hcyc N ζ hζ.pow_eq_one
    have hgz : (g0 ^ (k + 1)) ζ = ζ ^ (p ^ (n0 * (k + 1))) := FrobeniusOnRoots.fr_const hp hg hzc
    have hc2 : ζ ^ (p ^ (n0 * (k + 1))) ∈ kSet (K := K) p := FrobeniusOnRoots.pow_mem hzc _
    have hw2c := inertAt_fixes_constants hp (inertAt_inv hW2) hc2
    have h3 : h2 ζ = ζ ^ (p ^ (n0 * (k + 1))) := by
      rw [hh2, AlgEquiv.mul_apply]
      have e1 : (liftFixingSubgroupElement F _ hgF) ζ = (g0 ^ (k + 1)) ζ := rfl
      rw [e1, hgz]
      have e2 : (w2⁻¹ : Cl K ≃ₐ[F] Cl K) (ζ ^ (p ^ (n0 * (k + 1)))) =
          ((restrictScalarsGaloisHom F w2)⁻¹ : GK K) (ζ ^ (p ^ (n0 * (k + 1)))) := by rw [← map_inv]; rfl
      rw [e2, hw2c]
    rw [h1] at h3
    have hfo : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨l ^ N, pow_pos hl.pos N, hζ.pow_eq_one⟩
    have h4 := hfo.pow_eq_pow_iff_modEq.mp h3
    rwa [← hζ.eq_orderOf] at h4
  have hkey : h2 * τ * h2⁻¹ = τ ^ (p ^ (n0 * (k + 1))) := by
    ext a
    obtain ⟨N1, hN1⟩ := hτr a
    obtain ⟨N2, hN2⟩ := hτr (h2.symm a)
    have hA := isProPrimeElement_up hN1 (max N1 N2) (le_max_left _ _)
    have hB := isProPrimeElement_up hN2 (max N1 N2) (le_max_right _ _)
    rw [hrel (max N1 N2) a hA hB, algEquiv_pow_apply_eq_pow_mod τ _ a hA, algEquiv_pow_apply_eq_pow_mod τ _ a hA (p ^ _),
      hmod (max N1 N2)]
  refine ⟨restrictScalarsGaloisHom F (w1⁻¹ * τ * w1), by rw [← hFH]; exact restrictScalarsGaloisHom_mem F _, ?_, ?_, ?_,
    restrictScalarsGaloisHom F (w1⁻¹ * h2 * w1), by rw [← hFH]; exact restrictScalarsGaloisHom_mem F _, n0 * (k + 1), ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv]
    exact inertAt_mul (inertAt_mul (inertAt_inv hW1) hT) hW1
  · rw [proL_iff_isProPrimeElement, ← isProPrimeElement_restrictScalars_iff]
    have := isProPrimeElement_conj hτr w1⁻¹
    rwa [inv_inv] at this
  · have hx := mem_closure_zpowers_of_isPadicPow l _ _ ((isProPrimeElement_restrictScalars_iff F l τ).mp hτr) b (isPadicPow_restrictScalars F l _ _ b hb)
    set W := restrictScalarsGaloisHom F w1
    have hcont : Continuous fun z : GK K => W⁻¹ * z * W :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h1 := mem_closure_image hcont.continuousAt hx
    have hy : W⁻¹ * restrictScalarsGaloisHom F (w1 * liftFixingSubgroupElement F y hyF * w1⁻¹) * W = y := by
      rw [map_mul, map_mul, map_inv, restrictScalarsGaloisHom_lift]
      show W⁻¹ * (W * y * W⁻¹) * W = y
      group
    rw [hy] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine Subgroup.mem_zpowers_iff.mpr ⟨j, ?_⟩
    rw [map_mul, map_mul, map_inv]
    have := conj_zpow (a := W⁻¹) (b := restrictScalarsGaloisHom F τ) (i := j)
    rw [inv_inv] at this
    exact this
  · rw [map_mul, map_mul, map_inv, hh2, map_mul, map_inv, restrictScalarsGaloisHom_lift]
    exact frobenius_mul_inertAt (inert_mul_fr (inertAt_inv hW1)
      (inert_mul_fr (inertAt_inv hW2) hg)) hW1
  · have hF' : (w1⁻¹ * h2 * w1) * (w1⁻¹ * τ * w1) * (w1⁻¹ * h2 * w1)⁻¹ =
        (w1⁻¹ * τ * w1) ^ (p ^ (n0 * (k + 1))) := by
      rw [show (w1⁻¹ * h2 * w1) * (w1⁻¹ * τ * w1) * (w1⁻¹ * h2 * w1)⁻¹ =
        w1⁻¹ * (h2 * τ * h2⁻¹) * w1 by group, hkey]
      have := conj_pow (a := w1⁻¹) (b := τ) (i := p ^ (n0 * (k + 1)))
      rw [inv_inv] at this
      exact this.symm
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hF']

end G
end PadicSections

end
