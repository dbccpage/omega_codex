import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Basic

noncomputable section

namespace PadicSections
namespace G
namespace MarkedPlacePrimitiveRoot

open B FrattiniFrame CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem towerGaloisGroup_t2Space (hT : twTowHyp k L A l S) : T2Space (towerGaloisGroup₂ k L A l S) := by
  have : Algebra.IsIntegral L (twT k L A l S) :=
    ⟨fun y => (IntermediateField.isIntegral_iff).2 ((hT.2.2.2.2.1.isAlgebraic (y : A)).isIntegral)⟩
  exact krullTopology_t2

theorem mod_one {N j j' q : ℕ} (hN : 2 ≤ N) (h : j * j' + (N - 1) = N * q) :
    ∃ r : ℤ, ((j : ℤ) * j' - 1 = N * r) := by
  have hd : ((N : ℤ)) ∣ ((j * j' + (N - 1) : ℕ) : ℤ) := ⟨q, by rw [h]; push_cast; ring⟩
  have e : ((j * j' + (N - 1) : ℕ) : ℤ) = (j : ℤ) * j' - 1 + N := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at hd
  obtain ⟨r, hr⟩ := (dvd_add_left (dvd_refl (N : ℤ))).1 hd
  exact ⟨r, hr⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem ex_root (hT : twTowHyp k L A l S) {b : ℕ} (hb : 1 ≤ b) (hY : HasY k L A l b S)
    {z : ℕ → k} (hz : twRoots k l z) (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (c : F) (W : towerPlace k L A l S)
    (hW : twOverSet k L S _ W.1)
    (hmk : (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers c).topologicalClosure) :
    ∃ ζ : k, IsPrimitiveRoot ζ (l ^ b) ∧ IsCanonicalGeneratorAtLevel l b ζ W (al.symm c) := by
  have hb' := CanonicalGeneratorsOverPlace.base_of hT
  have hA := hT.2.2.2.2.1
  have hl := hT.2.2.2.2.2.1
  have hT2 := towerGaloisGroup_t2Space hT
  have hc := CanonicalInertiaGenerator.twCan_cw hb' hz W
  set cw := CanonicalInertiaGenerator.cw z W with hcwdef
  have hcB : IsCanonicalGeneratorAtLevel l b (z b) W cw := CanonicalGeneratorUniqueness.isCanonicalGeneratorAtLevel_of_canonical hc b
  have hst : twStab W = zc cw := (canonical_inertia_generators k L A l S hb' z hz W).2 _ hc
  have hze := (hz b).1
  have hN2 : 2 ≤ l ^ b := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hN0 : 0 < l ^ b := by omega
  have hmem : ∀ x, x ∈ twStab W ↔ al x ∈ zc c := by
    intro x
    have h1 : al x ∈ (twStab W).map al.toMulEquiv.toMonoidHom ↔ x ∈ twStab W := by
      rw [Subgroup.mem_map_equiv]; simp
    rw [← h1, hmk]; rfl
  set ρ := al.symm c with hρdef
  have hρ : ρ ∈ twStab W := (hmem ρ).2 (by simp [ρ]; exact mem_cyclicClosure_self c)
  have hρc : ρ ∈ zc cw := by rw [← hst]; exact hρ
  have hcwρ : cw ∈ zc ρ := by
    have h1 : al cw ∈ zc c := (hmem cw).1 hcB.1
    have h2 := image_cyclicClosure (al.symm : F →* towerGaloisGroup₂ k L A l S) al.symm.continuous
      al.symm.toHomeomorph.isClosedMap c
    have h3 : cw ∈ (al.symm : F → towerGaloisGroup₂ k L A l S) '' (zc c : Set F) := ⟨al cw, h1, by simp⟩
    rw [show (al.symm : F → towerGaloisGroup₂ k L A l S) = ((al.symm : F →* towerGaloisGroup₂ k L A l S) : F → _) from rfl,
      h2] at h3
    exact h3
  obtain ⟨j', -, w', hw', e1⟩ := cover hN0 ρ hcwρ
  obtain ⟨j, -, w, hw, e2⟩ := cover hN0 cw hρc
  have hle : zc (ρ ^ (l ^ b)) ≤ zc (cw ^ (l ^ b)) := cyclicClosure_pow_le _ hρc
  have hNc : zc (cw ^ (l ^ b)) ≤ zc cw := zc_le_of_isClosed_of_mem (isClosed_zc cw) ((zc cw).pow_mem (mem_cyclicClosure_self cw) _)
  have hσ1 : ρ ^ j' = cw * w'⁻¹ := eq_mul_inv_of_mul_eq e1.symm
  have hσ1B : IsCanonicalGeneratorAtLevel l b (z b) W (ρ ^ j') :=
    CanonicalInertiaGenerators.canonicalGenerator_of_mem_coset hA hze hl.pos hcB hst ⟨w'⁻¹, (zc _).inv_mem (hle hw'), hσ1⟩
  have hcomm : Commute (cw ^ j) w :=
    CanonicalGeneratorsUnderMarking.mul_comm_of_mem_cyclicClosure ((zc cw).pow_mem (mem_cyclicClosure_self cw) j) (hNc hw)
  have e3 : ρ ^ j' = cw ^ (j * j') * w ^ j' := by rw [e2, hcomm.mul_pow, ← pow_mul]
  set u := w ^ j' * w' with hu
  have hu1 : u ∈ zc (cw ^ (l ^ b)) := (zc _).mul_mem ((zc _).pow_mem hw j') (hle hw')
  have e4 : cw ^ (j * j') = cw * u⁻¹ := by
    have : cw = cw ^ (j * j') * u := by rw [hu, ← mul_assoc, ← e3, e1]
    exact eq_mul_inv_of_mul_eq this.symm
  have hcomm2 : Commute u⁻¹ (cw ^ (l ^ b - 1)) :=
    CanonicalGeneratorsUnderMarking.mul_comm_of_mem_cyclicClosure ((zc cw).inv_mem (hNc hu1)) ((zc cw).pow_mem (mem_cyclicClosure_self cw) _)
  have e5 : cw ^ (j * j' + (l ^ b - 1)) = cw ^ (l ^ b) * u⁻¹ := by
    rw [pow_add, e4, mul_assoc, hcomm2.eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have h6 : cw ^ (j * j' + (l ^ b - 1)) ∈ zc (cw ^ (l ^ b)) := by
    rw [e5]; exact (zc _).mul_mem (mem_cyclicClosure_self _) ((zc _).inv_mem hu1)
  obtain ⟨V, -, hV⟩ := id hW
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hT.2.2.1 V
  obtain ⟨y, hy0, hy⟩ := hY W hW V hV t ht
  obtain ⟨q, hq⟩ := CanonicalInertiaGenerators.pow_dvd hA hze hl.pos hcB hst hV ht hy0 hy h6
  obtain ⟨r, hr⟩ := mod_one hN2 hq
  have hcop : j.Coprime (l ^ b) := by
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨j', -r, by push_cast at hr ⊢; linear_combination hr⟩
  set x := ρ ^ ((1 : ℤ) - j * j') with hx
  have hxN : x ∈ zc (ρ ^ (l ^ b)) := by
    have : (1 : ℤ) - j * j' = ((l ^ b : ℕ) : ℤ) * (-r) := by linear_combination -hr
    rw [hx, this, zpow_mul, zpow_natCast]
    exact (zc _).zpow_mem (mem_cyclicClosure_self _) _
  have hxs : x ∈ twStab W := CanonicalInertiaGenerators.mem_stabiliser_of_mem_cyclicClosure_pow hA hze hl.pos hcB hst (hle hxN)
  have hpow : IsCanonicalGeneratorAtLevel l b (z b ^ j) W ((ρ ^ j') ^ j) :=
    CanonicalGeneratorMarking.canonicalGenerator_pow (hze.ne_zero (by omega)) hσ1B j
  have hρe : ρ = (ρ ^ j') ^ j * x := by
    rw [hx, ← pow_mul, ← zpow_natCast, ← zpow_add]
    push_cast
    rw [show ((j' : ℤ) * j + (1 - j * j')) = 1 by ring, zpow_one]
  refine ⟨z b ^ j, hze.pow_of_coprime j hcop, ?_⟩
  rw [hρe]
  exact CanonicalGeneratorMarking.canonicalGenerator_mul (pow_ne_zero _ (hze.ne_zero (by omega))) hpow hxs
    (CanonicalInertiaGenerators.valuation_apply_div_sub_one_lt_one hA hze hl.pos hcB hst (hle hxN))

end MarkedPlacePrimitiveRoot
end G
end PadicSections

end
