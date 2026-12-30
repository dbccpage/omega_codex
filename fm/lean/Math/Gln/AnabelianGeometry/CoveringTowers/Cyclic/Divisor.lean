import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Span
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Derivation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Iwasawa IsLocalRing Cyclic

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] {j : T →ₜ* T₀} {σ : T →ₜ* T}

namespace CyclicCover

variable (c : CyclicCover p r j σ) (k : ℕ)

def divisor : Iwasawa p T₀ := c.root - (1 + p * k : ℕ)

abbrev DivisorRing : Type := Iwasawa p T₀ ⧸ Ideal.span {c.divisor k}

def toDivisor : Iwasawa p T →+* c.DivisorRing k := (Ideal.Quotient.mk _).comp (map p j).toRingHom

theorem toDivisor_apply (a : Iwasawa p T) : c.toDivisor k a = Ideal.Quotient.mk _ (map p j a) := rfl

theorem mk_root : (Ideal.Quotient.mk _ c.root : c.DivisorRing k) = (1 + p * k : ℕ) :=
  (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).trans (map_natCast _ _)

theorem toDivisor_surjective : Function.Surjective (c.toDivisor k) := by
  refine Ideal.Quotient.mk_surjective.forall.2 fun b => ?_
  obtain ⟨a, rfl⟩ := c.exists_sum_root b
  refine ⟨∑ i, a i * (1 + p * k : ℕ) ^ (i : ℕ), ?_⟩
  simp only [map_sum, map_mul, map_pow, map_natCast, mk_root, toDivisor_apply]

variable [IsFree p T₀]

theorem divisor_mem : c.divisor k ∈ maximalIdeal _ :=
  mem_maximalIdeal_iff_dvd.2 ⟨-k, by simp [divisor, augmentation_of]⟩

theorem exists_derivation_divisor : ∃ d : Derivation ℤ_[p] (Iwasawa p T₀) (Iwasawa p T₀),
    d (c.divisor k) ∉ maximalIdeal _ := by
  refine ⟨derivation (c.isBasis_down.coord (.inl 0)), ?_⟩
  rw [divisor, map_sub, Derivation.map_natCast, derivation_of, IsBasis.coord_basis]
  simpa using (Group.isUnit (c.down (.inl 0))).map (of p)

theorem divisor_notMem_sq : c.divisor k ∉ maximalIdeal _ ^ 2 := fun h => by
  obtain ⟨d, hd⟩ := c.exists_derivation_divisor k
  rw [sq] at h
  refine hd (Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => ?_)
  · exact d.leibniz a b ▸ add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  · exact map_add d a b ▸ add_mem ha hb

theorem prime_divisor : Prime (c.divisor k) :=
  RegularLocal.prime_of_notMem_sq (c.divisor_mem k) (c.divisor_notMem_sq k)

instance instIsPrimeIwasawaSpanSingletonSetDivisor : (Ideal.span {c.divisor k}).IsPrime :=
  (Ideal.span_singleton_prime (c.prime_divisor k).1).2 (c.prime_divisor k)

instance instIsRegularLocalRingDivisorRing : IsRegularLocalRing (c.DivisorRing k) :=
  RegularLocal.quotient_span_singleton (c.divisor_mem k) (c.divisor_notMem_sq k)

theorem height_divisor_le : (Ideal.span {c.divisor k}).height ≤ 1 := by
  simpa using (IsCohenMacaulay.of_isRegularLocalRing _).height_sup_span_singleton_le ⊥ (c.divisor_mem k)

omit [IsFree p T₀] in
theorem charZero_of_notMem {q : Ideal (Iwasawa p T₀)} [hq : q.IsPrime] (h : (p : Iwasawa p T₀) ∉ q) :
    CharZero (Iwasawa p T₀ ⧸ q) := charZero_of_inj_zero fun n hn => by
  by_contra h0
  rw [← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ_[p] _), PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 h0), map_mul,
    Ideal.unit_mul_mem_iff_mem _ ((Units.isUnit _).map _), map_pow, map_natCast] at hn
  exact h (hq.mem_of_pow_mem _ hn)

instance instCharZeroDivisorRing : CharZero (c.DivisorRing k) := charZero_of_notMem fun h => by
  obtain ⟨d, hd⟩ := c.exists_derivation_divisor k
  obtain ⟨b, hb⟩ := (c.prime_divisor k).irreducible.dvd_symm (prime_p p T₀).irreducible
    (Ideal.mem_span_singleton.1 h)
  rw [hb, d.leibniz, d.map_natCast, smul_zero, add_zero] at hd
  exact hd (Ideal.mul_mem_right _ _ (p_mem_maximalIdeal p T₀))

theorem exists_isGoodPrime_ker_le : ∃ q, IsGoodPrime j q ∧ RingHom.ker (c.toDivisor k) ≤ q :=
  (c.exists_isGoodPrime_comap_le ((c.height_divisor_le k).trans (by norm_num))).imp fun _ h =>
    ⟨h.1, fun _ ha => h.2 (Ideal.Quotient.eq_zero_iff_mem (I := .span {c.divisor k}) |>.1 ha)⟩

theorem exists_four_le_height {I : Ideal (Iwasawa p T)} (h : ∀ q, IsGoodPrime j q → ¬ I ≤ q) :
    ∃ k, 4 ≤ (I.map (c.toDivisor k)).height := by
  have h5 := c.five_le_height h
  set I₀ := I.map (map p j)
  have h4 : 4 ≤ I₀.height := (ENat.add_le_add_iff_right ENat.one_ne_top).1 <| h5.trans <|
    (IsCohenMacaulay.of_isRegularLocalRing _).height_sup_span_singleton_le I₀ (p_mem_maximalIdeal p T₀)
  obtain ⟨k, hk⟩ := ((I₀.finite_minimalPrimes_of_isNoetherianRing).biUnion
    (t := fun q => {k | (p : Iwasawa p T₀) ∉ q ∧ c.divisor k ∈ q}) fun q hq =>
      Set.Subsingleton.finite fun a ha b hb => by
        have := hq.1.1
        have := charZero_of_notMem ha.1
        have := (Ideal.Quotient.eq.2 ha.2).symm.trans (Ideal.Quotient.eq.2 hb.2)
        rw [map_natCast, map_natCast, Nat.cast_inj] at this
        simpa [NeZero.ne p] using this).exists_notMem
  refine ⟨k, Height.le_height_iff.2 fun Q hQ hle => (ENat.add_le_add_iff_right ENat.one_ne_top).1 ?_⟩
  rw [← Height.height_comap_eq_add_one (IsSMulRegular.of_ne_zero (c.prime_divisor k).1)
    Ideal.Quotient.mk_surjective Ideal.mk_ker]
  obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le (I := I₀) (J := Q.comap (Ideal.Quotient.mk _))
    (Ideal.map_le_iff_le_comap.2 fun a ha => hle (Ideal.mem_map_of_mem (c.toDivisor k) ha))
  by_cases hp : (p : Iwasawa p T₀) ∈ q
  · exact h5.trans (Ideal.height_mono ((sup_le hq.1.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)).trans hqQ))
  · refine le_trans ?_ (Height.height_add_one_le hqQ (a := c.divisor k) (by simp) fun b hb =>
      (hq.1.1.mem_or_mem hb).resolve_left fun hd => hk (Set.mem_biUnion hq ⟨hp, hd⟩))
    gcongr
    exact h4.trans (Ideal.height_mono hq.1.2)

def cofactor : Iwasawa p T₀ := ∑ i ∈ .range p, c.root ^ i * (1 + p * k : ℕ) ^ (p - 1 - i)

omit [IsFree p T₀] in
theorem mk_cofactor :
    (Ideal.Quotient.mk _ (c.cofactor k) : c.DivisorRing k) = p * (1 + p * k : ℕ) ^ (p - 1) := by
  simp only [cofactor, map_sum, map_mul, map_pow, map_natCast, mk_root, geom_sum₂_self]

end CyclicCover

namespace Cyclic.Data

variable (D : Data p r T T₀ C) (k : ℕ)

theorem toDivisor_linearTrace {z : MonoidAlgebra (Iwasawa p T) C}
    (h : D.cover.cofactor k ∣ D.base.trace (D.linearRep z)) :
    D.cover.toDivisor k (D.linearTrace z) = Ideal.Quotient.mk _ (D.base.trace (D.linearRep z)) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨s, hs⟩ := D.cover.toDivisor_surjective k (Ideal.Quotient.mk _ b)
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hs.symm)
  obtain ⟨a, rfl⟩ := D.cover.exists_sum_root b'
  have hθ : D.cover.cofactor k * D.cover.divisor k = _ := geom_sum₂_mul _ _ p
  rw [CyclicCover.toDivisor_apply, D.map_linearTrace (a := fun i => s * (1 + p * k : ℕ) ^ (p - 1 - i) +
    (D.cover.radicand - (1 + p * k : ℕ) ^ p) * a (Fin.ofNat p i))]
  · simp only [hb, map_mul, map_add, map_sub, map_pow, map_natCast, D.cover.map_radicand,
      D.cover.mk_root, D.cover.mk_cofactor, ← hs, CyclicCover.toDivisor_apply, Nat.sub_zero]
    ring
  · rw [hb, eq_add_of_sub_eq hb', mul_add, ← mul_assoc, hθ, CyclicCover.cofactor]
    simp only [Finset.sum_range, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_add, map_sub, map_pow, map_natCast, D.cover.map_radicand,
      Fin.ofNat_val_eq_self, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

theorem exists_trace_pow [IsFree p T₀] : ∃ (z : MonoidAlgebra (Iwasawa p T) C) (l : D.cover.DivisorRing k),
    l ≠ 0 ∧ ∀ n, D.cover.toDivisor k (D.linearTrace (z ^ (n + 1))) = l ^ (n + 1) := by
  have h4 := D.base.four_le
  obtain ⟨q, hq, hle⟩ := D.cover.exists_isGoodPrime_ker_le k
  obtain ⟨s, hs, hz⟩ := D.exists_linearRep_eq hq
  obtain ⟨t, ht, ⟨F⟩⟩ := D.base.exists_frame (.span {D.cover.divisor k}) fun h => by
    have := (Ideal.height_mono h).trans (D.cover.height_divisor_le k)
    rw [D.base.isBasis.height_augmentationIdeal, Nat.card_fin, Nat.cast_le_one] at this
    omega
  obtain ⟨φ, v, hv⟩ : ∃ (φ : Module.Dual (Iwasawa p T₀) D.base.module) (v : D.base.module), φ v = t :=
    ⟨.proj ⟨0, by omega⟩ ∘ₗ F.toFree, F.ofFree 1, by simp [F.toFree_ofFree]⟩
  obtain ⟨z, hz⟩ := hz (D.cover.cofactor k • φ.smulRight v)
  have h1 (n : ℕ) : φ.smulRight v ^ (n + 1) = t ^ n • φ.smulRight v := by
    induction n with
    | zero => simp
    | succ n ih =>
      ext w
      rw [pow_succ, ih]
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul, hv]
      module
  have h2 (n : ℕ) : D.base.trace (D.linearRep (z ^ (n + 1))) =
      (D.cover.cofactor k * (map p D.j s * t)) ^ (n + 1) := by
    simp only [map_pow, hz, smul_pow, h1, map_smul, D.base.trace_smulRight, hv, smul_eq_mul]
    ring
  refine ⟨z, Ideal.Quotient.mk _ (D.cover.cofactor k * (map p D.j s * t)), ?_, fun n => ?_⟩
  · rw [map_mul, map_mul, D.cover.mk_cofactor]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne p))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))))
      (mul_ne_zero (fun h => hs (hle h)) (mt Ideal.Quotient.eq_zero_iff_mem.1 ht))
  · rw [D.toDivisor_linearTrace k (h2 n ▸ dvd_pow (dvd_mul_right _ _) n.succ_ne_zero), h2, map_pow]

end Cyclic.Data

end MainClauses.AnabelianReciprocity.Tower
