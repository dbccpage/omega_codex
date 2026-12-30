import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ClosedSubgroup

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

open Topology

variable {M : Type} [Field M] [Algebra F M] [IsGalois F M] [Algebra k M] [IsScalarTower k F M]

theorem exists_stabiliser_with_prescribed_ratio_values {O : ValuationSubring M} {V : Place k F} {t : F} (hO : O.comap (algebraMap F M) = V.1)
    (ht : IsUnif V t) (N : Set ℕ) (ε : ℕ → k)
    (hN : ∀ E : IntermediateField F M, FiniteDimensional F E → IsGalois F E → ∀ d : ℕ,
      d ∣ Module.finrank F E → d ∈ N)
    (hε : ∀ m ∈ N, IsPrimitiveRoot (ε m) m) (hεc : ∀ m n : ℕ, m ∈ N → m * n ∈ N → ε (m * n) ^ n = ε m) :
    ∃ ν : M ≃ₐ[F] M, (∀ σ : M ≃ₐ[F] M, σ ∈ closure (Subgroup.zpowers ν : Set (M ≃ₐ[F] M)) ↔
      ∀ z : M, z ∈ O ↔ σ z ∈ O) ∧
    ∀ (s : M) (m : ℕ), O.valuation s ^ m = O.valuation (algebraMap F M t) →
      O.valuation (ν s / s - algebraMap k M (ε m)) < 1 := by
  classical
  have hkM : ∀ c : k, algebraMap k M c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply k F M, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c
  set vt := O.valuation (algebraMap F M t)
  have hvt1 : vt < 1 := by
    have h := ht.2.1
    rw [← hO] at h
    exact (comap_valuation_lt_one_iff₆ _ _ t).1 h
  have hvt0 : vt ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (algebraMap F M).injective).2 ht.1)
  choose sf ef hs1 hs2 he1 he2 hv hj hres hP2 hP3 hP4 using
    fun E : FiniteGaloisIntermediateField F M => stabiliser_action_finite_level (k := k) hO ht E.toIntermediateField
  have heN : ∀ E : FiniteGaloisIntermediateField F M, ef E ∈ N := fun E =>
    hN _ inferInstance inferInstance _ (he2 E)
  have hprim : ∀ E : FiniteGaloisIntermediateField F M, IsPrimitiveRoot (ε (ef E)) (ef E) := fun E =>
    hε _ (heN E)
  set C : FiniteGaloisIntermediateField F M → Set (M ≃ₐ[F] M) :=
    fun E => {ν | stabilisesValuationRing O ν ∧ actsByConstant O ν (sf E) (ε (ef E))}
  have hG : ∀ E : FiniteGaloisIntermediateField F M, ∀ ν ∈ C E, ∀ x ∈ E.toIntermediateField, ∀ m : ℕ,
      O.valuation x ^ m = vt → actsByConstant O ν x (ε m) := by
    intro E ν hν x hx m hm
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, pow_zero] at hm; exact (ne_of_lt hvt1) hm.symm
      · rw [zero_pow h0.ne'] at hm; exact hvt0 hm.symm
    obtain ⟨j, hjx⟩ := hj E x hx hx0
    set u0 := O.valuation (sf E)
    have hu00 : u0 ≠ 0 := (Valuation.ne_zero_iff _).2 (hs2 E)
    have hu01 : u0 < 1 := by
      by_contra h
      push_neg at h
      have h' := one_le_pow₀ (n := ef E) h
      rw [← hv E] at h'
      exact absurd hvt1 (not_lt.2 h')
    have hinj := zpow_right_injective₀ (lt_of_le_of_ne zero_le (Ne.symm hu00)) (ne_of_lt hu01)
    have hje : j * m = ef E := by
      apply hinj
      simp only
      rw [zpow_mul, ← hjx, zpow_natCast, hm, zpow_natCast]
      exact hv E
    have hmpos : (0 : ℤ) ≤ m := by positivity
    have hepos : (0 : ℤ) < ef E := by exact_mod_cast he1 E
    have hj0 : 0 < j := by nlinarith
    set jn := j.toNat
    have hjn : (jn : ℤ) = j := Int.toNat_of_nonneg hj0.le
    have hemj : ef E = m * jn := by
      have : ((ef E : ℕ) : ℤ) = (m : ℤ) * (jn : ℤ) := by rw [hjn, ← hje]; ring
      exact_mod_cast this
    have hmN : m ∈ N := hN _ inferInstance inferInstance m (dvd_trans (Dvd.intro jn hemj.symm) (he2 E))
    have hcomp : ε (m * jn) ^ jn = ε m := hεc m jn hmN (by rw [← hemj]; exact heN E)
    have hsj : sf E ^ jn ≠ 0 := pow_ne_zero _ (hs2 E)
    have hu : x / sf E ^ jn ∈ E.toIntermediateField := div_mem hx (pow_mem (hs1 E) _)
    have hv1 : O.valuation (x / sf E ^ jn) = 1 := by
      rw [map_div₀, map_pow, hjx, ← hjn, zpow_natCast, div_self (pow_ne_zero _ hu00)]
    obtain ⟨c, hc0, hc⟩ := hres E _ hu hv1
    have h1 := acts_unit hkM hν.1 hc0 hc
    have h2 := actsByConstant_pow hkM hν.2 jn
    have h3 := actsByConstant_mul hkM h1 h2
    rw [one_mul, div_mul_cancel₀ _ hsj, hemj, hcomp] at h3
    exact h3
  have hne : ∀ E, (C E).Nonempty := fun E => by
    obtain ⟨σ, h1, h2⟩ := hP4 E _ (hprim E).pow_eq_one
    exact ⟨σ, h1, h2⟩
  have hcl : ∀ E, IsClosed (C E) := fun E =>
    (isClosed_stabilisesValuationRing O).inter (closed_acts O (sf E) (ε (ef E)))
  have hdir : Directed (· ⊇ ·) C := fun E1 E2 => by
    refine ⟨E1 ⊔ E2, fun ν hν => ⟨hν.1, ?_⟩, fun ν hν => ⟨hν.1, ?_⟩⟩
    · exact hG _ ν hν (sf E1) (((FiniteGaloisIntermediateField.le_iff _ _).1 le_sup_left) (hs1 E1))
        (ef E1) (hv E1).symm
    · exact hG _ ν hν (sf E2) (((FiniteGaloisIntermediateField.le_iff _ _).1 le_sup_right) (hs1 E2))
        (ef E2) (hv E2).symm
  haveI : Nonempty (FiniteGaloisIntermediateField F M) := ⟨⊥⟩
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun E => (hcl E).isCompact) hcl
  have hνE : ∀ E, ν ∈ C E := Set.mem_iInter.1 hν
  have hνS : stabilisesValuationRing O ν := (hνE ⊥).1
  refine ⟨ν, fun σ => ⟨fun h => ?_, fun h => ?_⟩, fun s m hm => ?_⟩
  · have hsub : (Subgroup.zpowers ν : Set (M ≃ₐ[F] M)) ⊆ {σ | stabilisesValuationRing O σ} := by
      have : Subgroup.zpowers ν ≤ valuationRingStabiliser O := (Subgroup.zpowers_le).2 hνS
      exact this
    exact closure_minimal hsub (isClosed_stabilisesValuationRing O) h
  · rw [mem_closure_iff_nhds]
    intro U hU
    rw [← map_mul_left_nhds_one σ, Filter.mem_map,
      InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hU
    obtain ⟨L, hL⟩ := hU
    have hσ : stabilisesValuationRing O σ := h
    obtain ⟨c, hc1, hc2⟩ := hP2 L σ hσ
    have hνL := hνE L
    haveI : NeZero (ef L) := ⟨(he1 L).ne'⟩
    obtain ⟨i, -, hi⟩ := (hprim L).eq_pow_of_pow_eq_one hc1
    have hε0 : ε (ef L) ≠ 0 := (hprim L).ne_zero (he1 L).ne'
    have hc0 : c ≠ 0 := by rw [← hi]; exact pow_ne_zero _ hε0
    have hA := acts_npow hkM hνL.1 (hs2 L) hνL.2 i
    rw [hi] at hA
    have hB := actsByConstant_inv hkM hσ (hs2 L) hc0 hc2
    have hC := acts_comp hkM (stabilisesValuationRing_inv hσ) (hs2 L) hB hA
    rw [inv_mul_cancel₀ hc0] at hC
    have hνi : stabilisesValuationRing O (ν ^ i) := (valuationRingStabiliser O).pow_mem hνS i
    have hρS : stabilisesValuationRing O (σ⁻¹ * ν ^ i) := stabilisesValuationRing_mul (stabilisesValuationRing_inv hσ) hνi
    have hfix := hP3 L _ hρS hC
    have hmem : σ⁻¹ * ν ^ i ∈ L.toIntermediateField.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 hfix
    have h5 := hL hmem
    refine ⟨ν ^ i, ?_, Subgroup.npow_mem_zpowers ν i⟩
    simpa using h5
  · exact hG _ ν (hνE _) s (FiniteGaloisIntermediateField.subset_adjoin F {s} rfl) m hm

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
