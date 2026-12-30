import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.InertiaFixesUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem isAlgebraic_of_pow_eq_one₂ {M : ℕ} (hM : 0 < M) {ξ : Ω} (h : ξ ^ M = 1) : IsAlgebraic K ξ :=
  ⟨Polynomial.X ^ M - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hM 1, by simp [h]⟩

def rootOfUnityConstant (ε : ℕ+ → Ω) (hε : ∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)) (m : ℕ) : AA K Ω :=
  if h : 0 < m then (ge_root_A (K := K) h (hε ⟨m, h⟩)).choose else 1

theorem algebraMap_rootOfUnityConstant {ε : ℕ+ → Ω} (hε : ∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)) {m : ℕ} (h : 0 < m) :
    algebraMap (AA K Ω) Ω (rootOfUnityConstant (K := K) ε hε m) = ε ⟨m, h⟩ ∧ IsPrimitiveRoot (rootOfUnityConstant (K := K) ε hε m) m := by
  unfold rootOfUnityConstant; rw [dif_pos h]; exact (ge_root_A (K := K) h (hε ⟨m, h⟩)).choose_spec

theorem exists_canonical_inertia_generator {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {u : RatFunc (AA K Ω)} (hu : IsUnif (pl O hK hne) u)
    {ε : ℕ+ → Ω} (hε : ∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)) (hc : ∀ M N : ℕ+, ε (M * N) ^ (N : ℕ) = ε M) :
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧ (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν) ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc (AA K Ω)) Ω u → ν r = ε M * r := by
  have := ge_gal (K := K) (Ω := Ω)
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  have h3 : ∀ m n : ℕ, m ∈ {m : ℕ | 0 < m} → m * n ∈ {m : ℕ | 0 < m} →
      rootOfUnityConstant (K := K) ε hε (m * n) ^ n = rootOfUnityConstant ε hε m := by
    intro m n hm hmn
    have hm' : 0 < m := hm
    have hmn' : 0 < m * n := hmn
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn')
    apply (algebraMap (AA K Ω) Ω).injective
    rw [map_pow, (algebraMap_rootOfUnityConstant hε hmn').1, (algebraMap_rootOfUnityConstant hε hm').1]
    have e : (⟨m * n, hmn'⟩ : ℕ+) = ⟨m, hm'⟩ * ⟨n, hn⟩ := rfl
    rw [e]; exact hc _ _
  obtain ⟨ν0, hcl, hval⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.stab (k := AA K Ω) (F := RatFunc (AA K Ω)) Ω {m : ℕ | 0 < m}
    (rootOfUnityConstant ε hε) O (pl O hK hne) u (fun E _ _ d hd => Nat.pos_of_dvd_of_pos hd Module.finrank_pos)
    (fun m hm => (algebraMap_rootOfUnityConstant hε hm).2) h3 rfl hu
  have hI : ∀ n : ℤ, Ine K O (iota K Ω (ν0 ^ n)) := fun n =>
    ⟨ge_iota_geo _, fun z => (hcl _).1 (subset_closure (Subgroup.zpow_mem_zpowers ν0 n)) z⟩
  refine ⟨iota K Ω ν0, by simpa using hI 1, fun γ => ⟨fun hγ => ?_, fun hγ => ?_⟩, fun M r hr => ?_⟩
  · have h1 : kap γ hγ.1 ∈ closure (Subgroup.zpowers ν0 : Set (Ω ≃ₐ[RatFunc (AA K Ω)] Ω)) := (hcl _).2 hγ.2
    have h2 := image_closure_subset_closure_image (f := iota K Ω) ge_iota_cont ⟨_, h1, rfl⟩
    rw [ClosedCyclicSubgroup₂, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, ← MonoidHom.map_zpowers, Subgroup.coe_map]
    convert h2 using 1
    exact (ge_iota_kap γ hγ.1).symm
  · have hsub : (Subgroup.zpowers (iota K Ω ν0) : Set (Ω ≃ₐ[RatFunc K] Ω)) ⊆ {γ | Ine K O γ} := by
      intro g hg
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      show Ine K O (iota K Ω ν0 ^ n)
      rw [← map_zpow]; exact hI n
    rw [ClosedCyclicSubgroup₂, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hγ
    exact closure_minimal hsub (isClosed_setOf_inertia O) hγ
  · have hu0 : algebraMap (RatFunc (AA K Ω)) Ω u ≠ 0 := (map_ne_zero _).2 hu.1
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [zero_pow M.ne_zero] at hr; exact hu0 hr.symm
    have h1 := hval r M (by rw [← map_pow, hr])
    have eM : (⟨(M : ℕ), M.pos⟩ : ℕ+) = M := PNat.eq rfl
    rw [(algebraMap_rootOfUnityConstant hε M.pos).1, eM] at h1
    have hξ : (ν0 r / r) ^ (M : ℕ) = 1 := by
      rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self hu0]
    suffices hξe : ν0 r / r = ε M by
      rw [ge_iota_apply, ← hξe, div_mul_cancel₀ _ hr0]
    by_contra hne'
    have := valuation_eq_one_of_isAlgebraic₃ hK ((isAlgebraic_of_pow_eq_one₂ M.pos hξ).sub (isAlgebraic_of_pow_eq_one₂ M.pos (hε M).pow_eq_one)) (sub_ne_zero.2 hne')
    rw [this] at h1; exact lt_irrefl _ h1

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
