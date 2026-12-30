import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Intertwiner

open Module TensorProduct nonZeroDivisors

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {C : Type*} [Monoid C] {r : C →* End R M} {r' : C →* End R N}

theorem exists_comp_eq {k : M →ₗ[R] N} (hk : ∀ c v, k (r c v) = r' c (k v)) {x : End R M}
    (hx : x ∈ Submodule.span R (Set.range r)) : ∃ y : End R N, ∀ v, k (x v) = y (k v) := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  exact ⟨a.sum fun c t => t • r' c, fun v => by simp [Finsupp.sum, hk]⟩

variable [IsDomain R]

theorem exists_eq_smul [IsReflexive R M] [IsReflexive R N] {k : M →ₗ[R] N}
    (hk : ∀ c v, k (r c v) = r' c (k v)) {π s : R} (hπ : Prime π) (hs : ¬ π ∣ s)
    (hr : ∀ f : End R M, s • f ∈ Submodule.span R (Set.range r)) (hprim : ∀ k', k ≠ π • k') {v : M} {w : N}
    (h : k v = π • w) : ∃ v', v = π • v' := by
  refine ReflexiveModule.exists_eq_smul_of_forall_dvd fun l => by_contra fun hl => ?_
  have (u : M) : ∃ n, k u = π • n := by
    obtain ⟨y, hy⟩ := exists_comp_eq hk (hr (l.smulRight u))
    exact ReflexiveModule.exists_eq_smul_of_prime hπ (hπ.not_dvd_mul hs hl) (n := y w)
      (by simpa [h, mul_smul] using hy v)
  choose k' hk' using this
  have inj := smul_right_injective N hπ.ne_zero
  exact hprim ⟨⟨k', fun _ _ => inj (by simp [← hk'])⟩,
    fun a _ => inj (by simp [← hk', smul_comm π a])⟩ (LinearMap.ext hk')

theorem one_tmul_injective [IsTorsionFree R M] :
    Function.Injective fun v : M => (1 : FractionRing R) ⊗ₜ[R] v := fun _ _ h => by
  obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := R⁰) (f := mk R (FractionRing R) M 1) h
  exact smul_right_injective M (nonZeroDivisors.coe_ne_zero s) hs

variable [IsNoetherianRing R] [Module.Finite R M]

theorem exists_one_tmul_eq (g : FractionRing R ⊗[R] M →ₗ[FractionRing R] FractionRing R ⊗[R] N) :
    ∃ (h : M →ₗ[R] N) (s : R), s ≠ 0 ∧ ∀ v, 1 ⊗ₜ h v = s • g (1 ⊗ₜ v) := by
  have := finitePresentation_of_finite R M
  obtain ⟨h, s, e⟩ := FinitePresentation.exists_lift_of_isLocalizedModule R⁰ (mk R (FractionRing R) N 1)
    (g.restrictScalars R ∘ₗ mk R (FractionRing R) M 1)
  exact ⟨h, s, nonZeroDivisors.coe_ne_zero s, LinearMap.congr_fun e⟩

theorem exists_isogeny [IsTorsionFree R M] [IsTorsionFree R N] [Module.Finite R N] {s : R} (hs : s ≠ 0)
    (hr : ∀ f : End R M, s • f ∈ Submodule.span R (Set.range r)) (hd : finrank R N = finrank R M)
    (ht : ∀ c, ∃ t, HasTrace (r c) t ∧ HasTrace (r' c) t) :
    ∃ h : M →ₗ[R] N, Function.Injective h ∧ (∀ w, ∃ (a : R) (v : M), a ≠ 0 ∧ h v = a • w) ∧
      ∀ c v, h (r c v) = r' c (h v) := by
  let L := FractionRing R
  let ρ := (End.baseChangeHom R L M).toMonoidHom.comp r
  have hρ : Submodule.span L (Set.range ρ) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨h, t, ht, e⟩ := exists_one_tmul_eq g
    have hg : LinearMap.baseChangeHom R L M M (s • h) = algebraMap R L (s * t) • g := by
      ext v
      simp [L, e, mul_smul]
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.baseChangeHom R L M M) (hr h)
    rw [hg, ← Set.range_comp] at this
    exact (Submodule.smul_mem_iff _ (by simp [L, hs, ht])).1 (Submodule.span_le_restrictScalars R L _ this)
  obtain ⟨e, he⟩ := Burnside.exists_linearEquiv_of_trace_eq ρ
    ((End.baseChangeHom R L N).toMonoidHom.comp r') hρ
    (by rw [(isBaseChange R M L).finrank_eq, (isBaseChange R N L).finrank_eq, hd])
    fun c => let ⟨_, h, h'⟩ := ht c; h'.trans h.symm
  obtain ⟨h, t, ht, hh⟩ := exists_one_tmul_eq e.toLinearMap
  refine ⟨h, fun v w hvw => ?_, fun w => ?_, fun c v => one_tmul_injective (R := R) ?_⟩
  · refine one_tmul_injective (e.injective (IsLocalizedModule.smul_injective (S := R⁰) (mk R L N 1)
      ⟨t, mem_nonZeroDivisors_of_ne_zero ht⟩ ((hh v).symm.trans (hvw ▸ hh w))))
  · obtain ⟨⟨v, a⟩, hv : (a : R) • e.symm (1 ⊗ₜ w) = (1 : L) ⊗ₜ[R] v⟩ :=
      IsLocalizedModule.surj R⁰ (mk R L M 1) (e.symm (1 ⊗ₜ w))
    refine ⟨t * a, v, mul_ne_zero ht (nonZeroDivisors.coe_ne_zero a), one_tmul_injective (R := R) ?_⟩
    beta_reduce
    rw [hh, ← hv, LinearMap.map_smul_of_tower, tmul_smul, mul_smul, LinearEquiv.coe_coe, e.apply_symm_apply]
  · beta_reduce
    rw [hh, ← LinearMap.baseChange_tmul (r' c), hh, LinearMap.map_smul_of_tower]
    exact congrArg _ (he c (1 ⊗ₜ v))

theorem exists_linearEquiv [UniqueFactorizationMonoid R] [IsReflexive R M] [IsReflexive R N]
    [Module.Finite R N] [Nontrivial M]
    (hr : ∀ a : R, ¬ IsUnit a → ∃ s, ¬ a ∣ s ∧ ∀ f : End R M, s • f ∈ Submodule.span R (Set.range r))
    (hd : finrank R N = finrank R M) (ht : ∀ c, ∃ t, HasTrace (r c) t ∧ HasTrace (r' c) t) :
    ∃ f : M ≃ₗ[R] N, ∀ c v, f (r c v) = r' c (f v) := by
  obtain ⟨s, hs, hspan⟩ := hr 0 not_isUnit_zero
  obtain ⟨h, hinj, hsurj, hh⟩ := exists_isogeny (by simpa using hs) hspan hd ht
  have := ReflexiveModule.linearMap R M N
  have h₀ := LinearMap.ne_zero_of_injective hinj
  obtain ⟨b, k, rfl, hprim⟩ := ReflexiveModule.exists_primitive (R := R) h₀
  have hk (c v) : k (r c v) = r' c (k v) :=
    smul_right_injective N (left_ne_zero_of_smul h₀) (by simpa using hh c v)
  refine ⟨.ofBijective k ⟨fun v w e => hinj (by simp [e]), fun w => ?_⟩, hk⟩
  obtain ⟨a, v, ha, hv⟩ := hsurj w
  rw [LinearMap.smul_apply, ← map_smul] at hv
  generalize b • v = v at hv
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing v with
  | h₁ => exact absurd rfl ha
  | h₂ a hu => exact ⟨(↑hu.unit⁻¹ : R) • v, by simp [hv, smul_smul]⟩
  | h₃ a π ha' hπ ih =>
    obtain ⟨s, hs, hspan⟩ := hr π hπ.not_isUnit
    rw [mul_smul] at hv
    obtain ⟨v, rfl⟩ := exists_eq_smul hk hπ hs hspan (hprim π hπ) hv
    exact ih ha' v (smul_right_injective N hπ.ne_zero (by simpa using hv))

end MainClauses.AnabelianReciprocity.Tower.Intertwiner
