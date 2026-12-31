import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderSplitting
open Matrix

theorem fg_core {R Ω Γ : Type} [CommRing R] [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [Group Γ] {N : ℕ}
    (ρ : Γ →* Matrix (Fin N) (Fin N) Ω) (T : Γ → R) (inj : Function.Injective (algebraMap R Ω))
    (spans : Submodule.span Ω (Set.range ρ) = ⊤) (trace : ∀ g, (ρ g).trace = algebraMap R Ω (T g))
    (A : Type) [CommRing A] [IsNoetherianRing A] [Algebra A R] (I : Ideal R)
    (hT : ∀ k : ℕ, (Submodule.span A (Set.range fun g => Ideal.Quotient.mk (I ^ k) (T g))).FG)
    {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {k : ℕ}
    (hM : ∀ a ∈ I ^ k, ∀ m : M, a • m = 0) {b : Γ → M}
    (hb : ∀ z : Γ →₀ R, (z.sum fun g c => c • ρ g) = 0 → (z.sum fun g c => c • b g) = 0) :
    (Submodule.span A (Set.range b)).FG := by
  classical
  obtain ⟨fs, hfs⟩ : ∃ fs : Finset Γ, Submodule.span Ω (ρ '' fs) = ⊤ := by
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_linearIndependent Ω (Set.range ρ)
    have hw : w.Finite := LinearIndependent.setFinite hw3
    choose f hf using hw1
    refine ⟨hw.toFinset.attach.image fun x => f (hw.mem_toFinset.1 x.2), ?_⟩
    rw [← spans, ← hw2]
    congr 1; ext y; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [hf]; exact hw.mem_toFinset.1 hx,
      fun hy => ⟨_, ⟨y, hw.mem_toFinset.2 hy, rfl⟩, hf _⟩⟩
  let ψ : (Γ →₀ R) →ₗ[R] (fs → R) := Finsupp.linearCombination R fun g c => T (g * c.1)
  let φ : (Γ →₀ R) →ₗ[R] Matrix (Fin N) (Fin N) Ω := Finsupp.linearCombination R fun g => ρ g
  let β : (Γ →₀ R) →ₗ[R] M := Finsupp.linearCombination R b
  have htr (z : Γ →₀ R) (c : fs) : (φ z * ρ c).trace = algebraMap R Ω (ψ z c) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_mul]
    | single g r =>
      simp only [φ, ψ, Finsupp.linearCombination_single, Pi.smul_apply]
      rw [smul_mul_assoc, trace_smul, ← map_mul, trace, smul_eq_mul, map_mul, Algebra.smul_def]
  have hker (z : Γ →₀ R) (hz : ψ z = 0) : β z = 0 := by
    refine hb z (ext_iff_trace_mul_right.2 fun y => ?_)
    rw [zero_mul, trace_zero]
    have hy : y ∈ Submodule.span Ω (ρ '' fs) := by rw [hfs]; trivial
    change (φ z * y).trace = 0
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [htr z ⟨g, hg⟩, hz]; simp
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, hx, hy]
    | smul a x _ hx => simp [hx]
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range ψ)
  set m := k + c with hm
  let q : (fs → R) →ₗ[R] (fs → R ⧸ I ^ m) :=
    LinearMap.pi fun i => (I ^ m).mkQ ∘ₗ LinearMap.proj i
  have hker' (z : Γ →₀ R) (hz : q (ψ z) = 0) : β z = 0 := by
    have h1 : ψ z ∈ I ^ m • (⊤ : Submodule R (fs → R)) ⊓ LinearMap.range ψ := by
      refine ⟨?_, LinearMap.mem_range_self ψ z⟩
      rw [← Finset.univ_sum_single (ψ z)]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : ψ z i ∈ I ^ m := Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hz i)
      rw [show Pi.single i (ψ z i) = ψ z i • (Pi.single i (1 : R) : fs → R) by
        ext l; simp [Pi.single_apply]]
      exact Submodule.smul_mem_smul hi trivial
    rw [hc m (by omega)] at h1
    have h2 : ψ z ∈ I ^ (m - c) • LinearMap.range ψ := Submodule.smul_mono le_rfl inf_le_right h1
    rw [show m - c = k by omega, LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
    obtain ⟨w, hw, hwz⟩ := h2
    have h3 : β (z - w) = 0 := hker _ (by rw [map_sub, hwz, sub_self])
    rw [map_sub, sub_eq_zero] at h3
    rw [h3]
    refine Submodule.smul_induction_on (p := fun w => β w = 0) hw (fun a ha v _ => ?_) fun x y hx hy => ?_
    · rw [map_smul]; exact hM a ha _
    · rw [map_add, hx, hy, add_zero]
  let P : Submodule A (Γ →₀ R) := Submodule.span A (Set.range fun g => Finsupp.single g 1)
  let f : P →ₗ[A] (fs → R ⧸ I ^ m) := ((q ∘ₗ ψ).restrictScalars A).comp P.subtype
  let g : P →ₗ[A] M := (β.restrictScalars A).comp P.subtype
  have hfg : (LinearMap.range f).FG := by
    refine Submodule.FG.of_le (T := Submodule.pi Set.univ fun _ : fs =>
      Submodule.span A (Set.range fun g => Ideal.Quotient.mk (I ^ m) (T g))) ?_ ?_
    · exact Submodule.fg_pi fun _ => hT m
    · rintro _ ⟨⟨z, hz⟩, rfl⟩ i -
      change q (ψ z) i ∈ _
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ, rfl⟩ := hx
        exact Submodule.subset_span ⟨γ * i.1, by simp [q, ψ]⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | smul a x _ hx =>
        rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
        exact Submodule.smul_mem _ a hx
  have hle : LinearMap.ker f ≤ LinearMap.ker g := fun z hz => hker' z.1 hz
  have : Module.Finite A (P ⧸ LinearMap.ker f) :=
    have : Module.Finite A (LinearMap.range f) := Module.Finite.iff_fg.2 hfg
    Module.Finite.equiv f.quotKerEquivRange.symm
  have hg : (LinearMap.range g).FG := by
    rw [← Submodule.range_liftQ (LinearMap.ker f) g hle]
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  have : LinearMap.range g = Submodule.span A (Set.range b) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    congr 2; funext γ; simp [β]
  rwa [this] at hg

end ArtinAllFieldsProofs.MatrixOrderSplitting
