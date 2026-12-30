import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.SheetExtension
open scoped TensorProduct

variable {B R : Type} [CommRing B] [CommRing R]

theorem colon_map {f : B →+* R} (hf : f.Flat) (I : Ideal B) {k : ℕ} (b : Fin k → B) {y : R}
    (h : ∀ i, f (b i) * y ∈ I.map f) : ∃ J : Ideal B, (∀ x ∈ J, ∀ i, b i * x ∈ I) ∧ y ∈ J.map f := by
  let _ := f.toAlgebra
  have : Module.Flat B R := hf
  have z (I : Ideal B) (y : R) : y ∈ I.map f ↔ y ⊗ₜ[B] (1 : B ⧸ I) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).injective]; rfl
  let g : B →ₗ[B] (Fin k → B ⧸ I) := LinearMap.pi fun i => LinearMap.toSpanSingleton B (B ⧸ I) (b i • 1)
  have inj := Module.Flat.lTensor_preserves_injective_linearMap (M := R) _
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ g le_rfl le_rfl))
  refine ⟨LinearMap.ker g, fun x e i => ?_, (z _ _).2 (inj ?_)⟩
  · have := congrFun (LinearMap.mem_ker.1 e) i
    change Ideal.Quotient.mk I (x * (b i * 1)) = 0 at this
    rwa [Ideal.Quotient.eq_zero_iff_mem, mul_one, mul_comm] at this
  · rw [map_zero]
    apply (TensorProduct.piRight B B R fun _ : Fin k => B ⧸ I).injective
    refine funext fun i => ?_
    rw [map_zero, Pi.zero_apply]
    change y ⊗ₜ[B] ((1 : B) • b i • (1 : B ⧸ I)) = 0
    rw [one_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ← z]
    exact h i

theorem exists_sat_map [IsNoetherianRing B] [IsNoetherianRing R] {f : B →+* R} (hf : f.Flat) (T K : Ideal R) (𝔟 : Ideal B)
    (hK : ∀ M : ℕ, ∃ I : Ideal B, T ⊔ K ^ M = I.map f) (m : ℕ) :
    ∃ Q : Ideal B, Q.map f ≤ (⨆ N : ℕ, T.colon ((𝔟.map f) ^ N : Ideal R)) ⊔ K ^ m ∧
      (⨆ N : ℕ, T.colon ((𝔟.map f) ^ N : Ideal R)) ≤ Q.map f := by
  set β := 𝔟.map f
  have mono : Monotone fun N : ℕ => T.colon (β ^ N : Ideal R) := fun a b h x hx =>
    Submodule.mem_colon.2 fun q hq => Submodule.mem_colon.1 hx q (Ideal.pow_le_pow_right h hq)
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R) ⟨_, mono⟩
  have top : (⨆ N : ℕ, T.colon (β ^ N : Ideal R)) = T.colon (β ^ N : Ideal R) :=
    le_antisymm (iSup_le fun i => (le_total i N).elim (fun l => mono l) fun l => (hN i l).ge) (le_iSup (fun N : ℕ => T.colon (β ^ N : Ideal R)) N)
  rw [top]
  obtain ⟨k, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((IsNoetherian.noetherian (𝔟 ^ N)) : (𝔟 ^ N).FG)
  have gen : β ^ N = Ideal.span (Set.range fun i => f (b i)) := by
    rw [← Ideal.map_pow, ← hb, Ideal.submodule_span_eq, Ideal.map_span, ← Set.range_comp]; rfl
  have mem (U : Ideal R) (x : R) : x ∈ U.colon (β ^ N : Ideal R) ↔ ∀ i, f (b i) * x ∈ U := by
    rw [gen, Submodule.mem_colon]
    refine ⟨fun h i => by simpa [mul_comm] using h _ (Ideal.subset_span ⟨i, rfl⟩), fun h q hq => ?_⟩
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨i, rfl⟩ := hq; simpa [mul_comm] using h i
    | zero => simp
    | add a c _ _ ha hc => rw [smul_eq_mul, mul_add]; exact add_mem ha hc
    | smul r a _ ha => rw [smul_eq_mul, smul_eq_mul, mul_left_comm]; exact U.mul_mem_left r ha
  let ψ : R →ₗ[R] (Fin k → R ⧸ T) := LinearMap.pi fun i => (Submodule.mkQ T).comp (LinearMap.mulLeft R (f (b i)))
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul K (LinearMap.range ψ)
  obtain ⟨I, hI⟩ := hK (m + c)
  let Q : Ideal B := ⨅ i, Submodule.colon I ((Ideal.span {b i} : Ideal B) : Set B)
  refine ⟨Q, ?_, fun x hx => ?_⟩
  · refine Ideal.map_le_iff_le_comap.2 fun q hq => ?_
    have hm (i) : f (b i) * f q ∈ T ⊔ K ^ (m + c) := by
      rw [hI, ← map_mul]
      exact Ideal.mem_map_of_mem f (by
        simpa [mul_comm] using Submodule.mem_colon.1 ((Submodule.mem_iInf _).1 hq i) (b i) (Ideal.mem_span_singleton_self _))
    have hψ : ψ (f q) ∈ K ^ (m + c) • (⊤ : Submodule R (Fin k → R ⧸ T)) := by
      rw [pi_eq_sum_univ' (ψ (f q))]
      refine sum_mem fun i _ => ?_
      obtain ⟨t, ht, a, ha, e⟩ := Submodule.mem_sup.1 (hm i)
      have : ψ (f q) i = a • (1 : R ⧸ T) := by
        change Ideal.Quotient.mk T (f (b i) * f q) = Ideal.Quotient.mk T (a * 1)
        rw [mul_one, ← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ht, zero_add]
      rw [this, smul_assoc, one_smul]
      exact Submodule.smul_mem_smul ha trivial
    have h' : ψ (f q) ∈ K ^ m • LinearMap.range ψ := by
      have : ψ (f q) ∈ K ^ (m + c) • ⊤ ⊓ LinearMap.range ψ := ⟨hψ, LinearMap.mem_range_self ψ _⟩
      rw [hc (m + c) (Nat.le_add_left c m), Nat.add_sub_cancel] at this
      exact (smul_mono_right _ inf_le_right : _ ≤ K ^ m • LinearMap.range ψ) this
    rw [← Submodule.map_top, ← Submodule.map_smul''] at h'
    obtain ⟨y, hy, e⟩ := h'
    rw [Ideal.smul_top_eq_map] at hy
    refine Ideal.mem_comap.2 (Submodule.mem_sup.2 ⟨f q - y, (mem T _).2 fun i => ?_, y, by simpa using hy, sub_add_cancel _ _⟩)
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [mul_sub, map_sub, sub_eq_zero]
    exact (congrFun e i).symm
  · obtain ⟨J, hJ, xJ⟩ := colon_map hf I b fun i => hI ▸ Ideal.mem_sup_left ((mem T x).1 hx i)
    refine Ideal.map_mono (fun q hq => (Submodule.mem_iInf _).2 fun i => Submodule.mem_colon.2 fun r hr => ?_) xJ
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [smul_eq_mul, mul_left_comm, mul_comm q]
    exact I.mul_mem_left _ (hJ q hq i)

end ArtinAllFieldsProofs.SheetExtension
