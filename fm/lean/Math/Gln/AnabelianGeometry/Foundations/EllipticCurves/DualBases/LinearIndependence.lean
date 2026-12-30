import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem eq_zero_of_int_linearIndependent {n : ℕ} {T : Type} [Fintype T] {K : Type} [Field K] [CharZero K] (v : Fin n → T → ℤ)
    (hv : LinearIndependent ℤ v) (c : Fin n → K) (hc : ∀ p, ∑ i, c i * (v i p : K) = 0) : c = 0 := by
  have hvQ : LinearIndependent ℚ (fun i p => (v i p : ℚ)) := by
    have h1 : LinearIndependent ℤ (fun i p => (v i p : ℚ)) := by
      let g : (T → ℤ) →ₗ[ℤ] (T → ℚ) := LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap T
      have hg : LinearMap.ker g = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro w hw
        funext p
        have := congrFun hw p
        simpa [g] using this
      exact hv.map' g hg
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ K, φ (c j) ≠ 0 := by
    by_contra h; push Not at h; exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ (c j)).1 h)
  have hrel : ∑ i, φ (c i) • (fun p => (v i p : ℚ)) = 0 := by
    funext p
    have := congrArg φ (hc p)
    rw [map_sum, map_zero] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : c i * (v i p : K) = ((v i p : ℚ)) • c i := by
      rw [Rat.smul_def]; push_cast; ring
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have := (Fintype.linearIndependent_iff.1 hvQ) (fun i => φ (c i)) hrel j
  exact hφ this

theorem linearIndependent_of_int_linearIndependent {K V W : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ι Q : Type} [Fintype ι] [Fintype Q] (e : Q → W) (he : LinearIndependent K e) (Φ : V →ₗ[K] (ι → W))
    (Ψ : (ι → W) →ₗ[K] V) (N : ℕ) (hN : N ≠ 0) (L : AddSubgroup V) (hL : ∀ v ∈ L, N • v = Ψ (Φ v))
    (hSa : ∀ v ∈ L, ∀ s, IsInSaturation (AddSubgroup.closure (Set.range e)) (Φ v s)) :
    ∀ (n : ℕ) (x : Fin n → V), (∀ i, x i ∈ L) → LinearIndependent ℤ x → LinearIndependent K x := by
  intro n x hx hxi
  choose Ns hNs hmem using fun (p : Fin n × ι) => hSa (x p.1) (hx p.1) p.2
  set D : ℤ := ∏ p, Ns p with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => hNs p
  have hDm : ∀ i s, D • Φ (x i) s ∈ Submodule.span ℤ (Set.range e) := by
    intro i s
    have h1 : D = (∏ p ∈ Finset.univ.erase (i, s), Ns p) * Ns (i, s) := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    rw [h1, mul_smul]
    have h2 := hmem (i, s)
    rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at h2
    exact Submodule.smul_mem _ _ h2
  choose m hm using fun i s => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hDm i s)
  have hsm : ∀ (y : V) (d : ℤ), d ≠ 0 → d • y = 0 → y = 0 := by
    intro y d hd h
    have : (d : K) • y = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
    exact (smul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)
  have hsmW : ∀ (y : ι → W) (d : ℤ), d ≠ 0 → d • y = 0 → y = 0 := by
    intro y d hd h
    have : (d : K) • y = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
    exact (smul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)
  have hinjL : ∀ y ∈ L, Φ y = 0 → y = 0 := by
    intro y hy h0
    have := hL y hy
    rw [h0, map_zero] at this
    exact hsm y N (by exact_mod_cast hN) (by rw [natCast_zsmul]; exact this)
  let v : Fin n → (ι × Q) → ℤ := fun i p => m i p.1 p.2
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hy : (∑ i, g i • x i) ∈ L := AddSubgroup.sum_mem _ fun i _ => zsmul_mem (hx i) _
    have hΦ : D • Φ (∑ i, g i • x i) = 0 := by
      funext s
      rw [map_sum, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
      simp only [map_zsmul, Pi.smul_apply]
      have e1 : ∀ i, D • g i • Φ (x i) s = g i • ∑ q, m i s q • e q := by
        intro i; rw [smul_comm, hm]
      simp only [e1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have e2 : ∀ q, ∑ i, (g i * m i s q) • e q = (∑ i, g i * m i s q) • e q := fun q => (Finset.sum_smul).symm
      simp only [e2]
      refine Finset.sum_eq_zero fun q _ => ?_
      have := congrFun hg (s, q)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.zero_apply] at this
      rw [this, zero_smul]
    have hy0 := hinjL _ hy (hsmW _ D hD0 hΦ)
    exact (Fintype.linearIndependent_iff.1 hxi) g hy0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoef : ∀ p : ι × Q, ∑ i, c i * (v i p : K) = 0 := by
    have hΦ : ∀ s, ∑ i, c i • ((D : K) • Φ (x i) s) = 0 := by
      intro s
      have := congrArg (fun y => (D : K) • Φ y s) hc
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, map_zero, Pi.zero_apply, smul_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm]
    intro p
    have hs := hΦ p.1
    have e3 : ∀ i, c i • ((D : K) • Φ (x i) p.1) = ∑ q, (c i * (m i p.1 q : K)) • e q := by
      intro i
      rw [Int.cast_smul_eq_zsmul, ← hm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Int.cast_smul_eq_zsmul K, smul_smul]
    simp only [e3] at hs
    rw [Finset.sum_comm] at hs
    simp only [← Finset.sum_smul] at hs
    have := (Fintype.linearIndependent_iff.1 he) _ hs p.2
    exact this
  have := eq_zero_of_int_linearIndependent v hv c hcoef
  exact fun i => congrFun this i
end PadicSections.G.LocalCurveModels
