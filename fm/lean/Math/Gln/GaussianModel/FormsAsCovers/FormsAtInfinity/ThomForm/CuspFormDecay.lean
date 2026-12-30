import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HermiteReduction
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CuspFormBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ResonantSeries

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open mixedEmbedding (mixedSpace)
open Grand.Cusp (height detNorm detRoot shortest)
open Capelli (Weights IsOrbit)
open Newton (heightOn Fixes dom size)
open Polar (complex congruence)
open scoped Classical MatrixGroups

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E)}
  (e : ∀ w g i k, (ι g i k).2 w = g i k) (j : GaussianInt →+* 𝓞 E) (c : ∀ w z, (mixedEmbedding E (j z)).2 w = z) {x : GA n E}

theorem isEmpty_real : IsEmpty {w : InfinitePlace E // w.IsReal} :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩

theorem Reduces.polar [NeZero n] {Γ a} {ht : Capelli.Mat n → ℝ} (h : Reduces Γ ht a) : Polar.Reduces Γ (fun g => ht fun i j => g i j) a := by
  obtain ⟨C, h⟩ := h 4
  refine ⟨2 ^ a * C, fun g => ?_⟩
  have d : detAt ((fun i j => g i j, 1, 0) : Point n) = 1 := g.2
  obtain ⟨γ, m, R, r, p, q, l⟩ := h (fun i j => g i j, 1, 0) ⟨one_ne_zero, by simp [d]⟩ (by simp only [size, d]; norm_num [yAt])
  refine ⟨γ, m, 2 * R, by linarith, fun i k => (((norm_le_pi_norm _ k).trans (norm_le_pi_norm _ i)).trans p).trans (by linarith),
    fun i k => (q i k).trans (by linarith), ?_⟩
  rw [mul_pow, mul_left_comm]; exact mul_le_mul_of_nonneg_left l (by positivity)

include e c

theorem exists_global {γ : SL(n, ℂ)} (m : γ ∈ congruence n N) : ∃ δ, (archGL (ι γ))⁻¹ * global δ ∈ principal n N E := by
  have := isEmpty_real (E := E)
  obtain ⟨A, a⟩ := m
  obtain ⟨U, u⟩ := (isUnit_iff_isUnit_det (1 + N • A)).2 (Polar.det_complex.1 (a ▸ γ.2) ▸ isUnit_one)
  let Φ : GL (Fin n) GaussianInt →* GL (Fin n) E := GeneralLinearGroup.map ((algebraMap _ E).comp j)
  have entry (U i k) : global (Φ U) i k = algebraMap E _ (j (U i k)) := rfl
  have near (v : Place E) (U : GL (Fin n) GaussianInt) (A) (u : U.1 = 1 + N • A) : Near N (comp v (global (Φ U))) := fun i k => by
    have : ((global (Φ U)).1 - 1) i k = N * algebraMap E _ (j (A i k)) := by
      rw [Matrix.sub_apply, entry, u, Matrix.add_apply, Matrix.smul_apply]; by_cases h : i = k <;> simp [one_apply, h]
    rw [comp_sub_one, this, map_mul, map_natCast, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (algebraMap_mem_integral (j (A i k)) v)
  refine ⟨Φ U, mem_principal.2 ⟨?_, fun v => ?_⟩⟩
  · rw [map_mul, map_inv, compArch_archGL, inv_mul_eq_one]
    refine Units.ext (Matrix.ext fun i k => Prod.ext (Subsingleton.elim ..) (funext fun w => ?_))
    change _ = (arch (global (Φ U) i k)).2 w
    rw [e, entry, arch_algebraMap, c, u]; exact congrFun₂ a i k
  · simp only [map_mul, map_inv, comp_archGL, inv_one, one_mul]
    refine ⟨near v U A u, by simpa only [map_inv] using near v U⁻¹ (-(U⁻¹.1 * A)) (by
      rw [smul_neg, eq_add_neg_iff_add_eq, ← mul_smul_comm, ← mul_one_add, ← u, U.inv_mul])⟩

theorem exists_fixes {φ : GA n E → ℂ} {f} (z : N ≠ 0) (left : ∀ δ g, φ (global δ * g) = φ g) (level : ∀ k ∈ principal n N E, ∀ g, φ (g * k) = φ g)
    (fin : compArch x = 1) (o : IsOrbit ι φ x f) : ∃ M ≠ 0, ∀ L, M ∣ L → ∀ γ ∈ congruence n L, Fixes γ f := by
  obtain ⟨M, ne, s⟩ := exists_principal_subset (((show Continuous fun k => x⁻¹ * k * x by fun_prop).tendsto' 1 1 (by simp)).eventually
    (eventually_principal (n := n) (E := E) z))
  refine ⟨M, ne, fun L d γ m g => ?_⟩
  by_cases h : (of g).det = 0
  · rw [f.eq_zero h, f.eq_zero (g := Newton.times g _) ((Newton.detAt_right γ (g, 0)).trans h)]
  obtain ⟨δ, k⟩ := exists_global e j c m
  have t := s (principal_le d k)
  have a := (mem_principal.1 k).1
  obtain ⟨κ, q⟩ : ∃ κ, (archGL (ι γ))⁻¹ * global δ = κ := ⟨_, rfl⟩
  rw [q] at t a
  simp only [Set.mem_ofPred_eq, map_mul, map_inv, a, fin, inv_one, one_mul, map_one] at t
  let G := GeneralLinearGroup.mkOfDetNeZero _ h
  refine (o (G * γ)).trans (.trans ?_ (o G).symm)
  rw [← left δ, ← level _ t (x * archGL (ι G⁻¹)), inv_mul_eq_iff_eq_mul.1 q, (commute_archGL a _).eq, mul_assoc x, (commute_archGL (mem_principal.1 t).1 _).eq,
    mul_assoc κ, (commute_archGL fin _).left_comm]
  simp [mul_assoc]

theorem reduces_height [NeZero n] (z : N ≠ 0) (fin : compArch x = 1) (a) : Reduces (congruence n N) (fun g => (heightOn ι x g)⁻¹ ^ (n * a)) a := by
  have := isEmpty_real (E := E)
  have pos (g) := one_pos.trans_le (Newton.one_le_heightOn ι x g)
  refine reduces_congruence z (fun g => by have := pos g; positivity) fun ξ ne M => ?_
  obtain ⟨B, B1, BM, l⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop M).and (Grand.Cusp.height_compact (isCompact_singleton (x := x))))).exists
  filter_upwards [eventually_ge_atTop ((B * B) ^ (n * a))] with C big y hy s
  grw [← big, mul_assoc n n, pow_mul (min _ _) n, ← mul_pow]
  refine pow_le_pow_left₀ (inv_pos.2 (pos _)).le ?_ _
  rcases min_choice 1 ‖(fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹‖ with m | m <;> rw [m]
  · exact (inv_le_one_of_one_le₀ (Newton.one_le_heightOn ..)).trans (by simpa using one_le_mul_of_one_le_of_one_le B1 B1)
  obtain ⟨h, q, r⟩ : ∃ h : GL (Fin n) ℂ, heightOn ι x y.1 = height (x * archGL (ι h)) ∧ h.1 = (of y.1)⁻¹ :=
    ⟨(GeneralLinearGroup.mkOfDetNeZero _ hy.2)⁻¹, by simp only [heightOn, show y.1 ∈ Newton.invertibles n from hy.2, ↓reduceDIte], by simp; rfl⟩
  have root : detRoot (archGL (ι h)) = ‖detAt y‖⁻¹ := by
    have d (w) : (ι h).1.det.2 w = h.1.det :=
      (RingHom.map_det (R := mixedSpace E) (S := ℂ) ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)) (ι h).1).trans
        (congrArg det (Matrix.ext fun i k => e w h i k))
    change detNorm (archGL (ι h)) ^ (Module.finrank ℚ E : ℝ)⁻¹ = _
    rw [Newton.detNorm_archGL, mixedEmbedding.norm_apply, Finset.prod_congr rfl fun w _ => by
      rw [mixedEmbedding.normAtPlace_apply_of_isComplex (IsTotallyComplex.isComplex w), d], Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.pow_rpow_inv_natCast (norm_nonneg _) Module.finrank_pos.ne', r]
    simp [detAt]
  have short : shortest (archGL (ι h)) ≤ ‖(fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹‖ := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    refine Grand.Cusp.shortest_le (ξ := fun i => j (ξ i)) (fun z => ne (funext fun i => ?_)) fun k => ⟨?_, fun v => ?_⟩
    · simpa [show (j (ξ i) : E) = 0 from congrFun z i] using (c ⟨w, IsTotallyComplex.isComplex w⟩ (ξ i)).symm
    · refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
      · exact isEmptyElim w
      refine le_of_eq_of_le (congrArg norm ?_) (norm_le_pi_norm ((fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹) k)
      change (arch (∑ i, algebraMap E (Adele E) (j (ξ i)) * archGL (ι h) i k)).2 w = ∑ i, (ξ i : ℂ) * (of y.1)⁻¹ i k
      simp only [map_sum, map_mul, arch_algebraMap, archGL_apply, arch_withArch, Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, c, e, r]
    · have t (i) : ev v (archGL (ι h) i k) = (1 : GL (Fin n) _) i k := congrArg (fun g : GL (Fin n) _ => g i k) (comp_archGL (v := v) (ι h))
      change ‖ev v (∑ i, algebraMap E (Adele E) (j (ξ i)) * archGL (ι h) i k)‖ ≤ 1
      simpa [t, one_apply] using algebraMap_mem_integral (j (ξ k)) v
  have d : ‖detAt y‖ ≤ B := le_trans (sub_nonneg.1 (by unfold size; ring_nf; positivity)) (s.trans BM)
  have p := Grand.Cusp.shortest_pos (archGL (ι h))
  have u := (le_max_right ..).trans (l (archGL (ι h)) x rfl)
  rw [commute_archGL fin, ← q, root, div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hy.2)] at u
  have := pos y.1
  grw [inv_le_iff_one_le_mul₀ this, u, d, short]; linarith

end FormsAsCovers.Infinity.Thom
