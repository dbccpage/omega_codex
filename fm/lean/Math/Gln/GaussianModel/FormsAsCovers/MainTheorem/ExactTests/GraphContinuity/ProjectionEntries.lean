import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ThomTranslation

namespace FormsAsCovers.Near.Copy
open FormsAsCovers.Summit.Exact.Steady (rays)

section
open Filter Finset Infinity Matrix
open Polar (pol)
open Newton (βC)
open scoped ComplexConjugate

theorem Sample.has_rays {G P T : Type} [Grand.Limit.Divisors P] {k : ℕ} {S : Sample G P T} {A B : T → Matrix (Fin k) (Fin k) ℂ} [NeZero k] {x : T → Point k} {ρ L : ℝ} {N₀ N : ℕ}
    (polar : Polarises k 2 ρ L N₀) (big : N₀ ≤ N) (mem : ∀ t, x t ∈ leafPatch k 2 ρ) (has : ∀ {H f}, LeafDominates N (leafPatch k 2 ρ) H f → S.Has (f <| x ·))
    (det : ∀ t, 2⁻¹ ≤ ‖detAt (x t)‖) (a : S.Entries A) (b : S.Entries B) (e : ∀ t, B t * A t = 1) (s) : S.Has fun t => rays (Polar.move (A t) 1 (x t)) s := by
  have smooth (f : _ → ℂ) (s : ContDiff ℝ 2 f) {C} := complex_of (f := fun t => f (coords (x t))) (C := C)
    (has ((polar.smooth _ (Complex.reCLM.contDiff.comp s)).choose_spec.2 N big)) (has ((polar.smooth _ (Complex.imCLM.contDiff.comp s)).choose_spec.2 N big))
  have g : S.Entries fun t => of (x t).1 := fun i j =>
    smooth (·.1 i j) (by fun_prop) fun t => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (x t).1 i)).trans (mem t).2.1.1
  have pos t := len_pos_iff.2 (mem t).1.p_ne
  have one t : len (direction (x t).2.1) = 1 := (len_real_smul (inv_pos.2 (pos t)) _).trans (inv_mul_cancel₀ (pos t).ne')
  have right : S.Ray fun t => direction (x t).2.1 := ⟨fun i j => by
    have e t : direction (x t).2.1 i * conj (direction (x t).2.1 j) = (coords (x t)).2.1 i j := by simp [direction, coords]; ring
    exact complex_congr (smooth (·.2.1 i j) (by fun_prop) (C := 1 * 1) fun t => by
      rw [← e, ← one t]; exact norm_mul_le_of_le (entry_le_len ..) ((Complex.norm_conj _).trans_le (entry_le_len ..))) e,
    by simp [one], slow_of (pol fun _ => 1) (by simp [one])⟩
  replace right := right.mulVec a b e
  obtain ⟨m, v, hm, ray, ev⟩ := exists_ray polar big mem has
  have left := ray.mulVec (A := fun t => ((of (x t).1)⁻¹ * B t)ᵀ) (B := fun t => (A t * of (x t).1)ᵀ) (fun i j => (g.inv det).mul b j i) (fun i j => a.mul g j i) fun t => by
    rw [← transpose_mul, mul_assoc, ← mul_assoc (B t), e, one_mul, nonsing_inv_mul _ (norm_pos_iff.1 ((det t).trans_lt' (by simp))).isUnit, transpose_one]
  have ep t : (Polar.move (A t) 1 (x t)).2.1 = len (x t).2.1 • A t *ᵥ direction (x t).2.1 := by rw [← mulVec_smul, direction, smul_inv_smul₀ (pos t).ne']; rfl
  have eβ t : (βC · (Polar.move (A t) 1 (x t))) = (m t).exp • ((of (x t).1)⁻¹ * B t)ᵀ *ᵥ v t := by
    rw [← mulVec_smul, ← ev, mulVec_transpose]; simp [Newton.βC_apply, Polar.move, Matrix.mul_inv_rev, inv_eq_left_inv (e t)]
  obtain ⟨y, ey⟩ : ∃ y : T → Point k, ∀ t, Polar.move (A t) 1 (x t) = y t := ⟨_, fun _ => rfl⟩
  simp only [ey] at ep eβ ⊢
  have dp : S.Herm fun t => direction (y t).2.1 := by simpa only [ep, direction_smul (pos _)] using right.direction
  have dβ : S.Herm fun t => direction (βC · (y t)) := by simpa only [eβ, direction_smul (Real.exp_pos _)] using left.direction
  obtain ⟨_ | _, _ | _, i, j⟩ := s
  exacts [(dβ i j).2.1, (dβ i j).1.1, (dp i j).2.1, (dp i j).1.1]

end

open Grand Filter Topology NumberField Infinity Real
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor)
open FormsAsCovers.Tube (view)
open Polar (pol)
open scoped Matrix Matrix.Norms.Operator
variable {n k : ℕ} (K : Patch.Complexify n k) {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] (pr : P → Pair n)

def HasRays (N : ℕ) (ε : ℝ) : Prop :=
  ∀ s h, ∃ u, IsDivisor u ∧ ∀ p b x, Sees K N pr ε h p b x → u p = (pr p).chain.z * rays (Polar.move (.of (toComplex K h.1.1.1)) 1 x) s

theorem exists_rays [NeZero k] {i : 𝓞 (Fld n)} (hi : i * i = -1) (rot : K.rot = Graph.GraphBandOrders.acting n i) (U : Tests.Flat.IsUnits fun p => (pr p).chain) :
    ∃ N₀, ∃ ε > 0, ∀ N > N₀, HasRays K pr N ε := by
  obtain ⟨ρ, L, N₀, polar⟩ := exists_polarises k 2
  obtain ⟨A, -, comp⟩ := Patch.exists_comparable K
  obtain ⟨ε, pε, patch⟩ := (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually (Patch.eventually_leafPatch (k := k) polar.pos)).exists_gt
  obtain ⟨j, V⟩ := (Many.isUnits U).exists
  refine ⟨N₀, ε, pε, fun N big s h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have ez {j} (q : Many n P j) : (view (q.pair pr).chain 1).z = (pr q.2).chain.z := Tube.view_z.trans (Chain.smul_z ..)
  let T := {t : _ × _ × _ × _ // Sees K N pr ε t.1 t.2.1 t.2.2.1 t.2.2.2}
  let S : Sample (Unimodular n) P T := ⟨fun p => (pr p).chain.z, (2 * ·.size), (·.1.1), (·.1.2.1), fun h => by linarith [h.one_le], fun _ => Chain.z_nonneg _,
    (convex_z U).isDivisor, fun t => t.2.patch.1.z_pos.trans_eq (ez _)⟩
  have mem (t : T) := patch _ ((comp t.2.label).2.1 ε t.2.patch) (t.2.label.tame t.2.patch.1)
  obtain ⟨B, pB, bound⟩ := (toComplex K).toContinuousLinearMap.bound
  have entries {g : Unimodular n → Matrix _ _ ℝ} (le : ∀ h, ‖g h‖ ≤ h.size) : S.Entries fun t => .of (toComplex K (g t.1.1)) := fun a b => by
    have up h : ‖toComplex K (g h) a b‖ ≤ B * (2 * h.size) := ((norm_le_pi_norm _ b).trans (norm_le_pi_norm (toComplex K (g h)) a)).trans
      ((bound _).trans (by gcongr; linarith [le h, h.one_le]))
    have x : S.Slow ((fun h => (toComplex K (g h) a b).re) ∘ S.h) := S.slow_of (pol fun R => B * R) fun _ => (Complex.abs_re_le_norm _).trans (up _)
    have y : S.Slow ((fun h => (toComplex K (g h) a b).im) ∘ S.h) := S.slow_of (pol fun R => B * R) fun _ => (Complex.abs_im_le_norm _).trans (up _)
    exact ⟨⟨x.has, x⟩, y.has, y⟩
  have has := S.has_rays polar big.le (fun t => (mem t).1) (fun dom => by
    obtain ⟨_, a, x⟩ := (Patch.HasUnits.mk V.1 V.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K dom.1
    obtain ⟨_, b, y⟩ := (Patch.HasUnits.mk V.1 V.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K dom.2
    obtain ⟨M, pM, d⟩ := ((eventually_ge_atTop 0).and (eventually_domLE ((a.isDivisor.sub b.isDivisor).const_mul 2⁻¹))).exists
    refine S.has_of (pol fun R => M * R ^ j) fun h => ⟨_, (Many.domLE d h).mono (by have := h.one_le; dsimp only [S]; gcongr; linarith), ?_⟩
    rintro t rfl
    dsimp only [S]
    rw [x (t.1.1, t.1.2.1) _ (mem t).1 ⟨_, t.2.patch.1, t.2.label, t.2.cells⟩, y (t.1.1, t.1.2.1) _ (mem t).1 ⟨_, t.2.patch.1, t.2.label, t.2.cells⟩, ez (j := j) (t.1.1, t.1.2.1)]; ring)
    (fun t => (mem t).2.trans' (by norm_num)) (entries (g := (·.1.1.1.1)) fun _ => le_max_left ..) (entries (g := (·.1.1.1⁻¹.1)) fun _ => le_max_right ..)
    (fun t => Matrix.ext_of_mulVec_single fun _ => by
      rw [← Matrix.mulVec_mulVec, toComplex_mulVec K (commute_frame K hi rot t.1.1.1.2), toComplex_mulVec K (commute_frame K hi rot t.1.1.1.2).units_inv_right,
        K.e.symm_apply_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.one_mulVec, K.e.apply_symm_apply]) s
  obtain ⟨u, ⟨-, H, -, d⟩, e⟩ := (Eventually.exists has).choose_spec h
  exact ⟨u, ⟨H, d⟩, fun p b x sees => e ⟨(h, p, b, x), sees⟩ rfl⟩

theorem eventually_rays [NeZero k] {i : 𝓞 (Fld n)} (hi : i * i = -1) (rot : K.rot = Graph.GraphBandOrders.acting n i) (U : Tests.Flat.IsUnits fun p => (pr p).chain) :
    ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, HasRays K pr N ε :=
  let ⟨N₀, _, p, k⟩ := exists_rays K pr hi rot U
  (eventually_gt_atTop N₀).mono fun N big => Eventually.mono (Ioc_mem_nhdsGT p) fun _ le s h => (k N big s h).imp fun _ => .imp_right fun e p b x sees => e p b x ⟨sees.1.mono le.2, sees.2, sees.3⟩

end FormsAsCovers.Near.Copy
