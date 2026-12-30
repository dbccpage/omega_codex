import Gln.GaussianModel.Arakelov.Currents.CycleModels.Main

noncomputable section
namespace Arakelov.Current
open Filter Topology Finset GaussianVarieties Hodge Locus ComplexConjugate
open scoped ContDiff
variable [Algebra Qbar ℂ] {S : Blocks} [Nonempty S.ι] {f u : AmbientAffineSpace S → ℝ}

theorem map_gen (φ : Form S →ₐ[ℂ] Form S) {g w : AmbientAffineSpace S → ℝ} (a : φ (res (fn (f ·))) = res (fn (g ·))) (b : φ (res (theta u)) = res (theta w)) : φ (gen f u) = gen g w := by
  simp only [gen, nilpotentExp_eq theta_pow, map_mul, map_sum, map_smul, map_pow, a, b]

theorem scale_gen (t : Nice u) (z : ℂ) : Form.scale z (gen f u) = gen f (Complex.normSq z • u) := map_gen _ (res_congr (by simp [fn_apply, -Complex.coe_smul]))
  (by rw [mem_type.1 (theta_type fun _ => t.smooth), theta_smul]; simp [Complex.mul_conj, -Complex.coe_smul])

theorem sum_smul_gen {m n} {c : Fin m → ℂ} {f u : Fin m → AmbientAffineSpace S → ℝ} (k : ∀ i, Nice (u i)) (h : ∑ i, c i • gen (f i) (u i) ∈ type S n n) (t : ℝ) :
    ∑ i, c i • gen (f i) (t • u i) = (t : ℂ) ^ n • ∑ i, c i • gen (f i) (u i) := Module.eval_apply_injective ℂ <| LinearMap.ext fun ℓ => by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t : ℝ, ℓ (∑ i, c i • gen (f i) (t • u i)) = p.eval (t : ℂ) :=
    ⟨∑ i, c i • ∑ j ∈ range (Module.finrank ℂ (Ext (AmbientAffineSpace S))), (j.factorial : ℂ)⁻¹ • (.X ^ j * .C (ℓ (res (fn (f i ·) * theta (u i) ^ j)))), fun t => by
      simp [-Complex.coe_smul, gen, nilpotentExp_eq theta_pow, Polynomial.eval_finsetSum, mul_sum]; simp [-Complex.coe_smul, theta_smul, smul_pow, mul_comm ((t : ℂ) ^ _)]⟩
  obtain rfl := p.eq_of_infinite_eval_eq (.X ^ n * .C (ℓ (∑ i, c i • gen (f i) (u i)))) (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => by
    have := congrArg ℓ (mem_type.1 h (√t)); rw [← mul_pow, Complex.mul_conj, map_sum] at this
    simp only [map_smul (Form.scale _), scale_gen (k _), e] at this; simpa [mul_comm ((t : ℂ) ^ _), Polynomial.eval_finsetSum] using this)
  exact (e t).trans (by simp [mul_comm ((t : ℂ) ^ _), Polynomial.eval_finsetSum])

theorem star_theta {z} (h : ContDiffAt ℝ ∞ u (star z)) : pull star (theta u) z = -theta (u ∘ star) z := by
  have c := (starL' ℝ (A := AmbientAffineSpace S)).contDiff (n := ∞)
  rw [theta, theta, map_smul, Pi.smul_apply, Pi.smul_apply, ← d_pull (F := star) c.contDiffAt (smooth_del _ h.complex), ← smul_neg, ← d_del (h.comp (f := star) z c.contDiffAt).complex]
  refine congrArg (_ • ·) (d_congr (.of_forall fun y => ?_))
  rw [pull_apply, del, del, Ext.map_ι, show fderiv ℝ (fun x => ((u ∘ star) x : ℂ)) y = _ from (starL' ℝ).comp_right_fderiv (f := fun x => (u x : ℂ)), show fderiv ℝ star y = _ from (starL' ℝ).fderiv]
  congr 1; ext; simp

theorem flip_gen (t : Nice u) : Hodge.flip (gen f u) = gen (f ∘ star) ((-1 : ℝ) • u ∘ star) := map_gen _ ((isMap_star S).pull_res.trans (res_congr (by simp [fn_apply])))
  ((isMap_star S).pull_res.trans (res_congr fun x m => by rw [theta_smul]; simpa using star_theta (t.smooth ((isMap_star S).maps x m).1)))

theorem gen_charge (t : Nice u) : gen f u ∈ charge S 0 := res_mul_exp_theta_mem_neutralForms fun _ => t.smooth

theorem eq_zero_of_closed_type_of_volumes {J : Type} [Finite J] {n : ℕ} (F : J → AmbientAffineSpace S → AmbientAffineSpace S) (ψ : J → Form S →ₐ[ℂ] Form S) (s : J → ℝ) (r : J → ℕ+) (nice : ∀ j {u}, Nice u → Nice (u ∘ F j))
    (keeps : ∀ j, ∀ a ∈ closed S, ψ j a ∈ closed S) (gens : ∀ j {f u}, Nice u → ψ j (gen f (s j • u)) = gen (f ∘ F j) (u ∘ F j)) (ℓ : Form S →ₗ[ℂ] ℂ)
    (h : ∀ a (p : S.locus.Probe) (P : J → S.locus.Probe), ∑ k, p.c k = 0 → (∀ j k, (0, p.u k ∘ F j) ∈ S.locus.ball 1) → (∀ j v, (P j).sum v = ∑ k, p.c k * v (0, fun x => (r j : ℝ)⁻¹ * p.u k (F j x))) →
      (∀ j {v ρ} (m : S.locus.IsVolume v ρ), current m (((r j : ℝ)⁻¹ * (s j * (r j : ℝ)⁻¹) ^ n : ℂ) • ψ j a) = (P j).sum v) → ℓ a = 0) {a} (b : a ∈ closed S) (z : a ∈ type S n n) : ℓ a = 0 := by
  obtain ⟨N, l, H⟩ := ((eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace S)))).and (IsVolume.eventually_rate S.locus)).exists
  let Q (u) := (0, u) ∈ S.locus.ball (2 * N + 1)⁻¹
  obtain ⟨m, c, g, e⟩ := Submodule.mem_span_set'.1 <| mem_span (Q := fun u => Q u ∧ ∀ j, Q (u ∘ F j) ∧ Q ((r j : ℝ)⁻¹ • u ∘ F j))
    (fun u t => .and t.narrow (eventually_all.2 fun j => .and (nice j t).narrow (((nice j t).smul (r j)⁻¹).narrow (t := (2 * N + 1)⁻¹) |>.mono fun _ h => by rwa [smul_comm] at h)))
      (b.imp fun _ => .imp_left And.left) (by simpa using type_le_charge z)
  choose f u k eq using fun k => (g k).2
  simp only [← eq] at e
  have probe (c : Fin m → ℝ) {f u : Fin m → _} (s : ∀ i, Nice (f i) ∧ Nice (u i) ∧ Q (f i) ∧ Q (u i)) (b : ∑ i, (c i : ℂ) • gen (f i) (u i) ∈ closed S) : ∃ x y z,
      ∀ {v ρ} (h : S.locus.IsVolume v ρ), current h (∑ i, (c i : ℂ) • gen (f i) (u i)) =
        (⟨fun p : Fin m × range (N + 1) => c p.1 * rate N p.2, fun p => u p.1 + (p.2 : ℚ) • f p.1, x, y, z⟩ : S.locus.Probe).sum v := by
    refine ⟨fun _ => ((s _).2.1.add ((s _).1.rat _)).locus, fun p => ray_mem (s _).2.2.2 (s _).2.2.1 p.2.2, by simpa using cancels_gen l (s · |>.1) (s · |>.2.1) b, fun m => ?_⟩
    rw [Probe.sum, Fintype.sum_prod_type, Complex.ofReal_sum, map_sum]; refine sum_congr rfl fun j _ => ?_
    have b : (0, u j) ∈ S.locus.ball 1 := by simpa using ray_mem (j := 0) (s j).2.2.2 (s j).2.2.1
    rw [map_smul, current_gen m (s j).1 (s j).2.1 b, tendsto_nhds_unique (m.tendsto (ball_inner b) (s j).1.locus) (by simpa using H m _ (ball_inner b) _ (s j).2.2.1 1), ← sum_coe_sort]
    simp [mul_sum, mul_assoc, mul_comm (rate _ _ : ℂ)]
  have real (c : Fin m → ℝ) (b : ∑ i, (c i : ℂ) • gen (f i) (u i) ∈ (closed S).toSubmodule ⊓ type S n n) : ℓ (∑ i, (c i : ℂ) • gen (f i) (u i)) = 0 := by
    have eq (j) : ((r j : ℝ)⁻¹ * (s j * (r j : ℝ)⁻¹) ^ n : ℂ) • ψ j (∑ i, (c i : ℂ) • gen (f i) (u i)) = ∑ i, (c i : ℂ) • gen ((r j : ℝ)⁻¹ • f i ∘ F j) ((r j : ℝ)⁻¹ • u i ∘ F j) := by
      have := sum_smul_gen (k · |>.2.1) b.2 (s j * (r j : ℝ)⁻¹); push_cast at this ⊢
      rw [mul_smul, ← map_smul, ← this, map_sum, smul_sum]; congr! 1 with i
      rw [map_smul, mul_smul, gens j ((k i).2.1.smul _), smul_comm, gen, gen, ← map_smul res (_ : ℂ)⁻¹, ← smul_mul_assoc, ← map_smul fn]; congr 4; ext; simp
    obtain ⟨x, y, z, -⟩ := probe c (fun i => ⟨(k i).1, (k i).2.1, (k i).2.2.1.1, (k i).2.2.2.1⟩) b.1
    choose x' y' z' val using fun j => probe c (fun i => ⟨(nice j (k i).1).smul _, (nice j (k i).2.1).smul _, ((k i).2.2.1.2 j).2, ((k i).2.2.2.2 j).2⟩) (eq j ▸ Subalgebra.smul_mem _ (keeps j _ b.1) _)
    refine h _ ⟨_, _, x, y, z⟩ (fun j => ⟨_, _, x' j, y' j, z' j⟩) ?_ (fun j p => ray_mem ((k _).2.2.2.2 j).1 ((k _).2.2.1.2 j).1 p.2.2) (fun j v => sum_congr rfl fun _ _ => ?_) fun j _ _ => eq j ▸ val j
    · rw [Fintype.sum_prod_type]; simp only [← mul_sum, sum_coe_sort (range _) (rate N)]
      simp [rate, ← Polynomial.eval_finsetSum, ← map_sum, Lagrange.sum_basis (Nat.cast_injective (R := ℝ)).injOn]
    · congr 3; ext; simp [mul_add]
  have real (t : ℂ) := real (fun j => (t * c j).re) <| by
    convert Submodule.smul_mem ((closed S).toSubmodule ⊓ type S n n) (2⁻¹ : ℂ) (add_mem (a := t • a) (b := (t • a).bar) ⟨Subalgebra.smul_mem _ b t, Submodule.smul_mem _ t z⟩
      ⟨bar_closed (Subalgebra.smul_mem _ b t), bar_type (Submodule.smul_mem _ t z)⟩)
    simp only [← e, Complex.re_eq_add_conj, smul_sum, map_sum, map_smulₛₗ, bar_gen (k _).2.1, ← sum_add_distrib, map_mul]; congr! 1; module
  simpa [← e, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, mul_comm Complex.I (Complex.ofReal _)] using congr($(real 1) + Complex.I * $(real (-.I)))

end Arakelov.Current
