import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.AffineCharts

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Fn
open Complex (I normSq)
open scoped ContDiff ComplexConjugate

variable {d k : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Z : Sheet k A} {i j : Fin k}

theorem FlatAt.neg {x : Point k} {f : Point k → ℝ} : FlatAt x f → FlatAt x fun y => -f y
  | ⟨_, _, j⟩ => ⟨_, _, ((Jet.const (-1)).mul j).congr (by simp) rfl (fun _ _ => rfl) (by simp)⟩

theorem phase_invariant_of {E : Type} {F : (Fin k → Fin k → ℂ) → (Fin k → Fin k → ℂ) → E}
    (h : ∀ c : ℂ, normSq c = 1 → ∀ g u, F g (fun a b => c * u a b) = F g u) : IsUnitScalingInvariant fun x => F x.1 fun a b => x.2.1 a * x.2.2 b :=
  fun c d e x => Eq.trans (by simp only [rescale, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm c d]) (h (c * d) (by rw [← Complex.sq_norm, e]; simp) _ _)

namespace Sheet.Affine

variable (X : Z.Affine i j)

def region : Region A :=
  have l {p} (h : (2 * X.χ - 1).clampUnitInterval p ≠ 0) : 0 < X.χ p := by have := (ramp_nonneg_le_one_spec _ p).2.2.1 h; simp at this; linarith
  ⟨(2 * X.χ - 1).clampUnitInterval, X.ga i j, X.gb i j, X.s, fun p => (ramp_nonneg_le_one_spec _ p).1, fun p => (ramp_nonneg_le_one_spec _ p).2.1,
    fun h => ⟨Z.pos (X.mem (l h)).1, X.s_eq (l h) ▸ Complex.normSq_pos.2 (X.mem (l h)).2⟩,
    X.log.imp fun _ e => ⟨e.1, fun p h => X.s_eq (l h) ▸ e.2 p (l h)⟩⟩

theorem half_lt {p} (h : X.region.cut p ≠ 0) : 1 < 2 * X.χ p := by simpa using (ramp_nonneg_le_one_spec _ p).2.2.1 h

theorem pos {p} (h : X.region.cut p ≠ 0) : 0 < X.χ p := by linarith [X.half_lt h]

theorem flat' {h : Point k → ℝ} (ph : IsUnitScalingInvariant h) (fl : ∀ x : Point k, x.2.1 i * x.2.2 j ≠ 0 → detAt x ≠ 0 → FlatAt x h) {f : Fn A}
    (e : ∀ p, X.region.cut p ≠ 0 → f p = h (Z.pt p)) : X.region.Flat f := by
  intro δ pδ
  have key {h : Point k → ℝ} (ph : IsUnitScalingInvariant h) (fl : ∀ x : Point k, x.2.1 i * x.2.2 j ≠ 0 → detAt x ≠ 0 → FlatAt x h) {f : Fn A}
      (e : ∀ p, X.region.cut p ≠ 0 → f p = h (Z.pt p)) : NefOn A (X.region.above δ) (kl f) := by
    obtain ⟨H, cH, flat⟩ := Z.flat
    refine fun y n u pos sub => nonneg_of_small (m := deg (kl u * cl H * y)) fun ε pε => ?_
    suffices PosOn (deg ∘ₗ LinearMap.mulRight ℝ ((ε • cl H + kl f) * y) ∘ₗ kl (A := A)) (X.region.above δ) by
      simpa [add_mul, mul_add, mul_assoc, add_comm] using this u pos sub
    let T := Option (Fin 4 × Fin k × Fin k)
    let point (v : T → ℝ) : Point k := (fun a b => v (some (0, a, b)) + v (some (1, a, b)) * I,
      fun a => v (some (2, a, j)) + v (some (3, a, j)) * I, fun b => √(v none) * (v (some (2, i, b)) + v (some (3, i, b)) * I))
    have cont : Continuous point := by fun_prop
    let Y : T → Fn A := fun t => t.elim X.s fun t => ![X.ga, X.gb, X.ra, X.rb] t.1 t.2.1 t.2.2
    have norm {p} (l : 0 < X.χ p) : ∃ c d : ℂ, ‖c * d‖ = 1 ∧ rescale c d (Z.pt p) = point (Y · p) ∧ c * (Z.pt p).2.1 i = 1 := by
      obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (X.mem l).2
      refine ⟨((Z.pt p).2.1 i)⁻¹, ‖Z.u i j p‖ / (Z.pt p).2.2 j, by simp [Sheet.u, a, b], ?_, inv_mul_cancel₀ a⟩
      change _ = (fun a b => (X.ga a b p : ℂ) + X.gb a b p * I, fun a => (X.ra a j p : ℂ) + X.rb a j p * I,
        fun b => (√(X.s p) : ℂ) * (X.ra i b p + X.rb i b p * I))
      simp only [X.g_eq l, X.r_eq l, X.s_eq l, Complex.re_add_im, ← Complex.norm_def, rescale]
      generalize ‖Z.u i j p‖ = r
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext _ <;> simp only [Pi.smul_apply, smul_eq_mul, Sheet.u] <;> field_simp
    refine posOn_of_local Y fun c mc => ?_
    obtain ⟨c₁, c₂, c₃⟩ : (point c).2.1 i = 1 ∧ δ ≤ ‖(point c).2.1 i * (point c).2.2 j‖ ^ 2 ∧ 2⁻¹ ≤ ‖detAt (point c)‖ := by
      refine closure_minimal (t := point ⁻¹' {x | x.2.1 i = 1 ∧ δ ≤ ‖x.2.1 i * x.2.2 j‖ ^ 2 ∧ 2⁻¹ ≤ ‖detAt x‖}) ?_
        (.preimage cont ((isClosed_eq (by fun_prop) (by fun_prop)).and ((isClosed_le (by fun_prop) (by fun_prop)).and
          (isClosed_le continuous_const isQuat_det.1.continuous.norm)))) mc
      rintro _ ⟨p, m, rfl⟩
      have l := X.pos m.1
      obtain ⟨c, d, o, e, one⟩ := norm l
      rw [mem_preimage, ← e]
      refine ⟨one, ?_, Z.label (X.mem l).1⟩
      change δ ≤ ‖c * _ * (d * _)‖ ^ 2
      rw [mul_mul_mul_comm, norm_mul, o, one_mul, Complex.sq_norm]
      exact m.2.trans (X.s_eq l).le
    have ne : (point c).2.1 i * (point c).2.2 j ≠ 0 := fun z => pδ.not_ge (by simpa only [z, norm_zero, zero_pow two_ne_zero] using c₂)
    obtain ⟨N, hN, J, _, χ, cover, conv⟩ := flat _ h (Function.ne_iff.2 ⟨i, left_ne_zero_of_mul ne⟩)
      (Function.ne_iff.2 ⟨j, right_ne_zero_of_mul ne⟩) ph (fl _ ne (norm_pos_iff.1 (by linarith))) ε pε
    obtain ⟨r, pr, near⟩ := Metric.mem_nhds_iff.1 (cont.continuousAt.preimage_mem_nhds hN)
    refine ⟨r, pr, fun u pos sub => posOn_of_cover .univ χ (S := {p ∈ X.region.above δ | ∀ t, |Y t p - c t| < r})
      (fun t _ u pos sub => ?_) u pos fun p ne => ⟨sub p ne, by simpa using cover p (X.mem (X.pos (sub p ne).1.1)).1⟩⟩
    obtain ⟨v, cv, ev⟩ := conv t
    have := nefOn_of_nef (S := univ) (.cons cv .one) y n u pos fun _ _ => trivial
    rw [mul_one, kl_mul_cl cv.isDivisor ((cH.isDivisor.const_mul ε).add f.divisor) fun p _ ne => ?_, cl_add, cl_mul ε, mul_assoc] at this
    · exact this
    obtain ⟨⟨m, close⟩, b⟩ := sub p ne
    have l := X.pos m.1
    obtain ⟨c, d, o, eq, -⟩ := norm l
    rw [e p m.1, ev p (X.mem l).1 ⟨c, d, o, eq ▸ near ((dist_pi_lt_iff pr).2 close)⟩ b]
  have two {y} (n : Nef y) (u : Fn A) (sub : ∀ p, u p ≠ 0 → p ∈ X.region.above δ) : deg (kl u.pos * kl f * y) = 0 := by
    have s (p : P) (ne : u.pos p ≠ 0) := sub p fun z => ne (by simp [z])
    refine le_antisymm ?_ (key ph fl e y n _ (by simp) s)
    simpa using key (h := (-h ·)) (f := -f) (fun c d o x => congrArg _ (ph c d o x)) (fun x a b => (fl x a b).neg) (by simpa) y n _ (by simp) s
  intro y u sub
  refine eq_zero_of_nef deg (fun y n => ?_) y
  rw [show u = u.pos - (-u).pos from Fn.ext (by simp), map_sub, sub_mul, sub_mul, map_sub, two n u sub, two n (-u) (by simpa), sub_self]

theorem flat {h : Point k → ℝ} (ph : IsUnitScalingInvariant h) (fl : ∀ x : Point k, x.2.1 i * x.2.2 j ≠ 0 → detAt x ≠ 0 → FlatAt x h) {f : Fn A}
    (e : ∀ p, 0 < X.χ p → f p = h (Z.pt p)) : X.region.Flat f := X.flat' ph fl fun p m => e p (X.pos m)

variable {X} {f : Fn A}

theorem flat_ratio (c : ℂ) (a b) (m : ℕ) (e : ∀ p, 0 < X.χ p → f p = ((c * (Z.u a b p / Z.u i j p)) ^ m).re) : X.region.Flat f :=
  X.flat (phase_invariant_of (F := fun _ u => ((c * u a b / u i j) ^ m).re) fun e o _ _ => by
      rw [mul_left_comm, mul_div_mul_left _ _ (by rintro rfl; simp at o)])
    (fun _ ne _ => (isQuat_entry i j).flat_ratio ((isQuat_entry a b).smul c) ne m) (by simpa only [mul_div_assoc, Sheet.u] using e)

theorem flat_product (c c' : ℂ) (a b a' b') (e : ∀ p, 0 < X.χ p → f p = 2 * ((c * (Z.pt p).1 a b).re * (c' * (Z.pt p).1 a' b').re) -
    (c * (Z.u a b p / Z.u i j p) * conj (c' * (Z.u a' b' p / Z.u i j p))).re * X.s p) : X.region.Flat f := by
  refine X.flat (phase_invariant_of (F := fun g u => 2 * ((c * g a b).re * (c' * g a' b').re) - (c * u a b * conj (c' * u a' b')).re) fun e o _ u => ?_)
    (fun x _ _ => ((isQuat_entry a b).smul c).flat_product ((isQuat_entry a' b').smul c') x) fun p l => ?_
  · have := Complex.mul_conj e
    rw [o, Complex.ofReal_one] at this
    congr 2; simp only [map_mul]; linear_combination c * u a b * conj c' * conj (u a' b') * this
  · have := (X.mem l).2
    have : conj (Z.u i j p) ≠ 0 := by simpa
    rw [e p l, ← Complex.re_mul_ofReal _ (X.s p), X.s_eq l, ← Complex.mul_conj]
    change _ = _ - (c * Z.u a b p * conj (c' * Z.u a' b' p)).re
    congr 2; simp only [map_mul, map_div₀]; field_simp

theorem flat_axial (c : ℂ) (a b) (F : ℝ → ℝ → ℝ) (h : ∀ {w σ : Point k → ℂ}, IsQuat w σ → ∀ x, FlatAt x fun y => F (w y).re (normSq (σ y)))
    (e : ∀ p, 0 < X.χ p → f p = F (c * (Z.pt p).1 a b).re (normSq (c * Z.u a b p))) : X.region.Flat f :=
  X.flat (phase_invariant_of (F := fun g u => F (c * g a b).re (normSq (c * u a b))) fun e o _ _ => by simp [o])
    (fun x _ _ => h ((isQuat_entry a b).smul c) x) e

theorem flat_entry (a b) : X.region.Flat (X.ga a b) ∧ X.region.Flat (X.gb a b) :=
  ⟨flat_axial 1 a b (fun a _ => a) (fun q x => q.flat_harmonic x _ List.mem_cons_self) fun p l => by simp [X.g_eq l],
    flat_axial (-I) a b (fun a _ => a) (fun q x => q.flat_harmonic x _ List.mem_cons_self) fun p l => by simp [X.g_eq l]⟩

variable (X) in
theorem harmonic : X.region.Harmonic := by
  have cube {w σ : Point k → ℂ} (q : IsQuat w σ) (x) := q.flat_harmonic x (fun a s => a * (2 * (a * a) - 3 * s)) (by simp)
  simp only [Region.Harmonic, List.forall_mem_cons]
  refine ⟨(flat_entry i j).1, (flat_entry i j).2, flat_product 2⁻¹ (-I) i j i j ?_, flat_product 1 1 i j i j ?_, flat_product I I i j i j ?_,
    flat_axial 1 i j (fun a s => a * (2 * (a * a) - 3 * s)) cube ?_, flat_axial (-I) i j (fun a s => a * (2 * (a * a) - 3 * s)) cube ?_,
    flat_axial 1 i j (fun a s => 8 * (a * (a * (a * a - 3 * s))) + 3 * (s * s))
      (fun q x => q.flat_harmonic x (fun a s => 8 * (a * (a * (a * a - 3 * s))) + 3 * (s * s)) (by simp)) ?_, by simp⟩ <;>
  intro p l <;> simp [region, X.g_eq l, X.s_eq l, X.mem l]
  ring

end Sheet.Affine

end FormsAsCovers.Infinity.Patch
