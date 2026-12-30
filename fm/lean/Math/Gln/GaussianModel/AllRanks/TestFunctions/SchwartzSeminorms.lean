import Mathlib

noncomputable section

namespace Grand.Schwartz

open scoped SchwartzMap ContDiff FourierTransform

variable {V W E F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l j : ℕ} {M : ℝ} {f : 𝓢(V, E)}

def size (k : ℕ) (f : 𝓢(V, E)) : ℝ := ⨆ p : Fin (k + 1) × V, (1 + ‖p.2‖) ^ k * ‖iteratedFDeriv ℝ p.1 f p.2‖

theorem size_le_iff : size k f ≤ M ↔ ∀ j ≤ k, ∀ u, (1 + ‖u‖) ^ k * ‖iteratedFDeriv ℝ j f u‖ ≤ M :=
  (ciSup_le_iff ⟨_, Set.forall_mem_range.2 fun p : Fin (k + 1) × V => f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, k)) le_rfl p.1.is_le p.2⟩).trans
    ⟨fun h j l u => h (⟨j, by omega⟩, u), fun h p => h _ p.1.is_le _⟩

theorem le_size (f : 𝓢(V, E)) (h : j ≤ k) (u) : (1 + ‖u‖) ^ k * ‖iteratedFDeriv ℝ j f u‖ ≤ size k f := size_le_iff.1 le_rfl j h u
theorem apply_le_size (f : 𝓢(V, E)) (k u) : (1 + ‖u‖) ^ k * ‖f u‖ ≤ size k f := by simpa using le_size f k.zero_le u
theorem size_nonneg (k) (f : 𝓢(V, E)) : 0 ≤ size k f := le_trans (by positivity) (apply_le_size f k 0)

theorem size_mono (f : 𝓢(V, E)) (h : k ≤ l) : size k f ≤ size l f :=
  size_le_iff.2 fun j a u => le_trans (by gcongr; simp) (le_size f (a.trans h) u)

theorem size_add_le (k) (f g : 𝓢(V, E)) : size k (f + g) ≤ size k f + size k g := size_le_iff.2 fun j a u => by
  rw [show ⇑(f + g) = ⇑f + ⇑g from rfl, iteratedFDeriv_add_apply (f.smooth j).contDiffAt (g.smooth j).contDiffAt]
  grw [norm_add_le, mul_add, le_size f a, le_size g a]

theorem size_smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (k) (c : 𝕜) (f : 𝓢(V, E)) : size k (c • f) = ‖c‖ * size k f := by
  rw [size, size, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine iSup_congr fun p => ?_
  rw [show ⇑(c • f) = c • ⇑f from rfl, iteratedFDeriv_const_smul_apply (f.smooth p.1.1).contDiffAt, norm_smul, mul_left_comm]

@[simp] theorem size_zero (k) : size k (0 : 𝓢(V, E)) = 0 := by simpa using size_smul k (0 : ℝ) (0 : 𝓢(V, E))
@[simp] theorem size_neg (k) (f : 𝓢(V, E)) : size k (-f) = size k f := by simpa using size_smul k (-1 : ℝ) f

theorem size_sum_le {α : Type*} (k) (s : Finset α) (f : α → 𝓢(V, E)) : size k (∑ a ∈ s, f a) ≤ ∑ a ∈ s, size k (f a) :=
  Finset.le_sum_of_subadditive _ (size_zero k).le (size_add_le k) s f

theorem seminorm_le_size (f : 𝓢(V, E)) (a : l ≤ k) (b : j ≤ k) : SchwartzMap.seminorm ℝ l j f ≤ size k f :=
  f.seminorm_le_bound ℝ l j (size_nonneg ..) fun u => le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (by simp) l).trans (pow_le_pow_right₀ (a := 1 + ‖u‖) (by simp) a)) (norm_nonneg _)) (le_size f b u)

theorem exists_le_size (q : Seminorm ℝ 𝓢(V, E)) (c : Continuous q) : ∃ l, ∃ C > 0, ∀ f, q f ≤ C * size l f := by
  obtain ⟨s, C, n, h⟩ := q.bound_of_continuous (schwartz_withSeminorms ℝ V E) c
  refine ⟨s.sup fun p => p.1 + p.2, C, by positivity, fun f => (h f).trans (mul_le_mul_of_nonneg_left ?_ C.2)⟩
  refine Seminorm.finset_sup_apply_le (size_nonneg ..) fun p m => ?_
  have := s.le_sup (f := fun p => p.1 + p.2) m
  exact seminorm_le_size f (by omega) (by omega)

theorem exists_size_le (T : 𝓢(V, E) →L[ℝ] 𝓢(W, F)) (k : ℕ) : ∃ l, ∃ C > 0, ∀ f, size k (T f) ≤ C * size l f := by
  obtain ⟨l, C, p, h⟩ := exists_le_size (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ W F)).comp T.toLinearMap)
    (((schwartz_withSeminorms ℝ W F).finset_sups.continuous_seminorm (Finset.Iic (k, k))).comp T.continuous)
  refine ⟨l, 2 ^ k * C, by positivity, fun f => size_le_iff.2 fun j a u => ?_⟩
  rw [mul_assoc]
  exact ((T f).one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, k)) le_rfl a u).trans (mul_le_mul_of_nonneg_left (h f) (by positivity))

theorem exists_norm_le (T : 𝓢(V, E) →L[ℝ] F) : ∃ l, ∃ C > 0, ∀ f, ‖T f‖ ≤ C * size l f :=
  exists_le_size ((normSeminorm ℝ F).comp T.toLinearMap) T.continuous.norm

theorem size_le_sup (k) (f : 𝓢(V, E)) : size k f ≤ 2 ^ k * (Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ V E) f :=
  size_le_iff.2 fun _ a => f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, k)) le_rfl a

structure Bound (k : ℕ) (w : V → ℝ) (g : V → E) : Prop where
  smooth : ContDiff ℝ ∞ g
  le : ∀ j ≤ k, ∀ u, ‖iteratedFDeriv ℝ j g u‖ ≤ w u

def Decays (k : ℕ) (M : ℝ) (g : V → E) : Prop := Bound k (fun u => M / (1 + ‖u‖) ^ k) g

theorem decays_iff : Decays k M f ↔ size k f ≤ M := by
  rw [size_le_iff]
  exact ⟨fun h j a u => (le_div_iff₀' (by positivity)).1 (h.le j a u), fun h => ⟨f.smooth ⊤, fun j a u => (le_div_iff₀' (by positivity)).2 (h j a u)⟩⟩

theorem decays (f : 𝓢(V, E)) (k) : Decays k (size k f) f := decays_iff.2 le_rfl

variable {g : V → E} {w w' : V → ℝ} {A B : ℝ}

def ofDecays (g : V → E) (h : ∀ k, ∃ M, Decays k M g) : 𝓢(V, E) := ⟨g, (h 0).choose_spec.smooth, fun k j => (h (k + j)).imp fun M b u =>
  le_trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (by simp) k).trans (pow_le_pow_right₀ (a := 1 + ‖u‖) (by simp) (k.le_add_right j)))
    (norm_nonneg _)) ((le_div_iff₀' (by positivity)).1 (b.le j (by omega) u))⟩

@[simp] theorem coe_ofDecays (h) : ⇑(ofDecays g h) = g := rfl

namespace Bound

theorem norm_le (b : Bound k w g) (u) : ‖g u‖ ≤ w u := by simpa using b.le 0 k.zero_le u
theorem nonneg (b : Bound k w g) (u) : 0 ≤ w u := (norm_nonneg _).trans (b.norm_le u)
theorem mono (b : Bound k w g) (h : ∀ u, w u ≤ w' u) : Bound k w' g := ⟨b.smooth, fun j a u => (b.le j a u).trans (h u)⟩
theorem of_le (b : Bound l w g) (h : k ≤ l) : Bound k w g := ⟨b.smooth, fun j a => b.le j (a.trans h)⟩
theorem decays (b : Bound k w g) (h : ∀ u, (1 + ‖u‖) ^ k * w u ≤ M) : Decays k M g := b.mono fun u => (le_div_iff₀' (by positivity)).2 (h u)

theorem decays_on (b : Bound k w g) (p : 0 ≤ M) (h : ∀ u ∈ tsupport g, (1 + ‖u‖) ^ k * w u ≤ M) : Decays k M g := ⟨b.smooth, fun j a u => by
  by_cases m : u ∈ tsupport g
  · exact (b.le j a u).trans ((le_div_iff₀' (by positivity)).2 (h u m))
  · rw [Function.notMem_support.1 fun n => m (support_iteratedFDeriv_subset j n), norm_zero]; positivity⟩

theorem const (k) (c : E) : Bound k (fun _ : V => ‖c‖) fun _ => c := ⟨contDiff_const, fun j _ u => by
  obtain rfl | n := eq_or_ne j 0
  · simp
  · simp [iteratedFDeriv_const_of_ne n]⟩

theorem add {g' : V → E} (b : Bound k w g) (c : Bound k w' g') : Bound k (fun u => w u + w' u) fun u => g u + g' u := ⟨b.smooth.add c.smooth, fun j a u => by
  rw [← Pi.add_def, iteratedFDeriv_add_apply (contDiff_infty.1 b.smooth j).contDiffAt (contDiff_infty.1 c.smooth j).contDiffAt]
  exact norm_add_le_of_le (b.le j a u) (c.le j a u)⟩

theorem map (b : Bound k w g) (L : E →L[ℝ] F) : Bound k (fun u => ‖L‖ * w u) fun u => L (g u) := ⟨L.contDiff.comp b.smooth, fun j a u =>
  (L.norm_iteratedFDeriv_comp_left (contDiff_infty.1 b.smooth j).contDiffAt le_rfl).trans (by grw [b.le j a u])⟩

theorem shift (b : Bound k w g) (a : V) : Bound k (fun u => w (u + a)) fun u => g (u + a) :=
  ⟨b.smooth.comp (by fun_prop), fun j l u => by rw [iteratedFDeriv_comp_add_right]; exact b.le j l _⟩

theorem comp (b : Bound k w g) (L : W →L[ℝ] V) (o : 1 ≤ B) (h : ‖L‖ ≤ B) : Bound k (fun u => B ^ k * w (L u)) fun u => g (L u) :=
  ⟨b.smooth.comp L.contDiff, fun j a u => by
    rw [← Function.comp_def g L, L.iteratedFDeriv_comp_right (contDiff_infty.1 b.smooth j) u le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
    rw [mul_comm, Fin.prod_const]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h j).trans (pow_le_pow_right₀ o a)) (b.le j a _) (norm_nonneg _) (by positivity)⟩

theorem scale (b : Bound k w g) {c : ℝ} (o : 1 ≤ B) (h : |c| ≤ B) : Bound k (fun u => B ^ k * w (c • u)) fun u => g (c • u) :=
  b.comp (.lsmul ℝ ℝ c) o ((ContinuousLinearMap.opNorm_lsmul_apply_le c).trans h)

variable {𝕜 : Type} [RCLike 𝕜]

theorem smul [NormedSpace 𝕜 E] {c : V → 𝕜} (a : Bound k w c) (b : Bound k w' g) : Bound k (fun u => 2 ^ k * w u * w' u) fun u => c u • g u :=
  ⟨a.smooth.smul b.smooth, fun j l u => by
    have := a.nonneg u
    have := b.nonneg u
    refine (norm_iteratedFDeriv_smul_le (contDiff_infty.1 a.smooth j) (contDiff_infty.1 b.smooth j) u le_rfl).trans ?_
    trans ∑ i ∈ Finset.range (j + 1), j.choose i * w u * w' u
    · gcongr with i m
      exacts [a.le i (by simp at m; omega) u, b.le _ (by omega) u]
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; gcongr; simp⟩

theorem prod {α : Type*} (s : Finset α) {c : α → V → 𝕜} {w : α → V → ℝ} (b : ∀ a, Bound k (w a) (c a)) :
    Bound k (fun u => ∏ a ∈ s, 2 ^ k * w a u) fun u => ∏ a ∈ s, c a u := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (V := V) k (1 : 𝕜)
  | cons a s n h => simpa only [Finset.prod_cons, smul_eq_mul] using (b a).smul h

theorem char (k) (L : V →L[ℝ] ℝ) (o : 1 ≤ B) (h : ‖L‖ ≤ B) : Bound k (fun _ => (7 * B) ^ k) fun u => (𝐞 (L u) : ℂ) := by
  have d (j : ℕ) : iteratedDeriv j (fun t : ℝ => (𝐞 t : ℂ)) = fun t => (2 * Real.pi * Complex.I) ^ j * 𝐞 t := by
    induction j with
    | zero => simp
    | succ j h => ext t; rw [iteratedDeriv_succ, h, ((Real.hasDerivAt_fourierChar t).const_mul _).deriv]; ring
  have b : Bound k (fun _ => 7 ^ k) fun t : ℝ => (𝐞 t : ℂ) := ⟨((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp, fun j a t => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, d, norm_mul, Circle.norm_coe, mul_one, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_d2]) j).trans (pow_le_pow_right₀ (by simp) a)⟩
  exact (b.comp L o h).mono fun _ => by rw [mul_pow, mul_comm]

end Bound

namespace Decays

theorem nonneg' (d : Decays k M g) : 0 ≤ M := by simpa using Bound.nonneg d 0
theorem weaken (d : Decays k M g) (h : M ≤ A) : Decays k A g := Bound.mono d fun u => by gcongr
theorem bound (d : Decays k M g) : Bound k (fun _ => M) g := Bound.mono d fun u => div_le_self d.nonneg' (one_le_pow₀ (by simp))

theorem affine (d : Decays k M g) (L : W →L[ℝ] V) (a : V) (o : 1 ≤ B) (h : ‖L‖ ≤ B) (l : ∀ u, 1 + ‖u‖ ≤ A * (1 + ‖L u + a‖)) :
    Decays k ((A * B) ^ k * M) fun u => g (L u + a) :=
  ((Bound.shift d a).comp L o h).decays fun u => by
    have := d.nonneg'
    grw [l u]
    exact le_of_eq (by rw [mul_pow, mul_pow]; field_simp)

theorem translate (d : Decays k M g) (a : V) : Decays k ((1 + ‖a‖) ^ k * M) fun u => g (u - a) := by
  simpa [sub_eq_add_neg] using d.affine (A := 1 + ‖a‖) (.id ℝ V) (-a) le_rfl ContinuousLinearMap.norm_id_le fun u => by
    simp only [ContinuousLinearMap.id_apply, ← sub_eq_add_neg]
    nlinarith [norm_le_norm_sub_add u a, mul_nonneg (norm_nonneg a) (norm_nonneg (u - a))]

theorem linear (d : Decays k M g) (L : W →L[ℝ] V) (a : 1 ≤ A) (b : 1 ≤ B) (h : ∀ u, ‖L u‖ ≤ B * ‖u‖) (l : ∀ u, ‖u‖ ≤ A * ‖L u‖) :
    Decays k ((A * B) ^ k * M) fun u => g (L u) := by
  simpa using d.affine (A := A) L 0 b (L.opNorm_le_bound (by positivity) h) fun u => by rw [add_zero]; linarith [l u]

end Decays

end Grand.Schwartz
