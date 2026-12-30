import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Existence

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [NormedAlgebra ℚ_[q] E]

theorem q1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
theorem qi0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (one_pos.trans q1)
theorem qi1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ q1
theorem prime_mul_eq_padic_smul (x : E) : (q : E) * x = (q : ℚ_[q]) • x := by rw [Algebra.smul_def, map_natCast]
theorem nq (x : E) : ‖(q : E) * x‖ = (q : ℝ)⁻¹ * ‖x‖ := by rw [prime_mul_eq_padic_smul, norm_smul, Padic.norm_p]
theorem norm_natCast_pow_mul₂ (m : ℕ) (x : E) : ‖(q : E) ^ m * x‖ = (q : ℝ)⁻¹ ^ m * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, nq, ih]; ring
theorem prime_mul_inv_smul (x : E) : (q : E) * ((q : ℚ_[q])⁻¹ • x) = x := by
  rw [prime_mul_eq_padic_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (Fact.out : q.Prime).ne_zero), one_smul]
theorem eq_of_natCast_mul_eq {x y : E} (h : (q : E) * x = q * y) : x = y := by
  have := nq (q := q) (x - y)
  rw [mul_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left qi0.ne'))
theorem ex_div {x : E} (h : ‖x‖ ≤ (q : ℝ)⁻¹) : ∃ y, ‖y‖ ≤ 1 ∧ x = q * y := by
  refine ⟨_, ?_, (prime_mul_inv_smul x).symm⟩
  rw [← prime_mul_inv_smul (q := q) x, nq] at h
  exact (mul_le_iff_le_one_right qi0).1 h
theorem norm_prime_mul_lt_one {x : E} (h : ‖x‖ ≤ 1) : ‖(q : E) * x‖ < 1 := by
  rw [nq]; exact lt_of_le_of_lt (mul_le_of_le_one_right qi0.le h) qi1
theorem eq_zero_of_natCast_mul_eq_zero (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] E] {N : ℕ} (hN : N ≠ 0) {x : E} (h : (N : E) * x = 0) : x = 0 := by
  rw [← map_natCast (algebraMap ℚ_[q] E), ← Algebra.smul_def] at h
  exact (smul_eq_zero.1 h).resolve_left (by exact_mod_cast hN)
theorem pow_small (q : ℕ) [Fact q.Prime] {ε : ℝ} (h : 0 < ε) : ∃ m : ℕ, (q : ℝ)⁻¹ ^ m < ε := exists_pow_lt_of_lt_one h qi1
theorem scale (y : E) : ∃ m : ℕ, ‖(q : E) ^ m * y‖ ≤ 1 := by
  have h : 0 < ‖y‖ + 1 := by positivity
  obtain ⟨m, hm⟩ := pow_small q (inv_pos.2 h)
  refine ⟨m, ?_⟩
  rw [norm_natCast_pow_mul₂]
  calc _ ≤ (‖y‖ + 1)⁻¹ * (‖y‖ + 1) := by gcongr; linarith
    _ = 1 := inv_mul_cancel₀ h.ne'

def Dis (q : ℕ) (E : Type) [NormedCommRing E] : Prop := ∀ x : E, ‖x‖ < 1 → ‖x‖ ≤ (q : ℝ)⁻¹

theorem Dis.pow (h : Dis q E) (m : ℕ) (y : E) (hy : ‖y‖ < (q : ℝ)⁻¹ ^ m) : ‖y‖ ≤ (q : ℝ)⁻¹ ^ (m + 1) := by
  induction m generalizing y with
  | zero => simpa using h y (by simpa using hy)
  | succ m ih =>
    rw [← prime_mul_inv_smul (q := q) y, nq, pow_succ'] at hy ⊢
    exact mul_le_mul_of_nonneg_left (ih _ (lt_of_mul_lt_mul_left hy qi0.le)) qi0.le

theorem Dis.le (h : Dis q E) {y : E} (hy : ‖y‖ ≤ 1) {r : ℝ} (hr : ∀ m : ℕ, ‖y‖ ≤ (q : ℝ)⁻¹ ^ m → r ≤ (q : ℝ)⁻¹ ^ m) : r ≤ ‖y‖ := by
  by_contra h1
  rw [not_le] at h1
  have h2 : ∀ m : ℕ, ‖y‖ ≤ (q : ℝ)⁻¹ ^ m := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih => exact h.pow m y (h1.trans_le (hr m ih))
  obtain ⟨m, hm⟩ := pow_small q ((norm_nonneg y).trans_lt h1)
  exact absurd (hr m (h2 m)) (not_le.2 hm)

theorem Dis.div (h : Dis q E) {x : E} (hx : ‖x‖ < 1) : ∃ y, ‖y‖ ≤ 1 ∧ x = q * y := ex_div (h x hx)

variable [IsUltrametricDist E]
omit [NormedAlgebra ℚ_[q] E] in
theorem ultrametric_norm_add_le₁₀ {x y : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
omit [NormedAlgebra ℚ_[q] E] in
theorem ultrametric_norm_add_lt₉ {x y : E} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

variable {R : Type} [CommRing R] {ι : R →+* E}
theorem Cmp.dis (h : Cmp q ι) : Dis q E := by
  intro y hy
  obtain ⟨x, hx⟩ := h.den y hy.le _ (qi0 (q := q))
  have h1 : ‖ι x‖ < 1 := by
    have := ultrametric_norm_add_lt₉ (x := -(y - ι x)) (by rw [norm_neg]; exact hx.trans qi1) hy
    rwa [show -(y - ι x) + y = ι x by ring] at this
  obtain ⟨z, rfl⟩ := h.lt x h1
  have := ultrametric_norm_add_le₁₀ hx.le (y := ι (q * z)) (by rw [map_mul, map_natCast, nq]; exact mul_le_of_le_one_right qi0.le (h.le z))
  rwa [sub_add_cancel] at this

omit [IsUltrametricDist E] in
theorem dvd_pow_of {T : Type} [CommRing T] (τ : T →+* E) (h : ∀ x, ‖τ x‖ < 1 → (q : T) ∣ x) (m : ℕ) (x : T)
    (hx : ‖τ x‖ ≤ (q : ℝ)⁻¹ ^ m) : (q : T) ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨z, rfl⟩ := h x (hx.trans_lt (pow_lt_one₀ qi0.le qi1 m.succ_ne_zero))
    rw [map_mul, map_natCast, nq, pow_succ'] at hx
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih z (le_of_mul_le_mul_left hx qi0))

omit [IsUltrametricDist E] in
theorem Cmp.ind (h : Cmp q ι) {P : E → Prop} (hc : IsClosed {y | P y}) (h1 : ∀ x, P (ι x)) (h2 : ∀ y, P (q * y) → P y) (y : E) : P y := by
  obtain ⟨m, hm⟩ := scale (q := q) y
  have h3 : P ((q : E) ^ m * y) := by
    refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨x, hx⟩ := h.den _ hm ε hε
    exact ⟨ι x, h1 x, by rwa [dist_eq_norm]⟩
  clear hm
  induction m with
  | zero => simpa using h3
  | succ m ih => exact ih (h2 _ (by rwa [pow_succ', mul_assoc] at h3))

variable {E' : Type} [NormedCommRing E'] [NormedAlgebra ℚ_[q] E'] [CompleteSpace E] [CompleteSpace E']

theorem map_q {M N : Type} [Ring M] [Ring N] (f : M →+ N) (k : ℕ) (x : M) : f (k * x) = k * f x := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
theorem map_natCast_pow_mul {M N : Type} [Ring M] [Ring N] (f : M →+ N) (k m : ℕ) (x : M) : f (k ^ m * x) = k ^ m * f x := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, map_q]

theorem Cmp.ext_add (h : Cmp q ι) (f : R →+ E') (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ F : E →+ E', (∀ x, F (ι x) = f x) ∧ ∀ y, ‖F y‖ ≤ ‖y‖ := by
  have h0 : ∀ x, ‖f x‖ ≤ ‖ι x‖ := fun x => h.dis.le (h.le x) fun m hm => by
    obtain ⟨z, rfl⟩ := dvd_pow_of ι h.lt m x hm
    rw [map_natCast_pow_mul, norm_natCast_pow_mul₂]
    exact mul_le_of_le_one_right (pow_nonneg qi0.le _) (hf z)
  let Γ : AddSubgroup (E × E') :=
    { carrier := {z | ∃ (m : ℕ) (x : R), (q : E) ^ m * z.1 = ι x ∧ (q : E') ^ m * z.2 = f x}
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      neg_mem' := by
        rintro z ⟨m, x, h1, h2⟩
        exact ⟨m, -x, by simp [h1], by simp [h2]⟩
      add_mem' := by
        rintro z z' ⟨m, x, h1, h2⟩ ⟨m', x', h3, h4⟩
        refine ⟨m + m', q ^ m' * x + q ^ m * x', ?_, ?_⟩
        · simp only [map_add, map_mul, map_pow, map_natCast, ← h1, ← h3, Prod.fst_add]; ring
        · rw [map_add, map_natCast_pow_mul, map_natCast_pow_mul, ← h2, ← h4, Prod.snd_add]; ring }
  have hb : ∀ z ∈ Γ.topologicalClosure, ‖z.2‖ ≤ ‖z.1‖ := by
    intro z hz
    have hc : IsClosed {z : E × E' | ‖z.2‖ ≤ ‖z.1‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (s := (Γ : Set (E × E'))) ?_ hc hz
    rintro z ⟨m, x, h1, h2⟩
    have := h0 x
    rw [← h1, ← h2, norm_natCast_pow_mul₂, norm_natCast_pow_mul₂] at this
    exact le_of_mul_le_mul_left this (pow_pos qi0 _)
  let g : Γ.topologicalClosure →+ E := (AddMonoidHom.fst E E').comp (AddSubgroup.subtype _)
  have hg : Isometry g := AddMonoidHomClass.isometry_of_norm g fun z => (max_eq_left (hb z.1 z.2)).symm
  haveI : CompleteSpace Γ.topologicalClosure := Γ.isClosed_topologicalClosure.completeSpace_coe
  have hm : ∀ x, (ι x, f x) ∈ Γ.topologicalClosure := fun x => Γ.le_topologicalClosure ⟨0, x, by simp, by simp⟩
  have hs : Function.Surjective g := by
    refine h.ind (P := fun y => y ∈ Set.range g) hg.isClosedEmbedding.isClosed_range (fun x => ⟨⟨_, hm x⟩, rfl⟩) ?_
    rintro y ⟨z, hz⟩
    refine ⟨⟨(q : ℚ_[q])⁻¹ • z.1, ?_⟩, eq_of_natCast_mul_eq (q := q) ((prime_mul_inv_smul _).trans hz)⟩
    refine map_mem_closure (f := fun z : E × E' => (q : ℚ_[q])⁻¹ • z) (s := (Γ : Set (E × E'))) (by fun_prop) z.2 ?_
    rintro z ⟨m, x, h1, h2⟩
    exact ⟨m + 1, x, by rw [pow_succ, mul_assoc, Prod.smul_fst, prime_mul_inv_smul, h1], by rw [pow_succ, mul_assoc, Prod.smul_snd, prime_mul_inv_smul, h2]⟩
  let e := AddEquiv.ofBijective g ⟨hg.injective, hs⟩
  refine ⟨(AddMonoidHom.snd E E').comp ((AddSubgroup.subtype _).comp e.symm.toAddMonoidHom), fun x => ?_, fun y => ?_⟩
  · have : e.symm (ι x) = ⟨_, hm x⟩ := e.symm_apply_eq.2 rfl
    change (e.symm (ι x)).1.2 = _
    rw [this]
  · have := hb _ (e.symm y).2
    rwa [show (e.symm y).1.1 = y from e.apply_symm_apply y] at this

omit [IsUltrametricDist E] [CompleteSpace E] [CompleteSpace E'] [NormedAlgebra ℚ_[q] E] [NormedAlgebra ℚ_[q] E'] in
theorem cont {F : Type} [FunLike F E E'] [AddMonoidHomClass F E E'] (f : F) (h : ∀ y, ‖f y‖ ≤ ‖y‖) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 (by simpa using h)

theorem Cmp.ext_ring (h : Cmp q ι) (f : R →+* E') (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ F : E →+* E', (∀ x, F (ι x) = f x) ∧ ∀ y, ‖F y‖ ≤ ‖y‖ := by
  obtain ⟨F, h1, h2⟩ := h.ext_add f.toAddMonoidHom hf
  have hc := cont F h2
  have h3 : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    refine h.ind (P := fun x => F (x * y) = F x * F y) (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_) (fun z hz => ?_) x
    · refine h.ind (P := fun y => F (ι a * y) = F (ι a) * F y) (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => ?_) (fun z hz => ?_) y
      · rw [← map_mul, h1, h1, h1]; exact map_mul f a b
      · rw [mul_left_comm, map_q, map_q, mul_left_comm] at hz
        exact eq_of_natCast_mul_eq hz
    · rw [mul_assoc, map_q, map_q, mul_assoc] at hz
      exact eq_of_natCast_mul_eq hz
  have h4 : F 1 = 1 := by rw [← map_one ι, h1]; exact map_one f
  exact ⟨{ F with map_one' := h4, map_mul' := h3 }, h1, h2⟩

theorem Cmp.ext_der (h : Cmp q ι) (f : R →+ R) (hf : ∀ x y, f (x * y) = x * f y + y * f x) :
    ∃ F : Derivation ℤ E E, (∀ x, F (ι x) = ι (f x)) ∧ ∀ y, ‖F y‖ ≤ ‖y‖ := by
  obtain ⟨F, h1, h2⟩ := h.ext_add (ι.toAddMonoidHom.comp f) fun x => h.le _
  have hc := cont F h2
  have h3 : ∀ x y, F (x * y) = x * F y + y * F x := by
    intro x y
    refine h.ind (P := fun x => F (x * y) = x * F y + y * F x) (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_) (fun z hz => ?_) x
    · refine h.ind (P := fun y => F (ι a * y) = ι a * F y + y * F (ι a)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => ?_) (fun z hz => ?_) y
      · rw [← map_mul, h1, h1, h1]; simp [hf]
      · rw [mul_left_comm, map_q, map_q] at hz
        exact eq_of_natCast_mul_eq (q := q) (by rw [hz]; ring)
    · rw [mul_assoc, map_q, map_q] at hz
      exact eq_of_natCast_mul_eq (q := q) (by rw [hz]; ring)
  exact ⟨Derivation.mk' F.toIntLinearMap h3, h1, h2⟩

end MumfordTateTateForms.LG.LevelRing.M
