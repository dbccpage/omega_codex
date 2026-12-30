import Gln.GaussianModel.AllRanks.ShtukaField.Genericity

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Pointwise

structure Split (n m : ℕ) where
  P : Matrix (Fin m) (Fin n) ℚ
  Q : Matrix (Fin n) (Fin m) ℚ
  inv : P * Q = 1

variable {n m : ℕ} {g : GL (Fin n) 𝔸} {h : GL (Fin m) 𝔸}

local notation "↑ₐ" A:max => Matrix.map A (algebraMap ℚ 𝔸)

theorem map_mulVec_rat (A : Matrix (Fin m) (Fin n) ℚ) (t) : ↑ₐA *ᵥ rat t = rat (A *ᵥ t) := funext fun i => ((algebraMap ℚ 𝔸).map_mulVec A t i).symm

namespace Split
variable (S : Split n m)

theorem inv_map : ↑ₐS.P * ↑ₐS.Q = 1 := by rw [← Matrix.map_mul, S.inv]; simp

@[simp] theorem cancel (s) : S.P *ᵥ S.Q *ᵥ s = s := by rw [mulVec_mulVec, S.inv, one_mulVec]

def gl : GL (Fin m) 𝔸 →* GL (Fin n) 𝔸 := Units.map ⟨⟨fun h => 1 + ↑ₐS.Q * (h - 1) * ↑ₐS.P, by simp⟩, fun a b => by
  have e (X : Matrix (Fin m) (Fin n) 𝔸) : ↑ₐS.P * (↑ₐS.Q * X) = X := by rw [← Matrix.mul_assoc, inv_map, Matrix.one_mul]
  simp only [mul_add, add_mul, Matrix.mul_assoc, e]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel⟩

theorem val_gl : (S.gl h).1 = 1 + ↑ₐS.Q * (h.1 - 1) * ↑ₐS.P := rfl

@[simp] theorem density_gl : density (S.gl h) = density h := by
  suffices GeneralLinearGroup.det (S.gl h) = GeneralLinearGroup.det h by simp [density, absDet, this]
  refine Units.ext (show (S.gl h).1.det = h.1.det from ?_)
  rw [val_gl, det_one_add_mul_comm, ← Matrix.mul_assoc, inv_map]; simp

theorem realGL_gl (e : realGL h = 1) : realGL (S.gl h) = 1 := Units.ext <| show (S.gl h).1.map (RingHom.fst ℝ 𝔸f) = 1 by
  rw [val_gl, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub _),
    show h.1.map (RingHom.fst ℝ 𝔸f) = 1 from congrArg Units.val e]
  simp

theorem address_gl (t) : address (g * S.gl h) t = address g (t - S.Q *ᵥ S.P *ᵥ t) + g.1 *ᵥ ↑ₐS.Q *ᵥ address h (S.P *ᵥ t) := by
  rw [address_mul]
  simp only [address_apply, val_gl, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, map_mulVec_rat, mulVec_sub, mulVec_add, map_sub]; abel

theorem address_add (t s) : address (g * S.gl h) (t - S.Q *ᵥ S.P *ᵥ t + S.Q *ᵥ s) = address g t + g.1 *ᵥ ↑ₐS.Q *ᵥ (address h s - rat (S.P *ᵥ t)) := by
  rw [address_gl]
  simp only [mulVec_add, mulVec_sub, cancel, sub_self, zero_add, add_sub_cancel_right, map_mulVec_rat, ← address_apply, map_sub]; abel

theorem eventually_recedingFilter {P : GL (Fin n) 𝔸 → Prop} (e : ∀ᶠ g in recedingFilter n, P g) : ∀ᶠ g in recedingFilter n, ∀ S : Split n m, ∀ᶠ h in recedingFilter m, P (g * S.gl h) := by
  obtain ⟨U, u, sub⟩ := hasBasis_recedingFilter.mem_iff.1 e
  obtain ⟨V, near, add⟩ := exists_nhds_zero_half u
  filter_upwards [eventually_dense near] with g dense S
  filter_upwards [eventually_dense ((show Continuous fun z => g.1 *ᵥ ↑ₐS.Q *ᵥ z by fun_prop).tendsto' 0 0 (by simp) near)] with h fine
  refine sub fun v => ?_
  obtain ⟨t, a⟩ := dense v
  obtain ⟨s, b⟩ := fine (rat (S.P *ᵥ t))
  exact ⟨_, by rw [S.address_add t s, add_sub_right_comm]; exact add _ a _ b⟩

theorem exists_profile_sum_fibre (g : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) :
    ∃ χ : ContinuousProfile m, ∀ h s, χ (address h s) = ∑ t ∈ vectors (g * S.gl h) ψ with S.P *ᵥ t = s, max (ψ (address (g * S.gl h) t)) 0 := by
  have cont : Continuous fun u => ↑ₐS.P *ᵥ g⁻¹.1 *ᵥ u := by fun_prop
  have proj {t} (e : S.P *ᵥ t = 0) (z) : ↑ₐS.P *ᵥ g⁻¹.1 *ᵥ (address g t + g.1 *ᵥ ↑ₐS.Q *ᵥ z) = z := by
    rw [address_apply, ← mulVec_add, mulVec_mulVec _ g⁻¹.1, Units.inv_mul, one_mulVec, mulVec_add, map_mulVec_rat, e, mulVec_mulVec, inv_map]; simp
  obtain ⟨T, ker, all⟩ : ∃ T : Finset _, (∀ t ∈ T, S.P *ᵥ t = 0) ∧ ∀ t z, S.P *ᵥ t = 0 → ψ (address g t + g.1 *ᵥ ↑ₐS.Q *ᵥ z) ≠ 0 → t ∈ T :=
    ⟨(finite_address g (ψ.hasCompactSupport.image (f := fun u => u - g.1 *ᵥ ↑ₐS.Q *ᵥ ↑ₐS.P *ᵥ g⁻¹.1 *ᵥ u) (by fun_prop))).toFinset.filter (S.P *ᵥ · = 0), by simp,
      fun t z e ne => Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨_, subset_tsupport _ ne, by simp only [proj e, add_sub_cancel_right]⟩, e⟩⟩
  refine ⟨⟨⟨fun z => ∑ t ∈ T, max (ψ (address g t + g.1 *ᵥ ↑ₐS.Q *ᵥ z)) 0, by fun_prop⟩, .intro (ψ.hasCompactSupport.image cont) fun z out =>
    Finset.sum_eq_zero fun t i => max_eq_right (not_lt.1 fun l => out ⟨_, subset_tsupport _ l.ne', proj (ker t i) z⟩)⟩, fun h s => ?_⟩
  have addr {t} (e : S.P *ᵥ t = 0) : address (g * S.gl h) (t + S.Q *ᵥ s) = address g t + g.1 *ᵥ ↑ₐS.Q *ᵥ address h s := by
    rw [address_gl, mulVec_add, e, zero_add, cancel, add_sub_cancel_right]
  refine Finset.sum_bij_ne_zero (fun t _ _ => t + S.Q *ᵥ s) (fun t i ne => ?_) (by simp) (fun t i ne => ?_) fun t i _ => by rw [addr (ker t i)]
  · rw [Finset.mem_filter, mem_vectors, addr (ker t i), mulVec_add, ker t i, cancel]
    exact ⟨fun e => ne (by rw [e, max_self]), zero_add s⟩
  rw [Finset.mem_filter, mem_vectors] at i
  have e : S.P *ᵥ (t - S.Q *ᵥ s) = 0 := by rw [mulVec_sub, cancel, i.2, sub_self]
  have same := addr e
  rw [sub_add_cancel] at same
  exact ⟨_, all _ _ e (same ▸ i.1), same ▸ ne, sub_add_cancel ..⟩

theorem exists_relabel {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (g : GL (Fin n) 𝔸) (y : FarPoint m) : ∃ (r : Pos → Pos) (f : Cond n → Cond m), ∀ h,
    FarPoint.model W ⟨g * S.gl h, y.α ᵥ* S.P.map (↑)⟩ = fun w l => FarPoint.model W ⟨y.g * h, y.α⟩ (r w) (f l) := by
  choose χ sum using S.exists_profile_sum_fibre g
  have p := div_pos (density_pos g) (density_pos y.g)
  refine ⟨fun w => ⟨_, mul_pos p w.2⟩, fun l => ((χ l.1).move y.g, density g / density y.g * l.2), fun h => funext₂ fun w l => ?_⟩
  have d : density g / density y.g * w * density (y.g * h) = w * density (g * S.gl h) := by
    have := density_pos y.g; simp only [density_mul, density_gl]; field_simp
  have pos := mul_pos w.2 (density_pos (g * S.gl h))
  have val s : (χ l.1).move y.g (address (y.g * h) s) = χ l.1 (address h s) := by simp [address_mul]
  simp only [FarPoint.model]
  rw [d, FarPoint.frame_eq (x := ⟨y.g * h, y.α⟩) (S := (vectors (g * S.gl h) l.1).image (S.P *ᵥ ·))]
  · simp only [val, sum, d, Finset.sum_div, mul_div_mul_left _ _ p.ne']
    rw [RankTwoForms.Planes.Acts.model_merge _ (by simp) (fun _ => Finset.mem_image_of_mem _) fun _ _ => by positivity, FarPoint.frame, ← RankTwoForms.Planes.Acts.model_max]
    refine RankTwoForms.Planes.Acts.model_congr _ (fun t _ => ?_) fun t _ => by rw [← max_div_div_right pos.le, zero_div]
    rw [FarPoint.site_eq_dot, FarPoint.site_eq_dot, ← dotProduct_mulVec]
    exact congrArg _ (funext fun i => ((Rat.castHom Qbar).map_mulVec S.P t i).symm)
  · intro s ne
    simp only [val, sum] at ne
    obtain ⟨t, i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact Finset.mem_image.2 ⟨t, Finset.mem_filter.1 i⟩

variable [HasField n]

theorem isLinear {x : FarPoint n} (l : x.IsLinear) (comm : ∀ c, ∃ A, S.P * multAt x.g c = A * S.P ∧ multAt x.g c * S.Q = S.Q * A ∧ h.1 * ↑ₐA = ↑ₐA * h.1) :
    FarPoint.IsLinear ⟨x.g * S.gl h, x.α⟩ := FarPoint.isLinear_iff.2 fun c t => by
  obtain ⟨A, p, q, e⟩ := comm c
  refine ⟨multAt x.g c *ᵥ t, ?_, l.site_multAt c t⟩
  simp only [address_apply, ← map_mulVec_rat, mulVec_mulVec, Units.val_mul]
  rw [← mul_assoc, ← l.stable.mul_multAt, mul_assoc, mul_assoc, val_gl, add_mul, mul_add (↑ₐ(multAt x.g c)), Matrix.mul_assoc, ← Matrix.map_mul, p]
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, q]
  simp only [Matrix.map_mul, Matrix.mul_assoc, one_mul, mul_one]
  rw [← Matrix.mul_assoc (h.1 - 1), ← Matrix.mul_assoc (↑ₐA), sub_mul, mul_sub, e, one_mul, mul_one]

end Split
end FormsAsCovers.Powers.Points
