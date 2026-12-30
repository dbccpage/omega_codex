import Mathlib
namespace ArtinAllFields.Gal.Framed
open Matrix
variable {G R A ι : Type} [Group G] [CommRing R] [AddCommGroup A] [Fintype ι] [DecidableEq ι]
  (ρ : G →* Matrix ι ι R) (ε : G →* R)

@[simp] theorem rep_mul_inv (g) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul]; simp
@[simp] theorem rep_inv_mul (g) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul]; simp
@[simp] theorem rep_mul_inv' (g) (m : Matrix ι ι R) : ρ g * (ρ g⁻¹ * m) = m := by simp [← mul_assoc]
@[simp] theorem rep_inv_mul' (g) (m : Matrix ι ι R) : ρ g⁻¹ * (ρ g * m) = m := by simp [← mul_assoc]

def act (g : G) (m : Matrix ι ι R) : Matrix ι ι R := ε g • (ρ g⁻¹ * m * ρ g)

theorem act_mul (g h m) : act ρ ε (g * h) m = act ρ ε h (act ρ ε g m) := by
  simp [act, mul_assoc, smul_smul, mul_comm]

theorem act_smul (g) (t : R) (m) : act ρ ε g (t • m) = t • act ρ ε g m := by simp [act, smul_smul, mul_comm]

def IsCo (y : G → Matrix ι ι R →+ A) : Prop := ∀ g h m, y (g * h) m = y g m + y h (act ρ ε g m)

variable {ρ ε} {y : G → Matrix ι ι R →+ A} (hy : IsCo ρ ε y)
include hy

theorem IsCo.conj {g} (hg : ε g = 1) (h : G) (l : R) : y (h * g * h⁻¹) (l • ρ (h * g * h⁻¹)) = y g ((ε h * l) • ρ g) := by
  have e : ε (h * g * h⁻¹) = 1 := by rw [map_mul, map_mul, hg, mul_one, ← map_mul]; simp
  have := hy (h * g * h⁻¹) h (l • ρ (h * g * h⁻¹))
  rw [inv_mul_cancel_right, hy h g, act_smul, act_smul, act, act, e, one_smul, rep_inv_mul, one_mul, add_comm,
    add_left_inj] at this
  rw [← this]
  simp [mul_assoc, smul_smul, mul_comm]

variable {Γ : Subgroup G} (hε : ∀ g ∈ Γ, ε g = 1) {t : R} (hs : ∀ m, t • m ∈ Submodule.span R (ρ '' Γ))
include hε hs

theorem IsCo.exists_on [Nonempty ι] (h0 : ∀ g ∈ Γ, ∀ l : R, y g (l • ρ g) = 0) :
    ∃ Z : Matrix ι ι R →+ A, ∀ g ∈ Γ, ∀ m, y g (t • t • m) = Z m - Z (act ρ ε g m) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have der : ∀ g ∈ Γ, ∀ h m, y (g * h) (ρ (g * h) * m) = y g (ρ g * (ρ h * m)) + y h (ρ h * (m * ρ g)) := fun g hg h m => by
    rw [hy]; simp [act, hε g hg, mul_assoc]
  have h1 : ∀ b ∈ Submodule.span R (ρ '' Γ), ∃ d : Matrix ι ι R →+ A, ∀ g ∈ Γ, ∀ l : R, d (l • ρ g) = y g (ρ g * l • b) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, hh, rfl⟩ := hb
      refine ⟨-(y h).comp (.mulLeft (ρ h)), fun g hg l => neg_eq_of_add_eq_zero_left ?_⟩
      have := der g hg h (l • 1)
      rw [mul_smul_one, mul_smul_one, smul_one_mul, h0 _ (mul_mem hg hh)] at this
      exact this.symm
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨d, hd⟩ := ha; obtain ⟨d', hd'⟩ := hb
      exact ⟨d + d', fun g hg l => by simp [hd g hg, hd' g hg, mul_add]⟩
    | smul c b _ hb =>
      obtain ⟨d, hd⟩ := hb
      exact ⟨d.comp (DistribSMul.toAddMonoidHom _ c), fun g hg l => by simp [smul_smul, hd g hg, mul_comm]⟩
  obtain ⟨ω, bal, hω⟩ : ∃ ω : Matrix ι ι R →+ Matrix ι ι R →+ A, (∀ (c : R) b m, ω (c • b) m = ω b (c • m)) ∧
      ∀ g ∈ Γ, ∀ m, ω (ρ g) m = y g (ρ g * t • m) := by
    choose d hd using fun i j => h1 _ (hs (single i j 1))
    refine ⟨.mk' (fun b => .mk' (fun m => ∑ i, ∑ j, d i j (m i j • b)) fun _ _ => by
      simp [add_smul, Finset.sum_add_distrib]) fun _ _ => AddMonoidHom.ext fun _ => by simp [Finset.sum_add_distrib],
      fun c b m => by simp [smul_smul, mul_comm], fun g hg m => ?_⟩
    simp only [AddMonoidHom.mk'_apply, hd _ _ g hg, ← map_sum, ← Finset.mul_sum]
    conv_rhs => rw [matrix_eq_sum_single (t • m)]
    simp [mul_comm]
  have h2 : ∀ g ∈ Γ, ∀ b ∈ Submodule.span R (ρ '' Γ), ∀ m, ω (ρ g * b) m = ω (ρ g) (b * m) + ω b (m * ρ g) := by
    intro g hg b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, hh, rfl⟩ := hb
      intro m
      rw [← map_mul, hω _ (mul_mem hg hh), der g hg, hω g hg, hω h hh]; simp
    | zero => simp
    | add a b _ _ ha hb => intro m; simp only [mul_add, add_mul, map_add, AddMonoidHom.add_apply, ha, hb]; abel
    | smul c b _ hb => intro m; simp [bal, hb]
  have cas : ∀ a m : Matrix ι ι R, ∑ i, ω (a * single i o 1) (single o i 1 * m) =
      ∑ i, ω (single i o 1) (single o i 1 * a * m) := fun a m => by
    have e1 : ∀ i, a * single i o 1 = ∑ j, a j i • single j o (1 : R) := fun i => by
      ext k l; by_cases h : o = l <;> simp [mul_apply, Matrix.sum_apply, single_apply, h]
    have e2 : ∀ i, single o i 1 * a = ∑ j, a i j • single o j (1 : R) := fun i => by
      ext k l; by_cases h : o = k <;> simp [mul_apply, Matrix.sum_apply, single_apply, h]
    simp only [e1, e2, Finset.sum_mul, map_sum, AddMonoidHom.finsetSum_apply, bal, smul_mul_assoc]
    exact Finset.sum_comm
  refine ⟨.mk' (fun m => ∑ i, ω (single i o 1) (single o i 1 * t • m)) fun _ _ => by
    simp [mul_add, Finset.sum_add_distrib], fun g hg m => eq_sub_of_add_eq ?_⟩
  have e := Finset.sum_congr (s₁ := .univ) rfl fun i _ => h2 g hg _ (hs (single i o 1)) (single o i 1 * (ρ g⁻¹ * m))
  have c := cas (ρ g) (t • (ρ g⁻¹ * m))
  have one : ∀ m : Matrix ι ι R, ∑ i, single i o 1 * (single o i 1 * m) = m := fun m => by
    simp [← mul_assoc, ← Finset.sum_mul, sum_single_one]
  rw [Finset.sum_add_distrib, ← map_sum (ω (ρ g)), hω g hg] at e
  simp only [mul_smul_comm, smul_mul_assoc, bal, mul_assoc, ← Finset.smul_sum, one, rep_mul_inv', AddMonoidHom.mk'_apply,
    act, hε g hg, one_smul] at e c ⊢
  exact e.symm.trans c

theorem IsCo.of_zero (hΓ : ∀ g h : G, (h * g)⁻¹ * (g * h) ∈ Γ) (h0 : ∀ g ∈ Γ, ∀ m, y g m = 0) (z g : G) (m) :
    y g ((ε z - 1) • t • m) = y z (act ρ ε g (t • m)) - y z (t • m) := by
  have comm : ∀ g h m, y (g * h) m = y (h * g) m := fun g h m => by
    have := hy (h * g) ((h * g)⁻¹ * (g * h)) m
    rwa [mul_inv_cancel_left, h0 _ (hΓ g h), add_zero] at this
  have tr : ∀ b ∈ Submodule.span R (ρ '' Γ), ∀ m, y g (b * m) = y g (m * b) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, hh, rfl⟩ := hb
      intro m
      have := comm g h (ρ h * m)
      rw [hy, hy] at this
      simpa [h0 h hh, act, hε h hh] using this
    | zero => simp
    | add a b _ _ ha hb => intro m; simp only [mul_add, add_mul, map_add, ha, hb]
    | smul c b _ hb => intro m; simpa using hb (c • m)
  have e : y g (act ρ ε z (t • m)) = y g (ε z • t • m) := by
    simpa [act, mul_assoc, smul_smul, mul_comm] using tr _ (hs (ρ z⁻¹)) (ε z • (m * ρ z))
  have := comm z g (t • m)
  rw [hy, hy, e] at this
  rw [sub_smul, one_smul, map_sub, sub_eq_sub_iff_add_eq_add, add_comm, this, add_comm]

theorem IsCo.kill [Nonempty ι] (hΓ : ∀ g h : G, (h * g)⁻¹ * (g * h) ∈ Γ) (h0 : ∀ g ∈ Γ, ∀ l : R, y g (l • ρ g) = 0)
    {z : G} {a : R} (ha : (ε z - 1) * t ^ 3 ∣ a) :
    ∃ Z : Matrix ι ι R →+ A, ∀ g m, y g (a • m) = Z (act ρ ε g m) - Z m := by
  obtain ⟨Z, hZ⟩ := hy.exists_on hε hs h0
  obtain ⟨y', e⟩ : ∃ y' : G → Matrix ι ι R →+ A, ∀ g m, y' g m = y g (t • t • m) - (Z m - Z (act ρ ε g m)) :=
    ⟨fun g => .mk' (fun m => y g (t • t • m) - (Z m - Z (act ρ ε g m))) fun _ _ => by
      simp only [act, smul_add, mul_add, add_mul, map_add]; abel, fun _ _ => rfl⟩
  have hy' : IsCo ρ ε y' := fun g h m => by simp only [e, hy g h, act_mul, act_smul]; abel
  obtain ⟨b, rfl⟩ := ha
  refine ⟨.mk' (fun m => y' z (t • b • m) - Z ((ε z - 1) • t • b • m)) fun _ _ => by
    simp only [smul_add, map_add]; abel, fun g m => ?_⟩
  have := hy'.of_zero hε hs hΓ (fun g hg m => by rw [e, hZ g hg, sub_self]) z g (b • m)
  rw [e g, sub_eq_iff_eq_add] at this
  rw [show ((ε z - 1) * t ^ 3 * b) • m = t • t • (ε z - 1) • t • b • m by module, this]
  simp only [AddMonoidHom.mk'_apply, act_smul]
  abel

end ArtinAllFields.Gal.Framed
