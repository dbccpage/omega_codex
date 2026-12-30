import Gln.GaussianModel.ArthurParameters.Satake.EquivariantCohomology
import Mathlib.Algebra.BigOperators.Field

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open MvPolynomial (X aeval)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {r s c p : Frac ι} {i j d : ℤ} {a b : C.AffRoot}

variable (ι) in
def polys : Subalgebra ℂ (Frac ι) := frac.range

theorem mem_polys (h : r ∈ forms ι d) : r ∈ polys ι := let ⟨p, _, e⟩ := h; ⟨p, e⟩

theorem exists_frac (h : r ∈ polys ι) : ∃ p, frac p = r := h

theorem smul_mem_polys (w : C.AffWeyl) (h : r ∈ polys ι) : w • r ∈ polys ι := by obtain ⟨p, rfl⟩ := h; exact ⟨_, (smul_frac w p).symm⟩

theorem mem_forms_of_mul (p : r ∈ polys ι) (m : s ∈ forms ι i) (ne : s ≠ 0) (h : s * r ∈ forms ι j) (e : i + d = j := by omega) : r ∈ forms ι d := by
  obtain ⟨p, rfl⟩ := p; exact frac_mem_of_mul m ne (e ▸ h)

theorem exists_origin : ∃ f : Frac ι →ₗ[ℂ] ℂ, ∀ p, f (frac p) = atCo 0 0 p :=
  let ⟨g, e⟩ := (frac (ι := ι)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 frac_injective)
  ⟨(atCo 0 0).toLinearMap ∘ₗ g, fun p => congr(atCo 0 0 ($e p))⟩

def origin : Frac ι →ₗ[ℂ] ℂ := exists_origin.choose

@[simp] theorem origin_frac (p : Pol ι) : origin (frac p) = atCo 0 0 p := exists_origin.choose_spec p

@[simp] theorem origin_one : origin (1 : Frac ι) = 1 := by simpa using origin_frac (1 : Pol ι)

@[simp] theorem origin_const (z : ℂ) : origin (algebraMap ℂ (Frac ι) z) = z := by simp [Algebra.algebraMap_eq_smul_one]

theorem origin_mul (p : r ∈ forms ι i) (q : s ∈ forms ι j) : origin (r * s) = origin r * origin s := by
  obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro (exists_frac (mem_polys p)) (exists_frac (mem_polys q))
  rw [← map_mul, origin_frac]; simp

theorem origin_eq_zero (p : r ∈ forms ι d) : d ≠ 0 → origin r = 0 :=
  forms_induction (P := fun d r => d ≠ 0 → origin r = 0) p (by simp) (by simp) (by simp +contextual) (by simp +contextual) fun _ _ _ p q e _ _ => by
    rw [origin_mul q p]; obtain rfl | ⟨μ, rfl⟩ := e <;> simp [δ, ← frac_wtP]

theorem prime_affineRootPolynomial (a : C.AffRoot) {m n} (h : affineRootPolynomial a ∣ m * n) : affineRootPolynomial a ∣ m ∨ affineRootPolynomial a ∣ n := by
  let φ : Pol ι →ₐ[ℂ] Pol ι := aeval fun o => X o - (atCo a.root.co 0 (X o) / 2) • affineRootPolynomial a
  have dvd (r) : affineRootPolynomial a ∣ r - φ r := by
    induction r using MvPolynomial.induction_on with
    | C => simp
    | add _ _ p q => convert dvd_add p q using 1; rw [map_add]; ring
    | mul_X r o p => convert dvd_add (p.mul_right (X o)) (Dvd.intro (φ r * MvPolynomial.C (atCo a.root.co 0 (X o) / 2)) rfl) using 1; simp [φ, Algebra.smul_def]; ring
  have lin (μ) : φ (wtP μ) = wtP μ - (atCo a.root.co 0 (wtP μ) / 2) • affineRootPolynomial a := by
    simp only [wtP, AddMonoidHom.mk'_apply, map_sum, map_zsmul, φ, MvPolynomial.aeval_X, smul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_smul,
      smul_div_assoc, smul_assoc]
  have z : φ (affineRootPolynomial a) = 0 := by
    have : φ (X none) = X none := by simp [φ]
    simp [affineRootPolynomial, lin, this]
  have := map_dvd φ h
  simp only [z, zero_dvd_iff, map_mul, mul_eq_zero] at this
  exact this.imp (fun e => by simpa [e] using dvd m) fun e => by simpa [e] using dvd n

theorem mem_of_coprime (m : p ∈ forms ι 1) (ne : ∀ z : ℂ, p ≠ z • root a) (h : root a * c ∈ polys ι) (k : p * c ∈ polys ι) : c ∈ polys ι := by
  obtain ⟨n, h⟩ := exists_frac h
  obtain ⟨n', k⟩ := exists_frac k
  obtain ⟨p, rfl⟩ := exists_frac (mem_polys m)
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := prime_affineRootPolynomial a (m := p) (n := n) ⟨n', frac_injective (by simp [h, k, frac_affineRootPolynomial, mul_left_comm])⟩
  · obtain ⟨z, e⟩ := forms_zero (frac_mem_of_mul (p := t) (root_mem a) (by simp) (by simpa [frac_affineRootPolynomial] using m))
    exact (ne z (by simp [e, frac_affineRootPolynomial])).elim
  · exact ⟨t, by simpa [frac_affineRootPolynomial] using h⟩

theorem linear_eq {μ κ : ι → ℤ} {z : ℂ} (h : wt κ + (j : Frac ι) * δ = z • (wt μ + (i : Frac ι) * δ)) (ν) (k : ℂ) :
    (κ ⬝ᵥ ν : ℤ) + j * k = z * ((μ ⬝ᵥ ν : ℤ) + i * k) := by
  have : wtP κ + (j : Pol ι) * X none = z • (wtP μ + (i : Pol ι) * X none) := frac_injective (by simpa [frac_wtP, δ] using h)
  simpa [mul_add] using congr(atCo ν k $this)

theorem root_eq_smul {z : ℂ} (h : root a = z • root b) : a = b ∨ a = -b := by
  have p := linear_eq h b.root.co 0
  have q := linear_eq h a.root.co 0
  have l := linear_eq h 0 1
  simp at p q l
  have four : a.root.wt ⬝ᵥ b.root.co * b.root.wt ⬝ᵥ a.root.co = 4 := by
    apply Int.cast_injective (α := ℂ); push_cast; rw [p]; linear_combination -2 * q
  obtain e | e | e := Root.pairing_cases a.root b.root
  · obtain rfl : z = 1 := by simpa [e] using p.symm
    exact .inl (AffRoot.ext e (by simpa using l))
  · obtain rfl : z = -1 := by simp [e] at p; linear_combination -p / 2
    exact .inr (AffRoot.ext e (Int.cast_injective (α := ℂ) (by simpa using l)))
  · simp at e; casesm* _ ∨ _, _ ∧ _ <;> simp [*] at four

theorem eq_one_of_smul {z : C.AffWeyl} (h : ∀ μ, z • wt μ = wt (ι := ι) μ) : z = 1 := by
  have e (μ) := linear_eq (z := 1) (i := 0) (μ := μ) ((smul_wt z μ).symm.trans (by simp [h]))
  have l : z.lin = 1 := Weyl.ext fun μ => funext fun i => by simpa using e μ (Pi.single i 1) 0
  exact AffWeyl.ext (funext fun i => by simpa [l] using e (Pi.single i 1) 0 1) l

theorem eq_refl {z : C.AffWeyl} (h : ∀ μ, ∃ c : ℂ, z • wt μ = wt μ + c • root b) : z = 1 ∨ z = b.refl := by
  have key {z : C.AffWeyl} (h : ∀ μ, ∃ c : ℂ, z • wt μ = wt μ + c • root b) (e : z • b = b) : z = 1 := eq_one_of_smul fun μ => by
    obtain ⟨c, h⟩ := h μ
    have p (n : ℕ) : (z ^ n).lin = z.lin ^ n ∧ z ^ n • wt μ = wt μ + (n * c) • root b := by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ', mul_smul z, ih, h, e]; module
    obtain ⟨l, p⟩ := p (Fintype.card C.Weyl)
    rw [smul_wt, l, pow_card_eq_one, Weyl.one_wt, add_right_inj] at p
    obtain rfl : c = 0 := by simpa using linear_eq (z := Fintype.card C.Weyl * c) (κ := 0) (μ := b.root.wt) (i := b.level) (by rw [map_zero, zero_add]; exact p) b.root.co 0
    simp [h]
  obtain ⟨c, e⟩ := h b.root.wt
  obtain e | e := root_eq_smul (a := z • b) (b := b) (z := 1 + c) (by rw [← smul_root, add_smul, one_smul]; simp [root, e]; ring)
  · exact .inl (key h e)
  · refine .inr (b.refl_inv ▸ eq_inv_of_mul_eq_one_left (key (fun μ => ?_) (by simp [mul_smul, e])))
    obtain ⟨c, h⟩ := h μ
    exact ⟨c + (μ ⬝ᵥ b.root.co : ℤ), by simp [mul_smul, smul_sub, refl_wt, h, e, add_smul, add_assoc, Int.cast_smul_eq_zsmul]⟩

variable (C) in
def walled : Subalgebra ℂ (Frac ι) where
  carrier := {c | ∃ l : List C.AffRoot, (l.map root).prod * c ∈ polys ι}
  algebraMap_mem' c := ⟨[], by simp⟩
  mul_mem' := fun ⟨l, p⟩ ⟨k, q⟩ => ⟨l ++ k, by convert mul_mem p q using 1; simp; ring⟩
  add_mem' := fun ⟨l, p⟩ ⟨k, q⟩ => ⟨l ++ k, by
    have m (l : List C.AffRoot) : (l.map root).prod ∈ polys ι := list_prod_mem (by simpa using fun a _ => mem_polys (root_mem a))
    convert add_mem (mul_mem p (m k)) (mul_mem q (m l)) using 1; simp; ring⟩

theorem mem_walled (h : r ∈ polys ι) : r ∈ walled C := ⟨[], by simpa⟩

theorem div_mem_walled (h : r ∈ walled C) (a : C.AffRoot) : r / root a ∈ walled C := div_eq_mul_inv r _ ▸ mul_mem h ⟨[a], by simp⟩

theorem mem_of_apart {x y : C.AffWeyl} (ne : y ≠ x) (far : ∀ b : C.AffRoot, y ≠ x * b.refl) (m : c ∈ walled C)
    (h : ∀ μ, (y⁻¹ • wt μ - x⁻¹ • wt μ) * c ∈ forms ι (d + 1)) : c ∈ forms ι d := by
  have lin (μ) : y⁻¹ • wt μ - x⁻¹ • wt μ ∈ forms ι 1 := sub_mem (smul_mem_forms _ (wt_mem μ)) (smul_mem_forms _ (wt_mem μ))
  obtain ⟨μ, k⟩ := not_forall.1 (mt (eq_one_of_smul (z := x * y⁻¹)) (by simpa [mul_inv_eq_one] using ne.symm))
  refine mem_forms_of_mul ?_ (lin μ) (fun e => k (by simp [mul_smul, sub_eq_zero.1 e])) (h μ)
  obtain ⟨l, m⟩ := m
  induction l with
  | nil => simpa using m
  | cons b l ih =>
    obtain ⟨μ, k⟩ := not_forall.1 (mt (eq_refl (z := x * y⁻¹) (b := x • b)) (by
      have := far b
      rintro (e | e) <;> simp only [AffRoot.refl_smul, mul_assoc, mul_right_inj, mul_inv_eq_one, inv_eq_iff_eq_inv] at e <;> simp_all))
    refine ih (mem_of_coprime (a := b) (lin μ) (fun z e => k ⟨z, by simp [mul_smul, eq_add_of_sub_eq' e]⟩) (by simpa [mul_assoc] using m) ?_)
    rw [mul_left_comm]
    exact mul_mem (list_prod_mem (by simpa using fun a _ => mem_polys (root_mem a))) (mem_polys (h μ))

end ArthurParameters.Satake
