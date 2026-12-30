import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open PowerSeries
variable {B A Q E : Type} [CommRing B] [CommRing A] [CommRing Q] [Ring E] [Algebra B E]

theorem central (a : B⟦X⟧) (e : E⟦X⟧) : a.map (algebraMap B E) * e = e * a.map (algebraMap B E) := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp [Algebra.commutes]

open Polynomial in
theorem exists_adj {k : E} (h : IsIntegral B k) (c y : B) : ∃ (n : ℕ) (h : B) (H : E),
    (algebraMap B E c - y • k) * H = algebraMap B E (c ^ n + y * h) ∧ H * (algebraMap B E c - y • k) = algebraMap B E (c ^ n + y * h) := by
  obtain ⟨P, m, z⟩ := h
  have z' : Polynomial.aeval (y • k) (P.scaleRoots y) = 0 := by
    rw [Algebra.smul_def, Polynomial.aeval_def, scaleRoots_eval₂_mul_of_commute _ _ _ (Algebra.commutes _ _) fun _ _ => Algebra.commutes _ _, z, mul_zero]
  obtain ⟨h, e⟩ : y ∣ (P.scaleRoots y).eval c - c ^ P.natDegree := by
    rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, coeff_scaleRoots_natDegree, m, one_mul, add_sub_cancel_right]
    exact Finset.dvd_sum fun i l => by rw [coeff_scaleRoots]; exact ((dvd_pow_self y (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 l))).mul_left _).mul_right _
  obtain ⟨H, d⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := P.scaleRoots y)
  have l : (Polynomial.C c - .X) * H = .C ((P.scaleRoots y).eval c) - P.scaleRoots y := by linear_combination d
  refine ⟨P.natDegree, h, Polynomial.aeval (y • k) H, ?_⟩
  rw [← e, add_sub_cancel]
  exact ⟨by simpa only [map_mul, map_sub, z', sub_zero, Polynomial.aeval_C, Polynomial.aeval_X] using congrArg (Polynomial.aeval (y • k)) l,
    by simpa only [map_mul, map_sub, z', sub_zero, Polynomial.aeval_C, Polynomial.aeval_X] using congrArg (Polynomial.aeval (y • k)) ((mul_comm _ _).trans l)⟩

def Divides (φ : E⟦X⟧) (d : B⟦X⟧) : Prop := ∃ H, φ * H = d.map (algebraMap B E) ∧ H * φ = d.map (algebraMap B E)

theorem exists_res {N : Submodule B E} (fg : N.FG) {k e : E} (m : k ∈ N) (st : ∀ e, ∀ x ∈ N, k * e * x ∈ N) (c q : B) (un : IsUnit (1 - q • e)) :
    ∃ (n : ℕ) (h : B⟦X⟧), Divides (C (c • 1 - q • (k + c • e)) - X * C (k + c • e)) (C c ^ n + (C q + X) * h) := by
  let _ : Algebra B⟦X⟧ E⟦X⟧ := (PowerSeries.map (algebraMap B E)).toAlgebra' central
  have sm (a : B⟦X⟧) (x : E⟦X⟧) : a • x = a.map (algebraMap B E) * x := rfl
  obtain ⟨G, hG⟩ : IsUnit (1 - (C q + X) • C e) := isUnit_iff_constantCoeff.2 (by simpa [sm, Algebra.smul_def q] using un)
  have int (g : E⟦X⟧) : IsIntegral B⟦X⟧ (C k * g) := by
    obtain ⟨s, rfl⟩ := fg
    let M := Submodule.span B⟦X⟧ (C '' (s : Set E))
    have mem (φ : E⟦X⟧) (h : ∀ n, coeff n φ ∈ Submodule.span B (s : Set E)) : φ ∈ M := by
      choose a _ h using fun n => Submodule.mem_span_finset.1 (h n)
      have : φ = ∑ x ∈ s, mk (a · x) • C x := by ext n; simp [sm, ← h n, ← Algebra.smul_def]
      exact this ▸ sum_mem fun x m => M.smul_mem _ (Submodule.subset_span ⟨x, m, rfl⟩)
    have : Module.Finite B⟦X⟧ M := .span_of_finite _ (s.finite_toSet.image _)
    have le : M ≤ M.comap (LinearMap.mulLeft B⟦X⟧ (C k * g)) := Submodule.span_le.2 <| Set.forall_mem_image.2 fun x m => mem _ fun n => by
      simpa only [LinearMap.mulLeft_apply, coeff_mul_C, coeff_C_mul] using st _ x (Submodule.subset_span m)
    obtain ⟨L, hL⟩ : ∃ L : Module.End B⟦X⟧ M, ∀ v, (L v).1 = C k * g * v := ⟨LinearMap.restrict _ le, fun _ => rfl⟩
    obtain ⟨P, mo, z⟩ := LinearMap.exists_monic_and_aeval_eq_zero B⟦X⟧ L
    have ev (P : Polynomial B⟦X⟧) (v) : (Polynomial.aeval L P v).1 = Polynomial.aeval (C k * g) P * v := by
      induction P using Polynomial.induction_on generalizing v with
      | C a => simp only [Polynomial.aeval_C]; rfl
      | add a b x y => simp [x, y, add_mul]
      | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, Module.End.mul_apply, h]; simp only [Polynomial.aeval_X, hL, mul_assoc]
    have := ev P ⟨C k, mem _ fun n => by rw [coeff_C]; split_ifs; exacts [m, zero_mem _]⟩
    refine ⟨P * .X, mo.mul Polynomial.monic_X, ?_⟩
    rw [← Polynomial.aeval_def, map_mul, Polynomial.aeval_X, ← mul_assoc, ← this, z]; exact zero_mul g
  obtain ⟨n, h, H, l, r⟩ := exists_adj (int ↑G⁻¹) (C c) (C q + X)
  have eq : C (c • 1 - q • (k + c • e)) - X * C (k + c • e) = (algebraMap B⟦X⟧ E⟦X⟧ (C c) - (C q + X) • (C k * G⁻¹.val)) * G.val := by
    have a (b : B) (x : E) : C (b • x) = C b • C x := by simp [sm, Algebra.smul_def b]
    have b (x : E⟦X⟧) : X * x = (X : B⟦X⟧) • x := by simp [sm]
    rw [sub_mul, smul_mul_assoc, G.inv_mul_cancel_right, ← Algebra.smul_def, hG]
    simp only [map_sub, map_add, a, b, map_one, map_mul, smul_sub, smul_add, add_smul, smul_smul, mul_comm (C c)]; abel
  refine ⟨n, h, G⁻¹.val * H, ?_, ?_⟩
  · rw [eq, mul_assoc, G.mul_inv_cancel_left]; exact l
  · rw [eq, mul_assoc, ← mul_assoc H, r, Algebra.commutes, G.inv_mul_cancel_left]; rfl

theorem Divides.trans {φ : E⟦X⟧} {d d' : B⟦X⟧} : Divides φ d → d ∣ d' → Divides φ d' := by
  rintro ⟨H, l, r⟩ ⟨a, rfl⟩
  exact ⟨H * a.map (algebraMap B E), by rw [← mul_assoc, l, map_mul], by rw [mul_assoc, central, ← mul_assoc, r, map_mul]⟩

theorem Divides.map {E' : Type} [Ring E'] [Algebra Q E'] {φ : E⟦X⟧} {d : B⟦X⟧} (h : Divides φ d) (x : B →+* Q) (ρ : E →+* E') (e : ∀ b, ρ (algebraMap B E b) = algebraMap Q E' (x b)) :
    Divides (φ.map ρ) (d.map x) := h.elim fun H h => ⟨H.map ρ, by rw [← map_mul, ← map_mul, h.1, h.2, and_self]; ext n; simp [e]⟩

theorem Divides.pow {V U : E} {m : ℕ} (h : Divides (C V - X * C U) (X ^ m : B⟦X⟧)) (c : Commute V U) : ∃ a, V ^ (m + 1) * a = V ^ m ∧ a * V ^ (m + 1) = V ^ m := by
  obtain ⟨H, l, r⟩ := h
  rw [map_pow, map_X] at l r
  rw [sub_mul, mul_assoc] at l
  rw [mul_sub, ← (commute_X _).eq, ← mul_assoc] at r
  have key (n) (le : n ≤ m) : V ^ (n + 1) * coeff n H = V ^ n * coeff n (X ^ m) ∧ coeff n H * V ^ (n + 1) = coeff n (X ^ m) * V ^ n := by
    induction n with
    | zero => exact ⟨by rw [← l]; simp, by rw [← r]; simp⟩
    | succ n ih =>
      replace ih := ih (by omega)
      rw [coeff_X_pow, if_neg (by omega), mul_zero, zero_mul] at ih
      constructor
      · rw [← l, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul, mul_sub, (c.pow_left _).left_comm, ih.1, mul_zero, sub_zero, ← mul_assoc, ← pow_succ]
      · rw [← r, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_mul_C, sub_mul, ← (c.pow_left _).right_comm, ih.2, zero_mul, sub_zero, mul_assoc, ← pow_succ']
  exact ⟨_, by simpa using key m le_rfl⟩

theorem dvd_X_pow [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing Q] [IsArtinianRing Q] (f : A →+* Q) {c q : A} (nu : ¬ IsUnit q) (un : IsUnit (f c)) (h : A⟦X⟧) :
    ∃ m : ℕ, (C c + (C q + X) * h).map f ∣ X ^ m := by
  simp only [← Ideal.mem_span_singleton]
  rw [← Ideal.mem_radical_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, pr⟩
  by_contra no
  have z (d) (m : d ∈ P) : ¬ IsUnit (constantCoeff d) := fun u => pr.ne_top (P.eq_top_of_isUnit_mem m (isUnit_iff_constantCoeff.2 u))
  have all (n) : ∀ d ∈ P, ¬ IsUnit (coeff n d) := by
    induction n with
    | zero => simpa using z
    | succ n ih =>
      intro d m
      have := sub_mem m (nilradical_le_prime P ((Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 (z d m)).map C))
      rw [sub_const_eq_shift_mul_X] at this
      simpa using ih _ ((pr.mem_or_mem this).resolve_right no)
  let I := (IsLocalRing.maximalIdeal Q).comap f
  have e (n) : Ideal.Quotient.mk I (coeff n (C c + (C q + X) * h)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (all n _ (le (Ideal.mem_span_singleton_self _)))
  have dv (k n : ℕ) : Ideal.Quotient.mk I q ^ k ∣ Ideal.Quotient.mk I (coeff n h) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      have := e (n + 1)
      simp only [add_mul, map_add, coeff_succ_C, coeff_C_mul, coeff_succ_X_mul, zero_add, map_mul] at this
      rw [eq_neg_of_add_eq_zero_right this, dvd_neg, pow_succ']; exact mul_dvd_mul_left _ (ih _)
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨k, nd⟩ := FiniteMultiplicity.of_not_isUnit (a := Ideal.Quotient.mk I q) (b := Ideal.Quotient.mk I c) (fun u => nu (this.1 _ u)) fun z => Ideal.Quotient.eq_zero_iff_mem.1 z un
  have := e 0
  simp only [add_mul, map_add, coeff_zero_C, coeff_C_mul, coeff_zero_X_mul, add_zero, map_mul] at this
  exact nd (by rw [eq_neg_of_add_eq_zero_left this, dvd_neg]; exact (dv _ _).mul_left _)

end ArtinAllFields.EF.An.RieszTheory
