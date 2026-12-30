import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Defs

namespace ArthurParameters.Spectator.Herm

open Function Module Polynomial

noncomputable section

variable {k R : Type} [Field k] {q : ℕ} [CommRing R] [Algebra k R] {i j : ℤ} {f : Herm k q}

variable (k q) in
theorem equation : y k q ^ q + y k q = u k q ^ (q + 1) := by
  have := AdjoinRoot.eval₂_root (X ^ (q + 1) - C (X ^ q + X) : k[X][X])
  rw [eval₂_sub, eval₂_C, eval₂_X_pow, sub_eq_zero, map_add (AdjoinRoot.of _), map_pow (AdjoinRoot.of _)] at this
  exact this.symm

theorem exists_lift {a b : R} (h : b ^ q + b = a ^ (q + 1)) : ∃ φ : Herm k q →ₐ[k] R, φ (u k q) = a ∧ φ (y k q) = b :=
  ⟨AdjoinRoot.liftAlgHom _ (aeval b) a (by rw [eval₂_sub, eval₂_C]; simp [h]), AdjoinRoot.liftAlgHom_root .., (AdjoinRoot.liftAlgHom_of ..).trans (aeval_X b)⟩

variable (k q) in
theorem exists_basis : ∃ b : Basis (ℕ × Fin (q + 1)) k (Herm k q), ∀ i, b i = u k q ^ i.2.1 * y k q ^ i.1 := by
  change ∃ b : Basis (ℕ × Fin (q + 1)) k (AdjoinRoot (X ^ (q + 1) - C (X ^ q + X) : k[X][X])), ∀ i, b i = AdjoinRoot.root _ ^ i.2.1 * AdjoinRoot.of _ X ^ i.1
  let B := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (X ^ q + X : k[X]) q.succ_ne_zero)
  refine ⟨(basisMonomials k).smulTower (B.basis.reindex (finCongr natDegree_X_pow_sub_C)), fun i => (Basis.smulTower_apply ..).trans ?_⟩
  rw [Basis.reindex_apply, B.basis_eq_pow, coe_basisMonomials, Algebra.smul_def, mul_comm]
  simp only [monomial_one_right_eq_X_pow]
  exact congrArg _ (map_pow ..)

variable (k q) in
def basis := (exists_basis k q).choose

theorem basis_apply (i) : basis k q i = u k q ^ i.2.1 * y k q ^ i.1 := (exists_basis k q).choose_spec i

theorem isDomain (h : 2 ≤ q) : IsDomain (Herm k q) := by
  refine AdjoinRoot.isDomain_of_prime (Irreducible.prime ?_)
  have m := monic_X_pow_sub_C (X ^ q + X : k[X]) q.succ_ne_zero
  have P := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := k))
  refine (m.isEisensteinAt_of_mem_of_notMem P.ne_top (fun {n} l => ?_) ?_).irreducible P m.isPrimitive (by rw [natDegree_X_pow_sub_C]; omega)
  · rw [natDegree_X_pow_sub_C] at l
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_C, coeff_X_pow, ite_eq_right l.ne, X_dvd_iff]
    split_ifs <;> simp
    omega
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_C, X_pow_dvd_iff]
    exact fun e => by simpa [show 1 ≠ q by omega] using e 1

theorem monomial_mem {a b : ℕ} (h : a + b ≤ j) : u k q ^ a * y k q ^ b ∈ F k q j := Submodule.subset_span ⟨a, b, h, rfl⟩

theorem F_le {W : Submodule k (Herm k q)} (h : ∀ a b : ℕ, a + b ≤ j → u k q ^ a * y k q ^ b ∈ W) : F k q j ≤ W :=
  Submodule.span_le.2 fun _ ⟨a, b, l, e⟩ => e ▸ h a b l

theorem mono : Monotone (F k q) := fun _ _ l => F_le fun _ _ h => monomial_mem (h.trans l)

theorem one_mem (h : 0 ≤ j) : 1 ∈ F k q j := by simpa using monomial_mem (k := k) (q := q) (a := 0) (b := 0) h
theorem u_mem : u k q ∈ F k q 1 := by simpa using monomial_mem (k := k) (q := q) (a := 1) (b := 0) le_rfl
theorem y_mem : y k q ∈ F k q 1 := by simpa using monomial_mem (k := k) (q := q) (a := 0) (b := 1) le_rfl

theorem neg (h : j < 0) : F k q j = ⊥ := eq_bot_iff.2 (F_le fun _ _ _ => by omega)

instance : SetLike.GradedMonoid (F k q) where
  one_mem := one_mem le_rfl
  mul_mem i j f g hf hg := F_le (W := (F k q (i + j)).comap (.mulRight k g)) (fun a b l =>
    F_le (W := (F k q (i + j)).comap (.mulLeft k (u k q ^ a * y k q ^ b))) (fun c d l' => by
      simpa [pow_add, mul_assoc, mul_left_comm] using monomial_mem (k := k) (q := q) (a := a + c) (b := b + d) (j := i + j) (by omega)) hg) hf

theorem exhaustive (f : Herm k q) : ∃ j, f ∈ F k q j := (Submodule.mem_iSup_of_directed _ mono.directed_le).1 <|
  Submodule.span_le.2 (Set.forall_mem_range.2 fun i => basis_apply (k := k) i ▸ Submodule.mem_iSup_of_mem _ (monomial_mem le_rfl)) ((basis k q).mem_span f)

@[elab_as_elim] theorem induction {P : Herm k q → Prop} (const : ∀ c, P (algebraMap k _ c)) (u : P (u k q)) (y : P (y k q))
    (add : ∀ f g, P f → P g → P (f + g)) (mul : ∀ f g, P f → P g → P (f * g)) (f : Herm k q) : P f :=
  let A : Subalgebra k (Herm k q) := { carrier := {f | P f}, mul_mem' := mul _ _, add_mem' := add _ _, algebraMap_mem' := const }
  F_le (W := A.toSubmodule) (fun a b _ => A.mul_mem (A.pow_mem u a) (A.pow_mem y b)) (exhaustive f).choose_spec

theorem ringHom_ext {R : Type} [CommRing R] {φ ψ : Herm k q →+* R} (const : ∀ c, φ (algebraMap k _ c) = ψ (algebraMap k _ c))
    (u : φ (u k q) = ψ (u k q)) (y : φ (y k q) = ψ (y k q)) : φ = ψ :=
  RingHom.ext (induction const u y (by simp +contextual) (by simp +contextual))

theorem repr_y_mul (f : Herm k q) (i : ℕ × Fin (q + 1)) : (basis k q).repr (y k q * f) (i.1 + 1, i.2) = (basis k q).repr f i := by
  refine LinearMap.congr_fun ((basis k q).ext (f₁ := (basis k q).coord _ ∘ₗ .mulLeft k (y k q)) (f₂ := (basis k q).coord i) fun l => ?_) f
  have : y k q * basis k q l = basis k q (l.1 + 1, l.2) := by rw [basis_apply, basis_apply]; ring
  simp [this, Finsupp.single_apply, Prod.ext_iff]

instance (n : ℕ) : Module.Finite k (Herm k q ⧸ Ideal.span {y k q ^ n}) := by
  let π := (Ideal.Quotient.mkₐ k (Ideal.span {y k q ^ n})).toLinearMap
  refine ⟨Submodule.fg_def.2 ⟨.range fun i : Fin n × Fin (q + 1) => π (basis k q (i.1, i.2)), Set.finite_range _,
    Submodule.eq_top_iff'.2 (Ideal.Quotient.mk_surjective.forall.2 fun f => ?_)⟩⟩
  refine (Submodule.mem_comap (f := π)).1 <| Submodule.span_le.2 (Set.forall_mem_range.2 fun i => ?_) ((basis k q).mem_span f)
  obtain l | l := lt_or_ge i.1 n
  · exact Submodule.subset_span ⟨(⟨_, l⟩, i.2), rfl⟩
  · have : π (basis k q i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (basis_apply (k := k) i ▸ (pow_dvd_pow _ l).mul_left _))
    simp [this]

variable [NeZero q]

theorem F_eq : F k q j = .span k (basis k q '' {i | (i.2.1 + i.1 : ℤ) ≤ j}) := by
  refine le_antisymm (F_le fun a => ?_) (Submodule.span_le.2 (Set.forall_mem_image.2 fun i h => basis_apply (k := k) i ▸ monomial_mem h))
  induction a using Nat.strong_induction_on with | _ a ih =>
  intro b h
  obtain l | l := lt_or_ge a (q + 1)
  · exact Submodule.subset_span ⟨(b, ⟨a, l⟩), h, basis_apply _⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l
  have := NeZero.pos q
  convert add_mem (ih a (by omega) (b + q) (by omega)) (ih a (by omega) (b + 1) (by omega)) using 1
  rw [pow_add, ← equation]
  ring

theorem mem_F : f ∈ F k q j ↔ ∀ i, (basis k q).repr f i ≠ 0 → (i.2.1 + i.1 : ℤ) ≤ j := by
  simp only [F_eq, Basis.mem_span_image, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred]

theorem saturated : y k q * f ∈ F k q (j + 1) ↔ f ∈ F k q j :=
  ⟨fun h => mem_F.2 fun i n => by have := mem_F.1 h _ ((repr_y_mul f i).trans_ne n); simp only at this; omega,
    fun h => add_comm 1 j ▸ SetLike.mul_mem_graded y_mem h⟩

theorem large (l : q ≤ j) (h : f ∈ F k q (j + 1)) : ∃ g ∈ F k q j, f - y k q * g ∈ F k q j := by
  suffices f ∈ F k q j ⊔ (F k q j).map (.mulLeft k (y k q)) by
    obtain ⟨a, ha, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
    exact ⟨g, hg, by simpa⟩
  refine Submodule.span_le.2 (Set.forall_mem_image.2 ?_) (F_eq.le h)
  rintro ⟨_ | b, a⟩ (h : (_ : ℤ) ≤ _) <;> rw [basis_apply] <;> simp only at h ⊢
  · exact Submodule.mem_sup_left (monomial_mem (by omega))
  · exact Submodule.mem_sup_right ⟨_, monomial_mem (a := a) (b := b) (by omega), by rw [LinearMap.mulLeft_apply]; ring⟩

theorem le_span (n : ℕ) : F k q n ≤ .span k (.range fun i : Fin (n + 1) × Fin (q + 1) => basis k q (i.1, i.2)) :=
  F_eq.trans_le <| Submodule.span_mono <| Set.forall_mem_image.2 fun i (h : (_ : ℤ) ≤ _) => ⟨(⟨i.1, by omega⟩, i.2), rfl⟩

theorem fg (j : ℤ) : (F k q j).FG := (Submodule.fg_span (Set.finite_range _)).of_le ((mono j.self_le_toNat).trans (le_span _))

instance (j : ℤ) : Module.Finite k (F k q j) := Module.Finite.iff_fg.2 (fg j)

theorem finrank_le (n : ℕ) : finrank k (F k q n) ≤ (n + 1) * (q + 1) :=
  have := Module.Finite.span_of_finite k (Set.finite_range fun i : Fin (n + 1) × Fin (q + 1) => basis k q (i.1, i.2))
  (Submodule.finrank_mono (le_span n)).trans ((finrank_range_le_card _).trans (by simp))

theorem lt_finrank (n : ℕ) : n < finrank k (F k q n) := by
  have := (basis k q).linearIndependent.comp (fun i : Fin (n + 1) => (i.1, 0)) fun _ _ e => Fin.ext congr(($e).1)
  exact ((finrank_span_eq_card this).trans (Fintype.card_fin _)).ge.trans <| Submodule.finrank_mono <| Submodule.span_le.2 <|
    Set.forall_mem_range.2 fun i => F_eq.ge (Submodule.subset_span ⟨_, by simpa using i.is_le, rfl⟩)

theorem eq_zero_of_dvd {n : ℕ} (h : f ∈ F k q j) (l : j < n) (d : y k q ^ n ∣ f) : f = 0 := by
  obtain ⟨g, rfl⟩ := d
  induction n generalizing j with
  | zero => exact (neg l).le h
  | succ n ih => rw [pow_succ', mul_assoc] at h ⊢; rw [ih (j := j - 1) (by omega) (saturated.1 (by simpa)), mul_zero]

end

end ArthurParameters.Spectator.Herm
