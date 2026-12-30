import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantDerivatives
variable {n : ℕ} {R Γ Λ ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem deriv_prod (ξ : Derivation ℤ R R) (s : Finset ι) (f : ι → R) :
    ξ (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, if j = i then ξ (f j) else f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ξ.leibniz, ih, add_comm, smul_eq_mul,
      smul_eq_mul, Finset.mul_sum, if_pos rfl, mul_comm]
    congr 1
    · exact congrArg _ (Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; exact ha hj)).symm)
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert ha, if_neg (by rintro rfl; exact ha hj)]

theorem deriv_det (ξ : Derivation ℤ R R) (M : Matrix ι ι R) :
    ξ M.det = ∑ k, (M.updateCol k fun j => ξ (M j k)).det := by
  simp only [Matrix.det_apply', map_sum, ξ.leibniz, ξ.map_intCast, smul_eq_mul, mul_zero, add_zero, deriv_prod,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  by_cases h : j = k <;> simp [h]

theorem deriv_det_scale (ξ : Derivation ℤ R R) (M : Matrix ι ι R) (w : ι → R) (h : ∀ j k, ξ (M j k) = w k * M j k) :
    ξ M.det = (∑ k, w k) * M.det := by
  rw [deriv_det, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun j => ξ (M j k)) = w k • fun j => M j k from funext fun j => h j k, Matrix.det_updateCol_smul,
    Matrix.updateCol_eq_self]

theorem deriv_rel (ξ : Derivation ℤ R R) (c : Γ → ι → R) (g : Option ι → Γ) (w : ι → R)
    (h : ∀ j a, ξ (c (g j) a) = w a * c (g j) a) (i : Option ι) : ξ (rel c g i) = (∑ a, w a) * rel c g i := by
  unfold rel
  rw [deriv_det_scale ξ _ fun a => a.elim 0 w]
  · simp
  · rintro j (_ | a)
    · by_cases h : j = i <;> simp [h]
    · exact h j a

theorem map_rel {S : Type} [CommRing S] (f : R →+* S) (c : Γ → ι → R) (g : Option ι → Γ) (i : Option ι) :
    f (rel c g i) = rel (fun g a => f (c g a)) g i := by
  unfold rel
  rw [f.map_det]
  congr 1
  ext j (_ | a) <;> simp

theorem sum_rel_mul_eq_det (c : Γ → ι → R) (g : Option ι → Γ) (v : Option ι → R) :
    ∑ i, rel c g i * v i = (Matrix.of fun j (a : Option ι) => a.elim (v j) (c (g j))).det := by
  let M : Matrix (Option ι) (Option ι) R := Matrix.of fun j a => a.elim 0 (c (g j))
  have H : ∀ v : Option ι → R, (Matrix.of fun j (a : Option ι) => a.elim (v j) (c (g j))).det = M.cramer v none := by
    intro v
    rw [Matrix.cramer_apply]
    congr 1
    ext j (_ | a) <;> simp [M]
  simp only [rel, H]
  rw [M.cramer.pi_apply_eq_sum_univ v, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm, eq_comm]

theorem det_ne_zero [IsDomain R] (M : Matrix ι ι R) {δ : R} (hδ : δ ≠ 0)
    (h : ∀ i, ∃ ξ : Derivation ℤ R R, ∀ j k, ξ (M j k) = δ * Matrix.single i i 1 j k) : M.det ≠ 0 := by
  have H : ∀ s : Finset ι, (Matrix.of fun j k => if k ∈ s then M j k else (1 : Matrix ι ι R) j k).det ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert (by simp : (1 : Matrix ι ι R).det ≠ 0)
      ext; simp
    | insert i s hi ih =>
      intro h0
      obtain ⟨ξ, hξ⟩ := h i
      have := congrArg ξ h0
      rw [deriv_det, map_zero, Finset.sum_eq_single i] at this
      · apply mul_ne_zero hδ ih
        rw [← this]
        conv_lhs => rw [← Matrix.updateCol_eq_self (Matrix.of _) i, ← Matrix.det_updateCol_smul]
        congr 1
        ext j k
        by_cases hk : k = i
        · simp [hk, hi, hξ, Matrix.single, Matrix.one_apply, eq_comm]
        · simp [hk]
      · intro k _ hk
        refine Matrix.det_eq_zero_of_column_eq_zero k fun j => ?_
        by_cases hs : k ∈ s <;> by_cases hj : j = k <;> simp [hk, hk.symm, hs, hξ, hj, Matrix.single]
      · simp
  convert H Finset.univ
  ext; simp

def der (ξ : Derivation ℤ R R) (a : Cone n (0 : R)) : Cone n (0 : R) := ⟨Matrix.of fun i k => ξ (a.m i k)⟩
@[simp] theorem der_m (ξ : Derivation ℤ R R) (a : Cone n (0 : R)) (i k) : (der ξ a).m i k = ξ (a.m i k) := rfl
@[simp] theorem der_one (ξ : Derivation ℤ R R) : der ξ (1 : Cone n (0 : R)) = 0 := by
  ext i k; by_cases h : i = k <;> simp [h]
theorem der_mul (ξ : Derivation ℤ R R) (a b : Cone n (0 : R)) : der ξ (a * b) = der ξ a * b + a * der ξ b := by
  ext i k
  simp only [der_m, Cone.mul_m, Cone.add_m, Matrix.add_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coneStructureConst
  split_ifs
  · simp
  · simp; ring
theorem der_prod_eq_zero (ξ : Derivation ℤ R R) (y : Λ → Cone n (0 : R)) (w : List Λ) (h : ∀ a ∈ w, der ξ (y a) = 0) :
    der ξ (w.map y).prod = 0 := by
  induction w with
  | nil => simp
  | cons a w ih => simp_all [der_mul]

def rho : Cone n (0 : R) →* Matrix (Fin n) (Fin n) R where
  toFun a := a.m.submatrix Fin.castSucc Fin.castSucc
  map_one' := by ext; simp [Matrix.one_apply]
  map_mul' a b := by ext; simp [Cone.mul_m, Matrix.mul_apply, Fin.sum_univ_castSucc, coneStructureConst, Same]
theorem rho_apply (a : Cone n (0 : R)) (i k) : rho a i k = a.m i.castSucc k.castSucc := rfl
theorem mul_last (a b : Cone n (0 : R)) :
    (a * b).m (Fin.last n) (Fin.last n) = a.m (Fin.last n) (Fin.last n) * b.m (Fin.last n) (Fin.last n) := by
  simp [Cone.mul_m, Fin.sum_univ_castSucc, coneStructureConst, Same]

theorem reg_ne_zero [IsDomain R] (y : Λ → Cone n (0 : R)) {δ : R} (hδ : δ ≠ 0)
    (h : ∀ Y : Λ → Full n → R, ∃ ξ : Derivation ℤ R R, ∀ a i k, ξ ((y a).m i k) = δ * Y a (i, k))
    {a : Λ} {w : List Λ} (ha : a ∉ w) : (y a * (w.map y).prod).reg ≠ 0 := by
  classical
  have H : ∀ a (Z : Matrix (Fin n) (Fin n) R), ∃ ξ : Derivation ℤ R R, (∀ b ≠ a, der ξ (y b) = 0) ∧
      rho (der ξ (y a)) = δ • Z ∧ (der ξ (y a)).m (Fin.last n) (Fin.last n) = 0 := fun a Z => by
    obtain ⟨ξ, hξ⟩ := h fun b c => if b = a then
      Fin.lastCases (motive := fun _ => R) 0 (fun i => Fin.lastCases (motive := fun _ => R) 0 (Z i) c.2) c.1 else 0
    refine ⟨ξ, fun b hb => ?_, ?_, ?_⟩
    · ext; simp [hξ, hb]
    · ext; simp [rho_apply, hξ]
    · simp [hξ]
  have h1 : ∀ a, (rho (y a)).det ≠ 0 := fun a => det_ne_zero _ hδ fun i => by
    obtain ⟨ξ, -, hξ, -⟩ := H a (Matrix.single i i 1)
    exact ⟨ξ, fun j k => congrFun₂ hξ j k⟩
  have h2 : ∀ w : List Λ, (rho (w.map y).prod).det ≠ 0 := fun w => by
    induction w with
    | nil => simp
    | cons a w ih => simpa using ⟨h1 a, ih⟩
  refine det_ne_zero _ (mul_ne_zero hδ (h2 w)) fun i => ?_
  obtain ⟨ξ, h3, h4, h5⟩ := H a (Matrix.single i i 1 * (rho (w.map y).prod).adjugate)
  have h6 : der ξ (y a * (w.map y).prod) = der ξ (y a) * (w.map y).prod := by
    rw [der_mul, der_prod_eq_zero ξ y w fun b hb => h3 b (by rintro rfl; exact ha hb), mul_zero, add_zero]
  have h7 : ξ ((y a * (w.map y).prod).m (Fin.last n) (Fin.last n)) = 0 := by
    rw [← der_m, h6, mul_last, h5, zero_mul]
  have h8 := congrArg rho h6
  rw [map_mul, h4, Matrix.smul_mul, mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, mul_one, smul_smul] at h8
  refine ⟨ξ, fun j k => Eq.trans ?_ (congrFun₂ h8 j k)⟩
  by_cases hj : j = k <;> simp [hj, h7, rho_apply]

variable (𝒟 : Fields R) (M : Submonoid R) (S : Type) [CommRing S] [Algebra R S] [IsLocalization M S]

include M in
theorem exists_extension (ξ : Derivation ℤ R R) :
    ∃ ξ' : Derivation ℤ S S, ∀ r, ξ' (algebraMap R S r) = algebraMap R S (ξ r) := by
  let f : R →+* TrivSqZeroExt S S :=
    { toFun r := .inl (algebraMap R S r) + .inr (algebraMap R S (ξ r))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' a b := by ext <;> simp [Algebra.smul_def]
      map_mul' a b := by ext <;> simp [Algebra.smul_def, mul_comm, TrivSqZeroExt.algebraMap_eq_inl] }
  have hf : ∀ d : M, IsUnit (f d) := fun d =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [f] using IsLocalization.map_units S d)
  obtain ⟨F, hF⟩ : ∃ F : S →+* TrivSqZeroExt S S, ∀ r, F (algebraMap R S r) = f r :=
    ⟨IsLocalization.lift hf, IsLocalization.lift_eq hf⟩
  have h1 : ∀ s, (F s).fst = s := RingHom.congr_fun
    (IsLocalization.ringHom_ext M (j := (TrivSqZeroExt.fstHom S S S).toRingHom.comp F) (k := .id S) (by ext; simp [hF, f]))
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom S S).toAddMonoidHom.comp F.toAddMonoidHom).toIntLinearMap
    fun a b => ?_, fun r => ?_⟩
  · change (F (a * b)).snd = a * (F b).snd + b * (F a).snd
    simp [h1, mul_comm]
  · change (F _).snd = _
    simp [hF, f, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]

def locFields : Fields S where
  S :=
    { carrier := {ξ' | ∃ d ∈ M, ∃ ξ ∈ 𝒟.S, ∀ r, algebraMap R S (ξ r) = algebraMap R S d * ξ' (algebraMap R S r)}
      zero_mem' := ⟨1, M.one_mem, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro ξ' η' ⟨d, hd, ξ, hξ, h⟩ ⟨d', hd', η, hη, h'⟩
        refine ⟨d * d', mul_mem hd hd', d' • ξ + d • η, add_mem (𝒟.S.smul_mem _ hξ) (𝒟.S.smul_mem _ hη), fun r => ?_⟩
        simp [h, h']; ring
      smul_mem' := by
        rintro c ξ' ⟨d, hd, ξ, hξ, h⟩
        obtain ⟨⟨b, u⟩, hu⟩ := IsLocalization.surj M c
        refine ⟨d * u, mul_mem hd u.2, b • ξ, 𝒟.S.smul_mem _ hξ, fun r => ?_⟩
        simp only at hu
        simp [h, ← hu]; ring }
  lie_mem := by
    rintro ξ' ⟨d, hd, ξ, hξ, h⟩ η' ⟨d', hd', η, hη, h'⟩
    refine ⟨(d * d') ^ 2, pow_mem (mul_mem hd hd') 2, (d * d') • ⁅ξ, η⁆ - (d * ξ d') • η + (d' * η d) • ξ,
      add_mem (sub_mem (𝒟.S.smul_mem _ (𝒟.lie_mem _ hξ _ hη)) (𝒟.S.smul_mem _ hη)) (𝒟.S.smul_mem _ hξ), fun r => ?_⟩
    simp [Derivation.commutator_apply, h, h']; ring

variable [Monoid Γ] {𝒟 M}

theorem effaced_loc [IsDomain R] (hM : 0 ∉ M) {x : ConeRepresentation n Γ R} {X μ s} (H : Effaced 𝒟 x X μ s) :
    Effaced (locFields 𝒟 M S) (x.push (algebraMap R S)) X μ (algebraMap R S s) := by
  rintro ξ' ⟨d, hd, ξ, hξ, h⟩ β γ hs
  obtain ⟨b, c, u, hb, hc⟩ := IsLocalization.surj₂ M S β γ
  have := H (u.1 • ξ) (𝒟.S.smul_mem _ hξ) (d * b) (d * c) fun g hg i k => by
    apply IsLocalization.injective S (le_nonZeroDivisors_of_noZeroDivisors hM)
    have := hs g hg i k
    simp only [ConeRepresentation.push_m, Matrix.map_apply] at this
    simp only [Derivation.smul_apply, smul_eq_mul, map_mul, h, this]
    split_ifs <;> simp only [map_mul, map_zero, ← hb, ← hc] <;> ring
  have := congrArg (algebraMap R S) this
  simp only [Derivation.smul_apply, smul_eq_mul, map_mul, h, map_add, map_natCast, ← hb, ← hc] at this
  apply ((IsLocalization.map_units S u).mul (IsLocalization.map_units S ⟨d, hd⟩)).mul_left_cancel
  linear_combination this

theorem indep_loc [Finite Λ] {x : ConeRepresentation n Γ R} {ℓ : Λ → Γ} {δ : R} (hδ : δ ∈ M) (H : Indep 𝒟 x ℓ δ) :
    Indep (locFields 𝒟 M S) (x.push (algebraMap R S)) ℓ 1 := fun Y => by
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite M fun p : Λ × Full n => Y p.1 p.2
  choose Z hZ using hu
  obtain ⟨ξ, hξ, h⟩ := H fun a c => Z (a, c)
  obtain ⟨ξ', h'⟩ := exists_extension M S ξ
  obtain ⟨v, hv⟩ := ((IsLocalization.map_units S ⟨δ, hδ⟩).mul (IsLocalization.map_units S u)).exists_left_inv
  refine ⟨v • ξ', Submodule.smul_mem _ _ ⟨1, M.one_mem, ξ, hξ, by simp [h']⟩, fun a c => ?_⟩
  change v * ξ' (algebraMap R S (full x (ℓ a) c)) = _
  rw [h', h, map_mul, hZ, Algebra.smul_def]
  linear_combination Y a c * hv

end ArtinAllFields.EisensteinLadder.DeterminantDerivatives
