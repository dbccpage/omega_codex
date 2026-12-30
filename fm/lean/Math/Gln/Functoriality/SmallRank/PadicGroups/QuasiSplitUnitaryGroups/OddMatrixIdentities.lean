import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {n : ℕ}
theorem mat_emb (h : EvenUnitaryGroup n A) : mat (emb h) = fromBlocks (mat h) 0 0 1 := rfl
theorem mat_oddLevi (a : GL (Fin n) A) : mat (mG a) = fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 := rfl
theorem mat_anisotropicUnitary (ε : unitary A) : mat (anisotropicDiagonalElement (n := n) ε) = fromBlocks 1 0 0 (diagonal fun _ => ε.1) := rfl
theorem mat_oddUnipotent (x : Fin n → A) (b h) : mat (uG x b h) = fromBlocks (fromBlocks 1 b 0 1)
    (fromRows (replicateCol Unit (-star x)) 0) (fromCols 0 (replicateRow Unit x)) 1 := rfl
theorem emb_injective : Function.Injective (emb : EvenUnitaryGroup n A → GG n A) := fun _ _ h =>
  unitaryGroup_ext_mat (fromBlocks_inj.1 (congrArg mat h)).1
theorem oddLevi_mul (a b : GL (Fin n) A) : mG (a * b) = mG a * mG b := by simp only [mG, map_mul]
theorem oddLevi_inv (a : GL (Fin n) A) : mG a⁻¹ = (mG a)⁻¹ := by simp only [mG, map_inv]
theorem oddLevi_one : mG (1 : GL (Fin n) A) = 1 := by simp only [mG, map_one]
theorem oddLevi_injective : Function.Injective (mG : GL (Fin n) A → GG n A) := emb_injective.comp evenLevi_injective
theorem form_entry (g : GG n A) (a c : OddUnitaryIndex n) :
    ∑ k, mat g a (.inl (.inr k)) * star (mat g c (.inl (.inl k))) +
    ∑ k, mat g a (.inl (.inl k)) * star (mat g c (.inl (.inr k))) +
    mat g a (.inr ()) * star (mat g c (.inr ())) = OddFormMatrix n A a c := by
  rw [← congrFun (congrFun (mat_form g) a) c]
  simp [mul_apply, Fintype.sum_sum_type, OddFormMatrix, EvenFormMatrix, one_apply]
theorem mem_range_emb {g : GG n A} : (∃ h, emb h = g) ↔ ∀ c, mat g (.inr ()) c = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inr ()) c := by
  refine ⟨by rintro ⟨h, rfl⟩ (c | c) <;> simp [mat_emb], fun h => ?_⟩
  have h12 : (mat g).toBlocks₁₂ = 0 := by
    ext a c; simpa [h, OddFormMatrix, toBlocks₁₂] using form_entry g (.inl a) (.inr ())
  have e : mat g = fromBlocks (mat g).toBlocks₁₁ 0 0 1 := by
    ext (a | a) (c | c)
    · rfl
    · exact congrFun (congrFun h12 a) c
    · simpa using h (.inl c)
    · simpa using h (.inr c)
  have := mat_form g
  rw [e] at this
  simp only [OddFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj] at this
  exact ⟨mkU evenFormMatrix_mul_self (mat g).toBlocks₁₁ (by simpa using this.1), unitaryGroup_ext_mat e.symm⟩
theorem emb_mem_unitaryRadical_iff {wt : EvenUnitaryIndex n → ℤ} {x : EvenUnitaryGroup n A} : emb x ∈ unitaryUnipotentRadical (OddFormMatrix n A) (wG wt) ↔ x ∈ unitaryUnipotentRadical (EvenFormMatrix n A) wt := by
  rw [mem_unitaryRadical_iff, mem_unitaryRadical_iff]
  refine ⟨fun h a c e => by simpa [mat_emb, one_apply] using h (.inl a) (.inl c) e, ?_⟩
  rintro h (a | a) (c | c) e
  · simpa [mat_emb, one_apply] using h a c e
  all_goals simp [mat_emb]
theorem emb_mem_oddUnitaryBorelRadical_iff {x : EvenUnitaryGroup n A} : emb x ∈ OddUnitaryBorelRadical n A ↔ x ∈ EvenUnitaryBorelRadical n A := emb_mem_unitaryRadical_iff
theorem oddLevi_mem_NG_iff {u : GL (Fin n) A} : mG u ∈ OddUnitaryBorelRadical n A ↔ UniT u := emb_mem_oddUnitaryBorelRadical_iff.trans evenLevi_mem_NH_iff
theorem oddUnipotent_congr₂ {x y : Fin n → A} {b c h h'} (e : x = y) (e' : b = c) : uG x b h = uG y c h' := by
  subst e e'; rfl
theorem oddUnipotent_inj {x y : Fin n → A} {b c h h'} (e : uG x b h = uG y c h') : x = y ∧ b = c :=
  ⟨funext fun j => congrFun (congrFun (congrArg mat e) (.inr ())) (.inl (.inr j)),
    Matrix.ext fun i j => congrFun (congrFun (congrArg mat e) (.inl (.inl i))) (.inl (.inr j))⟩
theorem oddUnipotent_condition_mul {x y : Fin n → A} {b c : Matrix (Fin n) (Fin n) A} (h : b + bᴴ = -vecMulVec (star x) x)
    (h' : c + cᴴ = -vecMulVec (star y) y) : (b + c - vecMulVec (star x) y) + (b + c - vecMulVec (star x) y)ᴴ =
      -vecMulVec (star (x + y)) (x + y) := by
  ext i j
  have e := congrFun (congrFun h i) j
  have e' := congrFun (congrFun h' i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Pi.add_apply, star_add, star_sub, star_mul', star_star] at *
  linear_combination e + e'
theorem oddUnipotent_mul (x y : Fin n → A) (b c h h') :
    uG x b h * uG y c h' = uG (x + y) (b + c - vecMulVec (star x) y) (oddUnipotent_condition_mul h h') := unitaryGroup_ext_mat (by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [mat_oddUnipotent, mul_apply, Fintype.sum_sum_type, one_apply, vecMulVec_apply]
  ring)
theorem emb_siegelUnipotent₂ (b : Skew n A) : emb (nH b) = uG 0 b.1 (by simp [skew_star]) := unitaryGroup_ext_mat (by
  ext ((i | i) | i) ((j | j) | j) <;> simp [mat_oddUnipotent, mat_emb, mat_siegelUnipotent₃])
theorem oddUnipotent_zero : uG (0 : Fin n → A) 0 (by simp) = 1 := by
  have := emb_siegelUnipotent₂ (0 : Skew n A); rw [siegelUnipotent_zero₄, map_one] at this; exact this.symm
theorem oddUnipotent_condition_inv {x : Fin n → A} {b : Matrix (Fin n) (Fin n) A} (h : b + bᴴ = -vecMulVec (star x) x) :
    bᴴ + bᴴᴴ = -vecMulVec (star (-x)) (-x) := by
  rw [conjTranspose_conjTranspose, add_comm, h]; simp
theorem oddUnipotent_inv (x : Fin n → A) (b h) : (uG x b h)⁻¹ = uG (-x) bᴴ (oddUnipotent_condition_inv h) :=
  inv_eq_of_mul_eq_one_right (by
    rw [oddUnipotent_mul, ← oddUnipotent_zero]; exact oddUnipotent_congr₂ (by simp) (by rw [h]; simp))
theorem oddUnipotent_mul_emb_evenUnipotent (x : Fin n → A) (b h) (c : Skew n A) : uG x b h * emb (nH c) =
    uG x (b + c.1) (by rw [← h, conjTranspose_add, skew_star]; abel) := by
  rw [emb_siegelUnipotent₂, oddUnipotent_mul]; exact oddUnipotent_congr₂ (by simp) (by simp)
theorem emb_evenUnipotent_comm_oddUnipotent (x : Fin n → A) (b h) (c : Skew n A) : emb (nH c) * uG x b h = uG x b h * emb (nH c) := by
  rw [emb_siegelUnipotent₂, oddUnipotent_mul, oddUnipotent_mul]; exact oddUnipotent_congr₂ (by simp) (by simp [add_comm])
theorem oddUnipotent_condition_conj (a : Matrix (Fin n) (Fin n) A) {x : Fin n → A} {b : Matrix (Fin n) (Fin n) A}
    (h : b + bᴴ = -vecMulVec (star x) x) :
    a * b * aᴴ + (a * b * aᴴ)ᴴ = -vecMulVec (star (x ᵥ* aᴴ)) (x ᵥ* aᴴ) := by
  rw [star_vecMul, conjTranspose_conjTranspose, ← mul_vecMulVec, ← vecMulVec_mul, ← Matrix.mul_neg, ← Matrix.neg_mul, ← h]
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
theorem oddLevi_mul_oddUnipotent (a : GL (Fin n) A) (x : Fin n → A) (b h) :
    mG a * uG x b h = uG (x ᵥ* a.valᴴ) (a.val * b * a.valᴴ) (oddUnipotent_condition_conj _ h) * mG a := unitaryGroup_ext_mat (by
  have e : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul]; simp
  have e1 : a.val * replicateCol Unit (-star x) = replicateCol Unit (-star (x ᵥ* a.valᴴ)) := by
    rw [star_vecMul, conjTranspose_conjTranspose, ← mulVec_neg, replicateCol_mulVec]
  simp only [mat_mul, mat_oddLevi, mat_oddUnipotent, fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, e1, replicateRow_vecMul,
    Matrix.mul_assoc, e])
theorem oddLevi_conj_oddUnipotent (a : GL (Fin n) A) (x : Fin n → A) (b h) :
    mG a * uG x b h * (mG a)⁻¹ = uG (x ᵥ* a.valᴴ) (a.val * b * a.valᴴ) (oddUnipotent_condition_conj _ h) := by
  rw [oddLevi_mul_oddUnipotent]; group
theorem zG_unitary_mul (ε ε' : unitary A) : anisotropicDiagonalElement (n := n) (ε * ε') = anisotropicDiagonalElement ε * anisotropicDiagonalElement ε' :=
  unitaryGroup_ext_mat (by simp [mat_anisotropicUnitary, fromBlocks_multiply])
@[simp] theorem anisotropicUnitary_one : anisotropicDiagonalElement (n := n) (1 : unitary A) = 1 := unitaryGroup_ext_mat (by simp [mat_anisotropicUnitary])
theorem zG_unitary_inv (ε : unitary A) : anisotropicDiagonalElement (n := n) ε⁻¹ = (anisotropicDiagonalElement ε)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zG_unitary_mul]; simp)
theorem zG_mul_emb_comm (ε : unitary A) (h : EvenUnitaryGroup n A) : anisotropicDiagonalElement ε * emb h = emb h * anisotropicDiagonalElement ε :=
  unitaryGroup_ext_mat (by simp [mat_anisotropicUnitary, mat_emb, fromBlocks_multiply])
theorem oddUnipotent_condition_unitary_smul (ε : unitary A) {x : Fin n → A} {b : Matrix (Fin n) (Fin n) A}
    (h : b + bᴴ = -vecMulVec (star x) x) : b + bᴴ = -vecMulVec (star (ε.1 • x)) (ε.1 • x) := by
  rw [h]; ext i j
  have := ε.2.1
  simp only [Matrix.neg_apply, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination (star (x i) * x j) * this
theorem zG_mul_oddUnipotent (ε : unitary A) (x : Fin n → A) (b h) :
    anisotropicDiagonalElement ε * uG x b h = uG (ε.1 • x) b (oddUnipotent_condition_unitary_smul ε h) * anisotropicDiagonalElement ε := unitaryGroup_ext_mat (by
  have := ε.2.1
  ext ((i | i) | i) ((j | j) | j) <;> simp [mat_oddUnipotent, mat_anisotropicUnitary, mul_apply, Fintype.sum_sum_type, one_apply]
  linear_combination -star (x i) * this)
theorem mem_oddUnitaryParabolicRadical_iff {x : GG n A} : x ∈ UQ n n A ↔ ∃ y b h, x = uG y b h := by
  rw [mem_unitaryRadical_iff]
  constructor
  · intro h
    have h1 : ∀ i j, mat x (.inl (.inl i)) (.inl (.inl j)) = if i = j then 1 else 0 := fun i j => by
      simpa [one_apply] using h (.inl (.inl i)) (.inl (.inl j)) (by simp [wG, maximalParabolicWeight])
    have h2 : ∀ i c, mat x (.inl (.inr i)) c = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inl (.inr i)) c := fun i c =>
      h _ _ (by rcases c with (c | c) | c <;> simp [wG, maximalParabolicWeight])
    have h3 : ∀ j, mat x (.inr ()) (.inl (.inl j)) = 0 := fun j => by
      simpa using h (.inr ()) (.inl (.inl j)) (by simp [wG, maximalParabolicWeight])
    have h4 : mat x (.inr ()) (.inr ()) = 1 := by simpa using h (.inr ()) (.inr ()) le_rfl
    have h5 : ∀ i, mat x (.inl (.inl i)) (.inr ()) = -star (mat x (.inr ()) (.inl (.inr i))) := fun i => by
      simpa [h1, h3, h4, OddFormMatrix, add_eq_zero_iff_eq_neg'] using form_entry x (.inl (.inl i)) (.inr ())
    refine ⟨fun j => mat x (.inr ()) (.inl (.inr j)), of fun i j => mat x (.inl (.inl i)) (.inl (.inr j)), ?_,
      unitaryGroup_ext_mat ?_⟩
    · ext i j
      have := form_entry x (.inl (.inl i)) (.inl (.inl j))
      simp [h1, h5, OddFormMatrix, EvenFormMatrix, apply_ite star] at this
      simp [vecMulVec_apply]
      linear_combination this
    · ext ((i | i) | i) ((j | j) | j) <;> simp [mat_oddUnipotent, h1, h2, h3, h4, h5, one_apply]
  · rintro ⟨y, b, hb, rfl⟩ ((i | i) | i) ((j | j) | j) h <;> simp [wG, maximalParabolicWeight] at h <;> simp [mat_oddUnipotent, one_apply]
theorem oddUnipotent_mem_UQ (y : Fin n → A) (b h) : uG y b h ∈ UQ n n A := mem_oddUnitaryParabolicRadical_iff.2 ⟨y, b, h, rfl⟩
theorem UQ_le_NG_of_le (j : ℕ) (hj : j ≤ n) : UQ n j A ≤ OddUnitaryBorelRadical n A := by
  intro x hx
  rw [mem_unitaryRadical_iff] at hx ⊢
  rintro ((a | a) | a) ((c | c) | c) h <;> apply hx <;>
    simp only [wG, wtB, maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at h ⊢ <;> (try split_ifs) <;> omega
theorem oddUnipotent_mem_NG (y : Fin n → A) (b h) : uG y b h ∈ OddUnitaryBorelRadical n A := UQ_le_NG_of_le n le_rfl (oddUnipotent_mem_UQ y b h)
theorem exists_oddParabolic_levi_decomposition {g : GG n A} (h21 : ∀ i j, mat g (.inl (.inr i)) (.inl (.inl j)) = 0)
    (h31 : ∀ j, mat g (.inr ()) (.inl (.inl j)) = 0) (h23 : ∀ i, mat g (.inl (.inr i)) (.inr ()) = 0) :
    ∃ a ε y b h, a.val = (mat g).toBlocks₁₁.toBlocks₁₁ ∧ ε.1 = mat g (.inr ()) (.inr ()) ∧
      g = mG a * anisotropicDiagonalElement ε * uG y b h := by
  have e1 : (mat g).toBlocks₁₁.toBlocks₁₁ * (mat g).toBlocks₁₁.toBlocks₂₂ᴴ = 1 := by
    ext i j
    simpa [h21, h23, OddFormMatrix, EvenFormMatrix, mul_apply, toBlocks₁₁, toBlocks₂₂] using form_entry g (.inl (.inl i)) (.inl (.inr j))
  have e2 : mat g (.inr ()) (.inr ()) * star (mat g (.inr ()) (.inr ())) = 1 := by
    simpa [h31, OddFormMatrix] using form_entry g (.inr ()) (.inr ())
  let a : GL (Fin n) A := ⟨_, _, e1, mul_eq_one_comm.1 e1⟩
  let ε : unitary A := ⟨_, (mul_comm _ _).trans e2, e2⟩
  have e1' := mul_eq_one_comm.1 e1
  have e3 := congrArg conjTranspose e1'
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at e3
  obtain ⟨y, b, h, e⟩ := mem_oddUnitaryParabolicRadical_iff.1 (show anisotropicDiagonalElement ε⁻¹ * mG a⁻¹ * g ∈ _ from mem_unitaryRadical_iff.2 (by
    have f1 := fun i j => congrFun (congrFun e1' i) j
    have f3 := fun i j => congrFun (congrFun e3 i) j
    have m : mat (anisotropicDiagonalElement ε⁻¹ * mG a⁻¹) = fromBlocks (fromBlocks (mat g).toBlocks₁₁.toBlocks₂₂ᴴ 0 0
        (mat g).toBlocks₁₁.toBlocks₁₁ᴴ) 0 0 (diagonal fun _ => star (mat g (.inr ()) (.inr ()))) := by
      simp only [mat_mul, mat_anisotropicUnitary, mat_oddLevi, fromBlocks_multiply, inv_inv]
      simp [-Matrix.coe_units_inv]; exact ⟨⟨rfl, rfl⟩, rfl⟩
    rw [mat_mul, m]
    rintro ((i | i) | i) ((j | j) | j) h <;> simp [wG, maximalParabolicWeight] at h <;>
      simp [mul_apply, Fintype.sum_sum_type, h21, h31, h23]
    · simpa [mul_apply, toBlocks₁₁, one_apply] using f1 i j
    · simpa [mul_apply, toBlocks₂₂, toBlocks₁₁, one_apply] using f3 i j
    · exact (mul_comm _ _).trans e2))
  refine ⟨a, ε, y, b, h, rfl, rfl, ?_⟩
  rw [← e, zG_unitary_inv, oddLevi_inv]; group
theorem mem_oddUnitaryBorelRadical_iff_levi_mul {x : GG n A} : x ∈ OddUnitaryBorelRadical n A ↔ ∃ u y b h, UniT u ∧ x = mG u * uG y b h := by
  constructor
  · intro h
    have h' := mem_unitaryRadical_iff.1 h
    obtain ⟨a, ε, y, b, hb, -, e, rfl⟩ := exists_oddParabolic_levi_decomposition (g := x)
      (fun i j => by simpa using h' (.inl (.inr i)) (.inl (.inl j)) (by simp [wG, wtB]; omega))
      (fun j => by simpa using h' (.inr ()) (.inl (.inl j)) (by simp [wG, wtB]))
      (fun i => by simpa using h' (.inl (.inr i)) (.inr ()) (by simp [wG, wtB]))
    obtain rfl : ε = 1 := Subtype.ext (by rw [e, h' _ _ le_rfl]; simp)
    rw [anisotropicUnitary_one, mul_one] at h ⊢
    refine ⟨a, y, b, hb, oddLevi_mem_NG_iff.1 ?_, rfl⟩
    simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ (oddUnipotent_mem_NG y b hb))
  · rintro ⟨u, y, b, h, hu, rfl⟩
    exact Subgroup.mul_mem _ (oddLevi_mem_NG_iff.2 hu) (oddUnipotent_mem_NG y b h)
theorem mem_oddUnitaryBorelRadical_iff_mul_levi {x : GG n A} : x ∈ OddUnitaryBorelRadical n A ↔ ∃ u y b h, UniT u ∧ x = uG y b h * mG u := by
  constructor
  · intro h
    obtain ⟨u, y, b, hb, hu, rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 h
    exact ⟨u, _, _, _, hu, oddLevi_mul_oddUnipotent u y b hb⟩
  · rintro ⟨u, y, b, h, hu, rfl⟩
    exact Subgroup.mul_mem _ (oddUnipotent_mem_NG y b h) (oddLevi_mem_NG_iff.2 hu)
theorem whittakerArg_emb (h : EvenUnitaryGroup n A) : whittakerArgument (emb h) = supA (mat h).toBlocks₁₁ := by simp [whittakerArgument, mat_emb]
theorem whittakerArg_oddLevi (a : GL (Fin n) A) : whittakerArgument (mG a) = supA a.val := by simp [whittakerArg_emb, mat_siegelLevi₂]
theorem whittakerArg_emb_siegelUnipotent (b : Skew n A) : whittakerArgument (emb (nH b)) = 0 := by simp [whittakerArg_emb, mat_siegelUnipotent₃]
theorem whittakerArg_emb_siegelLevi_mul_unipotent (a : GL (Fin n) A) (b : Skew n A) : whittakerArgument (emb (mH a * nH b)) = supA a.val := by
  rw [whittakerArg_emb, mat_siegelLevi_mul_siegelUnipotent]; rfl
@[simp] theorem whittakerArg_one₂ : whittakerArgument (1 : GG n A) = 0 := by rw [← oddLevi_one, whittakerArg_oddLevi]; simp
theorem whittakerArg_oddLevi_mul_oddUnipotent (a : GL (Fin n) A) (x : Fin n → A) (b h) :
    whittakerArgument (mG a * uG x b h) = supA a.val - (eA n A ᵥ* a.val) ⬝ᵥ star x := by
  rw [whittakerArgument, ← dotProduct_mulVec, sub_eq_add_neg, dotProduct, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1; ext i j; simp [mat_oddLevi, mat_oddUnipotent, toBlocks₁₁, mul_apply, Fintype.sum_sum_type, one_apply]
  · simp [mat_oddLevi, mat_oddUnipotent, mul_apply, Fintype.sum_sum_type, mulVec, dotProduct]
theorem whittakerArg_oddUnipotent (x : Fin n → A) (b h) : whittakerArgument (uG x b h) = -(eA n A ⬝ᵥ star x) := by
  simpa [oddLevi_one] using whittakerArg_oddLevi_mul_oddUnipotent 1 x b h
theorem whittakerArg_unitriangular_mul_oddUnipotent {u : GL (Fin n) A} (hu : UniT u) (x : Fin n → A) (b h) :
    whittakerArgument (mG u * uG x b h) = supA u.val - eA n A ⬝ᵥ star x := by rw [whittakerArg_oddLevi_mul_oddUnipotent, lastBasisVector_vecMul hu]
theorem whittakerArg_mul₂ {x y : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) (hy : y ∈ OddUnitaryBorelRadical n A) : whittakerArgument (x * y) = whittakerArgument x + whittakerArgument y := by
  obtain ⟨u, p, b, h, hu, rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 hx
  obtain ⟨u', p', b', h', hu', rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 hy
  have : mG u * uG p b h * (mG u' * uG p' b' h') = mG (u * u') * (mG u'⁻¹ * uG p b h * (mG u'⁻¹)⁻¹ * uG p' b' h') := by
    rw [oddLevi_mul, oddLevi_inv]; group
  rw [this, oddLevi_conj_oddUnipotent, oddUnipotent_mul, whittakerArg_unitriangular_mul_oddUnipotent (hu.mul hu'), whittakerArg_unitriangular_mul_oddUnipotent hu, whittakerArg_unitriangular_mul_oddUnipotent hu', superdiagonalSum_mul hu hu',
    star_add, dotProduct_add, star_vecMul, conjTranspose_conjTranspose, dotProduct_mulVec, lastBasisVector_vecMul hu'.inv]
  ring
theorem whittakerArg_inv {x : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) : whittakerArgument x⁻¹ = -whittakerArgument x := by
  have := whittakerArg_mul₂ (Subgroup.inv_mem _ hx) hx
  rw [inv_mul_cancel, whittakerArg_one₂] at this
  exact eq_neg_of_add_eq_zero_left this.symm
section uX
variable [Invertible (2 : A)]
theorem radicalSection_eq_oddUnipotent (x : Fin n → A) : ∃ h, uX x = uG x (-(⅟(2 : A) • vecMulVec (star x) x)) h := ⟨_, rfl⟩
theorem vectorUnipotent_mem_UQ (x : Fin n → A) : uX x ∈ UQ n n A := oddUnipotent_mem_UQ _ _ _
theorem vectorUnipotent_mem_NG (x : Fin n → A) : uX x ∈ OddUnitaryBorelRadical n A := oddUnipotent_mem_NG _ _ _
theorem whittakerArg_radicalSection (x : Fin n → A) : whittakerArgument (uX x) = -(eA n A ⬝ᵥ star x) := whittakerArg_oddUnipotent _ _ _
@[simp] theorem radicalSection_zero : uX (0 : Fin n → A) = 1 := (oddUnipotent_congr₂ rfl (by simp)).trans oddUnipotent_zero
theorem exists_oddUnipotent_eq_mul_emb_evenUnipotent {x : Fin n → A} {b b' : Matrix (Fin n) (Fin n) A} (h h') :
    ∃ c : Skew n A, c.1 = b - b' ∧ uG x b h = uG x b' h' * emb (nH c) :=
  ⟨⟨b - b', show (b - b')ᴴ = _ by
    rw [conjTranspose_sub, eq_sub_of_add_eq' h, eq_sub_of_add_eq' h']; abel⟩, rfl, by
    rw [oddUnipotent_mul_emb_evenUnipotent]; exact oddUnipotent_congr₂ rfl (by simp)⟩
theorem exists_oddUnipotent_eq_vectorUnipotent_mul (x : Fin n → A) (b h) :
    ∃ c : Skew n A, c.1 = b + ⅟(2 : A) • vecMulVec (star x) x ∧ uG x b h = uX x * emb (nH c) := by
  obtain ⟨h', e⟩ := radicalSection_eq_oddUnipotent x
  simpa only [e, sub_neg_eq_add] using exists_oddUnipotent_eq_mul_emb_evenUnipotent h h'
theorem mem_oddUnitaryParabolicRadical_iff_section_mul {g : GG n A} : g ∈ UQ n n A ↔ ∃ x c, g = uX x * emb (nH c) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, b, hb, rfl⟩ := mem_oddUnitaryParabolicRadical_iff.1 h
    obtain ⟨c, -, e⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul y b hb
    exact ⟨y, c, e⟩
  · rintro ⟨x, c, rfl⟩
    exact mul_mem (vectorUnipotent_mem_UQ x) (emb_siegelUnipotent₂ c ▸ oddUnipotent_mem_UQ _ _ _)
theorem radicalSection_mul (x y : Fin n → A) : ∃ c : Skew n A, uX x * uX y = uX (x + y) * emb (nH c) := by
  rw [uX, uX, oddUnipotent_mul]
  obtain ⟨c, -, e⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul (x + y) _ (oddUnipotent_condition_mul (radicalSection_eq_oddUnipotent x).1 (radicalSection_eq_oddUnipotent y).1)
  exact ⟨c, e⟩
theorem emb_siegelUnipotent_comm_radicalSection (x : Fin n → A) (c : Skew n A) : emb (nH c) * uX x = uX x * emb (nH c) := emb_evenUnipotent_comm_oddUnipotent _ _ _ _
theorem oddLevi_mul_vectorUnipotent (a : GL (Fin n) A) (x : Fin n → A) : mG a * uX x = uX (x ᵥ* a.valᴴ) * mG a := by
  rw [uX, oddLevi_mul_oddUnipotent, uX]
  congr 1
  refine oddUnipotent_congr₂ rfl ?_
  rw [star_vecMul, conjTranspose_conjTranspose, ← mul_vecMulVec, ← vecMulVec_mul]
  simp [Matrix.mul_assoc]
theorem vectorUnipotent_mul_emb_evenUnipotent_inj {x y : Fin n → A} {b c : Skew n A} (h : uX x * emb (nH b) = uX y * emb (nH c)) : x = y ∧ b = c := by
  have h' := h
  rw [uX, uX, oddUnipotent_mul_emb_evenUnipotent, oddUnipotent_mul_emb_evenUnipotent] at h'
  obtain rfl := (oddUnipotent_inj h').1
  exact ⟨rfl, evenUnipotent_injective (emb_injective (mul_left_cancel h))⟩
end uX
variable (f : A →+* B) (hf : ∀ x, f (star x) = star (f x))
theorem mapOddUnitary_emb (h : EvenUnitaryGroup n A) : oddUnitaryMap f hf (emb h) = emb (mapH f hf h) :=
  unitaryGroup_ext_mat (by simp [mat_mapOddUnitary, mat_mapEvenUnitary, mat_emb, fromBlocks_map])
theorem mapOddUnitary_oddLevi (a : GL (Fin n) A) : oddUnitaryMap f hf (mG a) = mG (GeneralLinearGroup.map f a) := by
  rw [mapOddUnitary_emb, mapEvenUnitary_siegelLevi]
theorem whittakerArg_mapOddUnitary (x : GG n A) : whittakerArgument (oddUnitaryMap f hf x) = f (whittakerArgument x) := by
  unfold whittakerArgument
  rw [map_add, ← superdiagonalSum_map₂, ← lastBasisVector_map f, map_sum]
  simp only [map_mul]; rfl
theorem mapOddUnitary_oddUnipotent (x : Fin n → A) (b h) : ∃ h', oddUnitaryMap f hf (uG x b h) = uG (f ∘ x) (b.map f) h' :=
  ⟨by ext i j; simpa [vecMulVec_apply, hf] using congrArg f (congrFun (congrFun h i) j), unitaryGroup_ext_mat (by
    ext ((i | i) | i) ((j | j) | j) <;> simp [mat_mapOddUnitary, mat_oddUnipotent, one_apply, apply_ite f, hf])⟩
end UnitaryLift
