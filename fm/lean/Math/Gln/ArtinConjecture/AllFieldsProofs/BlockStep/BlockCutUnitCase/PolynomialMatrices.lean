import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MatrixDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularCompressionAlgebra
open ArtinAllFields.EF.BlockStep₂

section Re
variable {A O k 𝔄 ι : Type*} [CommRing A] [CommRing O] [Field k] [Algebra k O] [Ring 𝔄] [Algebra A 𝔄] {h : ℕ}
variable (π : A →+* O) (v : ι → Matrix (Fin h) (Fin h) O) (E : ι → 𝔄)

def IsPolynomiallyRealisedUnitCase (M : Matrix (Fin h) (Fin h) O) (x : 𝔄) : Prop := ∃ P : List ι →₀ A, evalWords π v P = M ∧ evalWords id E P = x

theorem wordPolyEval_add_and_add (P Q : List ι →₀ A) : evalWords π v (P + Q) = evalWords π v P + evalWords π v Q ∧ evalWords id E (P + Q) = evalWords id E P + evalWords id E Q :=
  ⟨Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
   Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])⟩

theorem wordPolyEval_single_eq_smul_prod (w : List ι) (c : A) :
    evalWords π v (Finsupp.single w c) = π c • (w.map v).prod ∧ evalWords id E (Finsupp.single w c) = c • (w.map E).prod :=
  ⟨Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)⟩

theorem wordPolyEval_zero_eq_zero : evalWords π v (0 : List ι →₀ A) = 0 ∧ evalWords id E (0 : List ι →₀ A) = 0 := ⟨Finsupp.sum_zero_index, Finsupp.sum_zero_index⟩

variable {π v E} {M N : Matrix (Fin h) (Fin h) O} {x y : 𝔄}

theorem IsPolynomiallyRealisedUnitCase.zero : IsPolynomiallyRealisedUnitCase π v E 0 0 := ⟨0, wordPolyEval_zero_eq_zero π v E⟩

theorem IsPolynomiallyRealisedUnitCase.single (w : List ι) (c : A) : IsPolynomiallyRealisedUnitCase π v E (π c • (w.map v).prod) (c • (w.map E).prod) :=
  ⟨_, wordPolyEval_single_eq_smul_prod π v E w c⟩

theorem IsPolynomiallyRealisedUnitCase.one : IsPolynomiallyRealisedUnitCase π v E 1 1 := by simpa using IsPolynomiallyRealisedUnitCase.single (π := π) (v := v) (E := E) [] 1

theorem IsPolynomiallyRealisedUnitCase.gen (ν : ι) : IsPolynomiallyRealisedUnitCase π v E (v ν) (E ν) := by simpa using IsPolynomiallyRealisedUnitCase.single (π := π) (v := v) (E := E) [ν] 1

theorem IsPolynomiallyRealisedUnitCase.add (hM : IsPolynomiallyRealisedUnitCase π v E M x) (hN : IsPolynomiallyRealisedUnitCase π v E N y) : IsPolynomiallyRealisedUnitCase π v E (M + N) (x + y) := by
  obtain ⟨P, rfl, rfl⟩ := hM
  obtain ⟨Q, rfl, rfl⟩ := hN
  exact ⟨P + Q, wordPolyEval_add_and_add π v E P Q⟩

theorem IsPolynomiallyRealisedUnitCase.smul (c : A) (hM : IsPolynomiallyRealisedUnitCase π v E M x) : IsPolynomiallyRealisedUnitCase π v E (π c • M) (c • x) := by
  obtain ⟨P, rfl, rfl⟩ := hM
  induction P using Finsupp.induction_linear with
  | zero => simpa [wordPolyEval_zero_eq_zero π v E] using IsPolynomiallyRealisedUnitCase.zero
  | add P Q hP hQ => simpa [wordPolyEval_add_and_add π v E, smul_add] using hP.add hQ
  | single w a =>
    have h1 := IsPolynomiallyRealisedUnitCase.single (π := π) (v := v) (E := E) w (c * a)
    simpa [wordPolyEval_single_eq_smul_prod π v E, map_mul, mul_smul] using h1

theorem IsPolynomiallyRealisedUnitCase.mul (hM : IsPolynomiallyRealisedUnitCase π v E M x) (hN : IsPolynomiallyRealisedUnitCase π v E N y) : IsPolynomiallyRealisedUnitCase π v E (M * N) (x * y) := by
  obtain ⟨P, rfl, rfl⟩ := hM
  obtain ⟨Q, rfl, rfl⟩ := hN
  induction P using Finsupp.induction_linear with
  | zero => simpa [wordPolyEval_zero_eq_zero π v E] using IsPolynomiallyRealisedUnitCase.zero
  | add P P' hP hP' => simpa [wordPolyEval_add_and_add π v E, add_mul] using hP.add hP'
  | single w a =>
    induction Q using Finsupp.induction_linear with
    | zero => simpa [wordPolyEval_zero_eq_zero π v E] using IsPolynomiallyRealisedUnitCase.zero
    | add Q Q' hQ hQ' => simpa [wordPolyEval_add_and_add π v E, mul_add] using hQ.add hQ'
    | single w' a' =>
      have h1 := IsPolynomiallyRealisedUnitCase.single (π := π) (v := v) (E := E) (w ++ w') (a * a')
      rw [(wordPolyEval_single_eq_smul_prod π v E w a).1, (wordPolyEval_single_eq_smul_prod π v E w a).2, (wordPolyEval_single_eq_smul_prod π v E w' a').1, (wordPolyEval_single_eq_smul_prod π v E w' a').2,
        smul_mul_smul_comm, smul_mul_smul_comm]
      simpa [map_mul] using h1

theorem IsPolynomiallyRealisedUnitCase.pow (hM : IsPolynomiallyRealisedUnitCase π v E M x) : ∀ n : ℕ, IsPolynomiallyRealisedUnitCase π v E (M ^ n) (x ^ n)
  | 0 => by simpa using IsPolynomiallyRealisedUnitCase.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (hM.pow n).mul hM

theorem IsPolynomiallyRealisedUnitCase.sum {τ : Type*} {s : Finset τ} {a : τ → Matrix (Fin h) (Fin h) O} {b : τ → 𝔄}
    (hs : ∀ z ∈ s, IsPolynomiallyRealisedUnitCase π v E (a z) (b z)) : IsPolynomiallyRealisedUnitCase π v E (∑ z ∈ s, a z) (∑ z ∈ s, b z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolynomiallyRealisedUnitCase.zero
  | insert z s hz ih =>
    rw [Finset.sum_insert hz, Finset.sum_insert hz]
    exact (hs z (Finset.mem_insert_self _ _)).add (ih fun z' hz' => hs z' (Finset.mem_insert_of_mem hz'))

variable {f : k → A} (sec : ∀ c, π (f c) = algebraMap k O c)
include sec

theorem IsPolynomiallyRealisedUnitCase.evalWordPoly_realisedUnitCase {ι₀ : Type*} (lift : ι₀ → ι) (e : List ι₀ →₀ k) :
    IsPolynomiallyRealisedUnitCase π v E (ArtinAllFields.EF.BlockStep₂.evalWords id (v ∘ lift) e) (ArtinAllFields.EF.BlockStep₂.evalWords f (E ∘ lift) e) :=
  IsPolynomiallyRealisedUnitCase.sum fun w _ => by
    have h1 := IsPolynomiallyRealisedUnitCase.single (π := π) (v := v) (E := E) (w.map lift) (f (e w))
    simpa [sec, algebraMap_smul, List.map_map] using h1

theorem IsPolynomiallyRealisedUnitCase.evalLinear_realisedUnitCase (ℓ : ι →₀ k) : IsPolynomiallyRealisedUnitCase π v E (ArtinAllFields.EF.BlockStep₂.evalLetters id v ℓ) (ArtinAllFields.EF.BlockStep₂.evalLetters f E ℓ) :=
  IsPolynomiallyRealisedUnitCase.sum fun ν _ => by simpa [sec, algebraMap_smul] using IsPolynomiallyRealisedUnitCase.smul (f (ℓ ν)) (IsPolynomiallyRealisedUnitCase.gen (π := π) (v := v) (E := E) ν)

omit sec
theorem IsPolynomiallyRealisedUnitCase.corner {m : ℕ} {a : Matrix (Fin h) (Fin m) O} {b : Matrix (Fin m) (Fin h) O} (su : Function.Surjective π)
    (ba : b * a = 1) (he : IsPolynomiallyRealisedUnitCase π v E (a * b) x) (hN : IsPolynomiallyRealisedUnitCase π v E (a * b * M * (a * b)) y) (hU : IsUnit (b * M * a)) :
    ∃ Y z, IsPolynomiallyRealisedUnitCase π v E Y z ∧ Y * (a * b * M * (a * b)) = a * b ∧ (a * b * M * (a * b)) * Y = a * b := by
  let U := b * M * a
  have hN' : a * b * M * (a * b) = a * U * b := by simp only [U, Matrix.mul_assoc]
  have hpow : ∀ n : ℕ, ∃ z, IsPolynomiallyRealisedUnitCase π v E (a * U ^ n * b) z := by
    intro n
    induction n with
    | zero => exact ⟨x, by simpa using he⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z * y, ?_⟩
      have h1 := hz.mul hN
      rw [hN'] at h1
      convert h1 using 1
      calc a * U ^ (n + 1) * b = a * U ^ n * (1 * U) * b := by rw [Matrix.one_mul, pow_succ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← ba]; simp only [Matrix.mul_assoc]
  have hpoly : ∀ q : Polynomial O, ∃ z, IsPolynomiallyRealisedUnitCase π v E (a * Polynomial.aeval U q * b) z := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
      obtain ⟨z, hz⟩ := hq
      obtain ⟨z', hz'⟩ := hq'
      exact ⟨z + z', by simpa [map_add, Matrix.mul_add, Matrix.add_mul] using hz.add hz'⟩
    | monomial n c =>
      obtain ⟨z, hz⟩ := hpow n
      obtain ⟨c', rfl⟩ := su c
      exact ⟨c' • z, by simpa [Polynomial.aeval_monomial, ← Algebra.smul_def] using hz.smul c'⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, Polynomial.aeval U q * U = 1 := by
    have hc : IsUnit (U.charpoly.coeff 0) := by
      have h1 := (Matrix.isUnit_iff_isUnit_det U).1 hU
      rw [U.det_eq_sign_charpoly_coeff] at h1
      exact (IsUnit.mul_iff.1 h1).2
    obtain ⟨c, hc⟩ := hc
    have h2 : Polynomial.aeval U U.charpoly.divX * U + algebraMap O _ (U.charpoly.coeff 0) = 0 := by
      have h3 := congrArg (Polynomial.aeval U) (Polynomial.divX_mul_X_add U.charpoly)
      simpa [U.aeval_self_charpoly] using h3
    refine ⟨Polynomial.C (-((c⁻¹ : Oˣ) : O)) * U.charpoly.divX, ?_⟩
    rw [map_mul, Polynomial.aeval_C, mul_assoc, eq_neg_of_add_eq_zero_left h2, map_neg, neg_mul_neg, ← map_mul, ← hc,
      Units.inv_mul, map_one]
  obtain ⟨z, hz⟩ := hpoly q
  have hq' : U * Polynomial.aeval U q = 1 := mul_eq_one_comm.1 hq
  refine ⟨_, z, hz, ?_, ?_⟩ <;> rw [hN']
  · calc a * Polynomial.aeval U q * b * (a * U * b) = a * (Polynomial.aeval U q * (b * a) * U) * b := by simp only [Matrix.mul_assoc]
      _ = a * b := by rw [ba, Matrix.mul_one, hq, Matrix.mul_one]
  · calc a * U * b * (a * Polynomial.aeval U q * b) = a * (U * (b * a) * Polynomial.aeval U q) * b := by simp only [Matrix.mul_assoc]
      _ = a * b := by rw [ba, Matrix.mul_one, hq', Matrix.mul_one]

end Re

section Tri
variable {k O ι₀ ι : Type*} [Field k] [CommRing O] [Algebra k O] {h m : ℕ}

theorem wordPolyEval_eq_map_algebraMap {v₀ : ι₀ → Matrix (Fin h) (Fin h) k} {v : ι₀ → Matrix (Fin h) (Fin h) O}
    (hv : ∀ ν, v ν = (v₀ ν).map (algebraMap k O)) (P : List ι₀ →₀ k) : evalWords id v P = (evalWords id v₀ P).map (algebraMap k O) := by
  show evalWords id v P = (algebraMap k O).mapMatrix (evalWords id v₀ P)
  simp only [evalWords, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : (w.map v).prod = (algebraMap k O).mapMatrix (w.map v₀).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun ν _ => hv ν)
  rw [h1]
  ext i j
  simp only [RingHom.mapMatrix_apply, id, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
  rw [Algebra.smul_def]

variable (v : ι₀ → Matrix (Fin h) (Fin h) O) (θ : ι₀ → O) (ζ : Fin m → k) (𝒯 : Set ι₀)

def WordSpanOfDegree (d : ℕ) : Submodule O (Matrix (Fin h) (Fin h) O × O) :=
  Submodule.span O {x | ∃ w : List ι₀, (∀ ν ∈ w, ν ∈ 𝒯) ∧ (∀ i, ζ i ^ w.length = ζ i ^ d) ∧ x = ((w.map v).prod, (w.map θ).prod)}

variable {v θ ζ 𝒯}

omit [Algebra k O] in
theorem tensorSpan_mul {d d' : ℕ} {x y : Matrix (Fin h) (Fin h) O × O} (hx : x ∈ WordSpanOfDegree v θ ζ 𝒯 d) (hy : y ∈ WordSpanOfDegree v θ ζ 𝒯 d') :
    x * y ∈ WordSpanOfDegree v θ ζ 𝒯 (d + d') := by
  refine (Submodule.mul_le.2 ?_) (Submodule.mul_mem_mul hx hy)
  intro x hx y hy
  have h1 := Submodule.mul_mem_mul hx hy
  rw [WordSpanOfDegree, WordSpanOfDegree, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨w, hw, hl, rfl⟩, _, ⟨w', hw', hl', rfl⟩, rfl⟩
  exact ⟨w ++ w', fun ν hν => (List.mem_append.1 hν).elim (hw ν) (hw' ν),
    fun i => by rw [List.length_append, pow_add, pow_add, hl, hl'], by simp⟩

theorem tensorSpan_pow {d : ℕ} {x : Matrix (Fin h) (Fin h) O × O} (hx : x ∈ WordSpanOfDegree v θ ζ 𝒯 d) : ∀ n : ℕ, x ^ n ∈ WordSpanOfDegree v θ ζ 𝒯 (d * n)
  | 0 => Submodule.subset_span ⟨[], by simp, by simp, by simp; rfl⟩
  | n + 1 => by rw [pow_succ, Nat.mul_succ]; exact tensorSpan_mul (tensorSpan_pow hx n) hx

theorem tensorSpan_evp {p : ℕ} (hζ : ζ ^ (p - 1) = 1) {e : List ι₀ →₀ k}
    (he : ∀ w ∈ e.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, ν ∈ 𝒯) : (evalWords id v e, evalWords id θ e) ∈ WordSpanOfDegree v θ ζ 𝒯 0 := by
  have h1 : (evalWords id v e, evalWords id θ e) = ∑ w ∈ e.support, algebraMap k O (e w) • ((w.map v).prod, (w.map θ).prod) := by
    ext <;> simp [evalWords, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
  rw [h1]
  refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, (he w hw).2, fun i => ?_, rfl⟩)
  obtain ⟨q, hq⟩ := (he w hw).1
  rw [hq, pow_mul, show ζ i ^ (p - 1) = 1 from congrFun hζ i, one_pow, pow_zero]

variable {v₀ : ι₀ → Matrix (Fin h) (Fin h) k} {θ₀ : ι₀ → k} {a : Matrix (Fin h) (Fin m) k} {b : Matrix (Fin m) (Fin h) k}

theorem tensorSpan_tri (hv : ∀ ν, v ν = (v₀ ν).map (algebraMap k O)) (hθ : ∀ ν, θ ν = algebraMap k O (θ₀ ν))
    (tri : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ 𝒯) → ∀ i, ∀ j ≤ i, (b * (w.map v₀).prod * a) i j = if j = i then ζ i ^ w.length * (w.map θ₀).prod else 0)
    {d : ℕ} {x : Matrix (Fin h) (Fin h) O × O} (hx : x ∈ WordSpanOfDegree v θ ζ 𝒯 d) (hu : IsUnit x.2) (hζ : ∀ i, ζ i ^ d ≠ 0) :
    IsUnit (b.map (algebraMap k O) * x.1 * a.map (algebraMap k O)) := by
  have key : ∀ i, ∀ j ≤ i, (b.map (algebraMap k O) * x.1 * a.map (algebraMap k O)) i j = if j = i then algebraMap k O (ζ i ^ d) * x.2 else 0 := by
    clear hu
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, hl, rfl⟩ := hx
      intro i j hij
      have h1 : (w.map v).prod = ((w.map v₀).prod).map (algebraMap k O) := by
        show _ = (algebraMap k O).mapMatrix _
        rw [map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun ν _ => hv ν)
      have h2 : (w.map θ).prod = algebraMap k O (w.map θ₀).prod := by
        rw [map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun ν _ => hθ ν)
      simp only
      rw [h1, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, tri w hw i j hij, hl, h2]
      split_ifs <;> simp
    | zero => intro i j _; simp
    | add x y _ _ hx hy =>
      intro i j hij
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hx i j hij, hy i j hij]
      split_ifs <;> ring
    | smul c x _ hx =>
      intro i j hij
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hx i j hij, smul_eq_mul]
      split_ifs <;> ring
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular (fun i j hij => by rw [key i j (le_of_lt hij), if_neg (show j ≠ i from ne_of_lt hij)]),
    IsUnit.prod_iff]
  intro i _
  rw [key i i le_rfl, if_pos rfl]
  exact ((isUnit_iff_ne_zero.2 (hζ i)).map _).mul hu

end Tri

end ArtinAllFieldsProofs.TriangularCompressionAlgebra
