import Gln.AbelianVarieties.EffectiveTheta.Forms.LinearMaps

namespace ThetaBound

open Matrix AbelianVarietyPoints ThetaUniformization.UniformizationLemmas CategoryTheory

variable {K : Fld} {A B : AbVar K} {e : Qb →+* ℂ} {g g' : ℕ}

abbrev IsAlgebraicMap (φ : Geo A →+ Geo B) : Prop := ThetaGeometricPoints.IsAlg (A := cv A) (B := cv B) φ

private theorem map_injective : Function.Injective (AdditivePoints₂.map A e rfl : Geo A →+ _) := ThetaGeometricPoints.ptMap_injective (cv A) e rfl

namespace PeriodFrame

private theorem exists_matrix (F : PeriodFrame A e g) (F' : PeriodFrame B e g') {φ : Geo A →+ Geo B}
    (h : IsAlgebraicMap φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, AdditivePoints₂.map A e rfl P = F.exp z →
      AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := exists_matrix_of_isAlg (A := cv A) (B := cv B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩
    ⟨F'.isExp.1, F'.isExp.2, F'.isExp.3, F'.isExp.4⟩
  exact ⟨T, fun P z p => (ThetaGeometricPoints.GeometricBaseChange.ext_map h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_map [NumberField K] (F : PeriodFrame A e g) (F' : PeriodFrame B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : Geo A →+ Geo B, IsAlgebraicMap φ ∧
      ∀ P z, AdditivePoints₂.map A e rfl P = F.exp z → AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact exists_isAlg_of_matrix (A := cv A) (B := cv B) (u := F.exp) (u' := F'.exp)
    ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩ ⟨F'.isExp.1, F'.isExp.2, F'.isExp.3, F'.isExp.4⟩ k

variable (F : PeriodFrame A e g) (F' : PeriodFrame B e g) {a a' : Matrix (Rank g) (Rank g) ℤ} {φ φ' : Geo A →+ Geo B}

def IsMatrix (φ : Geo A →+ Geo B) (a : Matrix (Rank g) (Rank g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem isMatrix_of {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, AdditivePoints₂.map A e rfl P = F.exp z → AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : IsMatrix F F' φ a :=
  fun q => map_injective (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_isMatrix [NumberField K] (h : IsLinear F.complex F'.complex a) :
    ∃ φ, IsAlgebraicMap φ ∧ IsMatrix F F' φ a := by
  obtain ⟨T, hT⟩ := (isLinear_iff_exists F.isPeriod F'.isPeriod).1 h
  obtain ⟨φ, p, k⟩ := exists_map F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, isMatrix_of F F' hT k⟩

theorem exists_isLinear (h : IsAlgebraicMap φ) : ∃ a, IsLinear F.complex F'.complex a ∧ IsMatrix F F' φ a := by
  obtain ⟨T, k⟩ := exists_matrix F F' h
  choose c hc using fun l : Rank g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (isLinear_iff_exists F.isPeriod F'.isPeriod).2 ⟨T, hT⟩, isMatrix_of F F' hT k⟩

theorem exists_torsion_eq {P : Geo A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : Rank g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.isExp.surj (AdditivePoints₂.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, map_injective (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem isConjugate_iff (h : IsMatrix F F' φ a) (h' : IsMatrix F F' φ' a') (s : Gal K) :
    IsConjugate (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : Rank g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (Rank g) (Rank g) ℤ) (N : ℚ) (m : Rank g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (Rank g) (Rank g) ℤ) (N : ℕ+) (m : Rank g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → Residues)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (Rank g) (Rank g) Residues), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : Rank g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → Residues)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → Residues) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.smul_torsion s N m n).2 (funext hn).symm, h, h', div, div, F'.smul_torsion, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem comp_eq {b : Matrix (Rank g) (Rank g) ℤ} {ψ : Geo B →+ Geo A} (p : IsAlgebraicMap φ)
    (q : IsAlgebraicMap ψ) (h : IsMatrix F F' φ a) (k : IsMatrix F' F ψ b) (one : b * a = 1) (P : Geo A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (ext_of_isAlg (q.comp p) (ThetaGeometricPoints.isAlg_id _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.exists_torsion_eq t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end PeriodFrame

open PeriodFrame in
theorem linearMaps : LinearMaps := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_isMatrix F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_isLinear F' (ThetaGeometricPoints.MorphismStabilizer.isAlg_conj p s)
    exact ⟨a', l', (isConjugate_iff h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (Rank g) (Rank g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_isMatrix F (a := b) (by
    rw [IsLinear, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : Gal K) P, φ (s • P) = s • φ P := fun s P => by
    have := ext_of_isAlg (ThetaGeometricPoints.MorphismStabilizer.isAlg_conj p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.exists_torsion_eq t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (isConjugate_iff h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := comp_eq p q h k left
  have two := comp_eq q p k h right
  have smul' : ∀ (s : Gal K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := ThetaGeometricPoints.MorphismImage.exists_mor (A := cv A) (B := cv B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := ThetaGeometricPoints.MorphismImage.exists_mor (A := cv B) (B := cv A) (φ := ψ) ⟨q, smul'⟩
  refine ⟨⟨f, f', ThetaGeometricPoints.MorphismImage.hom_ext (A := cv A) (B := cv A) fun P => ?_,
    ThetaGeometricPoints.MorphismImage.hom_ext (A := cv B) (B := cv B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end ThetaBound
