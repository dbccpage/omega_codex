import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Blocks
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
variable {K₀ K₁ : IntermediateField ℚ ℂ} {r n g : ℕ} {Ω : Fin r → Mat ℂ g}

theorem reindexedBlockDiagonal_submatrix (a) : (bk fp fp Ω).submatrix (fun i => fp (a, i)) (fun i => fp (a, i)) = Ω a := by
  ext i j; simp [blockDiagonalMatrix_apply_equiv]
theorem siegel_blockDiagonal_iff : Sieg (bk fp fp Ω) ↔ ∀ a, Sieg (Ω a) := by
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · rw [← reindexedBlockDiagonal_submatrix (Ω := Ω) a]
    exact ⟨h.1.submatrix _, h.2.submatrix fun i j q => by simpa using q⟩
  have s : (bk fp fp Ω).IsSymm := by
    rw [IsSymm, reindexedBlockDiagonal_transpose]; exact congrArg _ (funext fun a => (h a).1)
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [s.apply]) fun v hv => ?_⟩
  rw [reindexedBlockDiagonal_map₂ _ _ _ zero_im, dot_sl fp]
  simp only [sl_mv]
  obtain ⟨a, ha⟩ : ∃ a, sl fp a v ≠ 0 := by
    by_contra! q
    exact hv (sl_ext fp q)
  exact Finset.sum_pos' (fun b _ => (h b).2.posSemidef.dotProduct_mulVec_nonneg (sl fp b v)) ⟨a, Finset.mem_univ _, (h a).2.dotProduct_mulVec_pos ha⟩

theorem translate_blockProduct (F : Fin r → (Fin (g + g) → ℝ) → ℂ) (b x) :
    tr b (fun x => ∏ a, F a (sl (ix r g) a x)) x = ∏ a, tr (sl (ix r g) a b) (F a) (sl (ix r g) a x) := by
  simp only [tr, Finset.prod_mul_distrib, RealAlternatingForm, ee, ← exp_sum]
  rw [symplecticMatrix_eq_blockDiagonal, dot_sl (ix r g)]
  simp only [sl_mv, Finset.sum_div, ofReal_sum, Finset.mul_sum]
  rfl

theorem thetaChar_blockDiagonal_eq_prod (hS : Stk) (h : ∀ a, Sieg (Ω a)) : ∃ κ ≠ (0 : ℂ), ∀ β x,
    ∏ a, X0 (Ω a) (sl (ix r g) a β) (sl (ix r g) a x) = κ * X0 (bk fp fp Ω) β x := by
  have F := (hS.facts g).toFacts
  obtain ⟨κ, k⟩ := (hS.facts _).uniq _ (fun x => ∏ a, thetaConstantWithChar (Ω a) (sl (ix r g) a x)) (siegel_blockDiagonal_iff.2 h) (by
    choose f d q using fun a => F.sec _ (h a)
    refine ⟨BlockProductFunction fp f, fun z => ?_, fun x => ?_⟩
    · exact (HasFDerivAt.finsetProd fun a _ => ((d a _).comp z (analyticAt_blockSlice fp a z).differentiableAt).hasFDerivAt).differentiableAt
    simp only [q, Finset.prod_mul_distrib, ← exp_sum, BlockProductFunction, periodMatrix_blockDiagonal, dot_sl (r := r) fp, sl_mv, Finset.mul_sum, fs_sl]
    rfl) fun l => funext fun x => by
      have : ∀ a, tr (sl (ix r g) a (zr l)) (thetaConstantWithChar (Ω a)) = _ := fun a => F.per _ (h a) (sl (ix r g) a l)
      have z : ∀ (s : Finset (Fin r)) (m : Fin r → ℤ), (-1 : ℂ) ^ (∑ a ∈ s, m a) = ∏ a ∈ s, (-1) ^ m a := fun s m => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s q ih => rw [Finset.sum_insert q, Finset.prod_insert q, zpow_add₀ (by simp), ih]
      simp only [translate_blockProduct, this, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, dot_sl (r := r) fp, z, fs_sl, secondHalf_blockSlice]
  refine ⟨κ, ?_, fun β x => ?_⟩
  · rintro rfl
    choose x q using fun a => F.big _ (h a)
    have := congrFun k (gl (ix r g) x)
    simp only [sl_gl, zero_smul, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
    obtain ⟨a, -, z⟩ := this
    have := q a
    norm_num [z] at this
  · refine (translate_blockProduct (fun a => thetaConstantWithChar (Ω a)) (ch β) x).symm.trans ?_
    rw [k]; simp only [X0, tr, Pi.smul_apply, smul_eq_mul]; ring

theorem thetaChar_apply_zero_eq_thetaNull (Ω : Mat ℂ g) (β) : X0 Ω β 0 = nul Ω β := by simp [X0, tr, RealAlternatingForm, ee, nul]
theorem thetaNull_blockDiagonal_update (hS : Stk) (h : ∀ a, Sieg (Ω a)) (β₀ : Fin r → CharacteristicVector₂ (g + g)) (a) : ∃ s : ℂ, ((∀ b, nul (Ω b) (β₀ b) ≠ 0) → s ≠ 0) ∧
    (nul (bk fp fp Ω) ∘ fun β => gl (ix r g) (Function.update β₀ a β)) = s • nul (Ω a) := by
  obtain ⟨κ, k, q⟩ := thetaChar_blockDiagonal_eq_prod hS h
  refine ⟨κ⁻¹ * ∏ b ∈ Finset.univ.erase a, nul (Ω b) (β₀ b), fun z => mul_ne_zero (inv_ne_zero k) (Finset.prod_ne_zero_iff.2 fun b _ => z b),
    funext fun β => mul_left_cancel₀ k ?_⟩
  rw [Function.comp_apply, ← thetaChar_apply_zero_eq_thetaNull, ← q, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), sl_gl, Function.update_self,
    Finset.prod_congr rfl (g := fun b => nul (Ω b) (β₀ b)) fun b hb => by
      rw [sl_gl, Function.update_of_ne (Finset.ne_of_mem_erase hb)]; exact thetaChar_apply_zero_eq_thetaNull _ _,
    show sl (ix r g) a (0 : Fin _ → ℝ) = 0 from rfl, thetaChar_apply_zero_eq_thetaNull, Pi.smul_apply, smul_eq_mul]
  field_simp

variable (Φ : Raw K₀ n g) (d : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b)) (c : Fin r → IntegersAwayFrom₂ K₁ Φ.b)
def yp (τ : Fin (r * n) → ℂ) : Fin (r * n) → ℂ := gl fp fun a => Φ.y (sl fp a τ)
def pw : Raw K₁ (r * n) (r * g) where
  ι := Fin r → Φ.ι
  o := fun _ => Φ.o
  E := StandardAlternatingMatrix₂ ℤ _
  b := Φ.b
  d := d
  T := {τ | τ ∈ {τ | ∀ a, sl fp a τ ∈ Φ.T} ∧ MvPolynomial.aeval (yp Φ τ) d ≠ 0}
  y := yp Φ
  sec τ ξ := gl fp fun a => Φ.sec (sl fp a τ) (sl fp a ξ)
  a τ := ∑ a, c a * Φ.a (sl fp a τ)
  θ i τ := BlockProductFunction fp fun a => Φ.θ (i a) (sl fp a τ)
  P τ := bk fp (ix r g) fun a => Φ.P (sl fp a τ)
  η τ := bk fp (ix r g) fun a => Φ.η (sl fp a τ)
def LinearFamilyPower (r : ℕ) (Z : Lin n g) : Lin (r * n) (r * g) where
  toFun τ := bk fp fp fun a => Z (sl fp a τ)
  map_add' x y := matrix_ext_blocks fp fp fun a i b j => by
    have : ∀ a, sl fp a (x + y) = sl fp a x + sl fp a y := fun _ => rfl
    by_cases h : a = b <;> simp [blockDiagonalMatrix_apply_equiv, h, this]
  map_smul' t x := by
    rw [reindexedBlockDiagonal_smul]; exact congrArg _ (funext fun a => map_smul Z t (sl fp a x))
theorem period_familyPower (τ) : (pw Φ d c).per τ = bk (ix r g) (ix r g) fun a => Φ.per (sl fp a τ) := by
  simp only [Raw.per, ← reindexedBlockDiagonal_smul]
  refine congrArg _ (matrix_ext_blocks (ix r g) (ix r g) fun a i b j => ?_)
  rw [blockDiagonalMatrix_apply_equiv]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [powerIndex_castAdd]
    exact (congrFun (Fin.addCases_left (motive := fun _ => Fin _ → ℂ) _) _).trans ((blockDiagonalMatrix_apply_equiv fp (ix r g) (fun a => Φ.P (sl fp a τ)) (a, i) (b, j)).trans
      (if_congr .rfl (congrFun (Fin.addCases_left (motive := fun _ => Fin _ → ℂ) i) j).symm rfl))
  · rw [powerIndex_natAdd]
    exact (congrFun (Fin.addCases_right (motive := fun _ => Fin _ → ℂ) _) _).trans ((blockDiagonalMatrix_apply_equiv fp (ix r g) (fun a => Φ.η (sl fp a τ)) (a, i) (b, j)).trans
      (if_congr .rfl (congrFun (Fin.addCases_right (motive := fun _ => Fin _ → ℂ) i) j).symm rfl))
theorem psi_familyPower (i x τ) : (pw Φ d c).Ψ i x τ = BlockProductFunction fp fun a => Φ.Ψ (i a) (sl (ix r g) a x) (sl fp a τ) := funext fun z => by
  have p : ∀ a (u v : Fin (r * g) → ℂ), sl fp a (u + v) = sl fp a u + sl fp a v := fun _ _ _ => rfl
  have q : ∀ a (t : ℂ) (v : Fin (r * g) → ℂ), sl fp a (t • v) = t • sl fp a v := fun _ _ _ => rfl
  simp only [Raw.Ψ, BlockProductFunction, pw, Finset.prod_mul_distrib, ← exp_sum, dot_sl (r := r) fp, p, q, sl_mv, Finset.sum_neg_distrib]

structure Adm : Prop where
  le : K₀ ≤ K₁
  fin : FiniteDimensional ℚ K₁
  b0 : Φ.b ≠ 0
  ne : (pw Φ d c).T.Nonempty
  dv : ∀ a, ∃ e : MP _ (IntegersAwayFrom₂ K₁ Φ.b), ∀ x : _ → ℂ, MvPolynomial.aeval x d = MvPolynomial.aeval (sl fp a x) Φ.d * MvPolynomial.aeval x e
  rt : ∀ a, ∃ Q : Polynomial (MP _ (IntegersAwayFrom₂ K₁ Φ.b)), ∀ τ ∈ (pw Φ d c).T, MvPolynomial.aeval (yp Φ τ) d * Φ.a (sl fp a τ) =
    Q.eval₂ (MvPolynomial.aeval (yp Φ τ)).toRingHom ((pw Φ d c).a τ)
  et : ∃ B u w : Polynomial (MP _ (IntegersAwayFrom₂ K₁ Φ.b)), B.Monic ∧ u * B + w * B.derivative = Polynomial.C d ∧
    ∀ τ ∈ (pw Φ d c).T, B.eval₂ (MvPolynomial.aeval (yp Φ τ)).toRingHom ((pw Φ d c).a τ) = 0

theorem ev_reg (Q : Polynomial (MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b))) : (fun τ => Q.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ)) ∈ Φ.Reg := by
  induction Q using Polynomial.induction_on' with
  | add p q a b => simp only [Polynomial.eval₂_add]; exact add_mem a b
  | monomial k c =>
    simp only [Polynomial.eval₂_monomial]
    exact mul_mem (K.pol_reg c) (pow_mem (Algebra.subset_adjoin (.inl rfl)) k)

variable {Φ d c}
theorem Adm.lift (h : Adm Φ d c) (a) : ∀ f ∈ Φ.Reg, ∃ f' ∈ (pw Φ d c).Reg, ∀ τ ∈ (pw Φ d c).T, f' τ = f (sl fp a τ) := by
  intro f hf
  have di : _ ∈ (pw Φ d c).Reg := Algebra.subset_adjoin (.inr (.inl rfl))
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | ⟨i, rfl⟩
    · obtain ⟨Q, q⟩ := h.rt a
      exact ⟨_, mul_mem di (ev_reg (pw Φ d c) Q), fun τ hτ => (inv_mul_eq_iff_eq_mul₀ hτ.2).2 (q τ hτ).symm⟩
    · obtain ⟨e, q⟩ := h.dv a
      refine ⟨_, mul_mem (K.pol_reg (Φ := pw Φ d c) e) di, fun τ hτ => ?_⟩
      have := right_ne_zero_of_mul (q _ ▸ hτ.2)
      change MvPolynomial.aeval (yp Φ τ) e * (MvPolynomial.aeval (yp Φ τ) d)⁻¹ = (MvPolynomial.aeval (Φ.y _) Φ.d)⁻¹
      rw [q, show sl fp a (yp Φ τ) = _ from sl_gl ..]; field_simp
    · exact ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨fp (a, i), rfl⟩)), fun τ _ => gl_ap fp (fun a => Φ.y (sl fp a τ)) a i⟩
  | algebraMap s => exact ⟨_, Subalgebra.algebraMap_mem _ ⟨s, K.localisedIntegers_mono h.le h.b0 dvd_rfl s.2⟩, fun _ _ => rfl⟩
  | add f g _ _ a b =>
    obtain ⟨f', a, a'⟩ := a
    obtain ⟨g', b, b'⟩ := b
    exact ⟨_, add_mem a b, fun τ hτ => by simp only [Pi.add_apply, a' τ hτ, b' τ hτ]⟩
  | mul f g _ _ a b =>
    obtain ⟨f', a, a'⟩ := a
    obtain ⟨g', b, b'⟩ := b
    exact ⟨_, mul_mem a b, fun τ hτ => by simp only [Pi.mul_apply, a' τ hτ, b' τ hτ]⟩

end MumfordTateTateForms.LG.LevelRing.A
