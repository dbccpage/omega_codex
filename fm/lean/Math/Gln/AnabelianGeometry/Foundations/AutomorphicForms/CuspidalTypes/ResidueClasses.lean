import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.FrobeniusOrder
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.LocalForms
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {v : P ka K} {π : Kˣ}

def ResidueClassAtPlace (v : P ka K) (x : K) : FunctionFieldLFunctionRoots.PlaceResidueField ka K v := if h : x ∈ v.1 then IsLocalRing.residue v.1 ⟨x, h⟩ else 0
def AffineRootScale (π : Kˣ) (i : Fin (k + 1)) : Kˣ := if i = Fin.last k then π else 1
def AffineSimpleCoord (π : Kˣ) (h : GL (Fin (k + 1)) K) (i : Fin (k + 1)) : K := (h.val - 1) i (i + 1) / AffineRootScale π i
def MemProUnipotentIwahori (v : P ka K) (π : Kˣ) (h : GL (Fin (k + 1)) K) : Prop := ∀ a b, v.1.valuation ((h.val - 1) a b) ≤ if b ≤ a then v.1.valuation (π : K) else 1

theorem residueClass_coe (x : v.1) : ResidueClassAtPlace v x = IsLocalRing.residue v.1 x := dif_pos x.2
theorem residueClass_add {x y : K} (hx : x ∈ v.1) (hy : y ∈ v.1) : ResidueClassAtPlace v (x + y) = ResidueClassAtPlace v x + ResidueClassAtPlace v y := by
  lift x to v.1 using hx; lift y to v.1 using hy
  rw [residueClass_coe, residueClass_coe, ← map_add, ← residueClass_coe]; rfl
theorem residueClass_mul {x y : K} (hx : x ∈ v.1) (hy : y ∈ v.1) : ResidueClassAtPlace v (x * y) = ResidueClassAtPlace v x * ResidueClassAtPlace v y := by
  lift x to v.1 using hx; lift y to v.1 using hy
  rw [residueClass_coe, residueClass_coe, ← map_mul, ← residueClass_coe]; rfl
theorem residueClass_sum_and_prod {I : Type} [Fintype I] {x : I → K} (hx : ∀ i, x i ∈ v.1) :
    ResidueClassAtPlace v (∑ i, x i) = ∑ i, ResidueClassAtPlace v (x i) ∧ ResidueClassAtPlace v (∏ i, x i) = ∏ i, ResidueClassAtPlace v (x i) := by
  obtain ⟨y, rfl⟩ : ∃ y : I → v.1, x = fun i => (y i : K) := ⟨fun i => ⟨x i, hx i⟩, rfl⟩
  simp only [residueClass_coe, ← map_sum, ← map_prod]
  rw [← residueClass_coe, ← residueClass_coe]
  exact ⟨congrArg _ (map_sum v.1.subtype y _).symm, congrArg _ (map_prod v.1.subtype y _).symm⟩
theorem residueClass_eq_zero_iff {x : K} (hx : x ∈ v.1) : ResidueClassAtPlace v x = 0 ↔ v.1.valuation x < 1 := by
  lift x to v.1 using hx
  rw [residueClass_coe, IsLocalRing.residue_eq_zero_iff, v.1.valuation_lt_one_iff]
theorem residueClass_resLift (r : FunctionFieldLFunctionRoots.PlaceResidueField ka K v) : FunctionFieldLFunctionRoots.resLift v r ∈ v.1 ∧ ResidueClassAtPlace v (FunctionFieldLFunctionRoots.resLift v r) = r := by
  obtain ⟨c, h, e⟩ := FunctionFieldLFunctionRoots.exists_residue_eq_and_resLift_eq v r
  rw [e]; exact ⟨c.2, (residueClass_coe c).trans h⟩

theorem exists_addChar_residueClass (χ : AddChar K Om) (h : ∀ x, v.1.valuation x < 1 → χ x = 1) :
    ∃ Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om, ∀ x ∈ v.1, χ x = Ψ (ResidueClassAtPlace v x) := by
  have key : ∀ x ∈ v.1, χ x = χ (FunctionFieldLFunctionRoots.resLift v (ResidueClassAtPlace v x)) := fun x hx => by
    lift x to v.1 using hx
    rw [residueClass_coe, ← sub_add_cancel (FunctionFieldLFunctionRoots.resLift v _) (x : K), AddChar.map_add_eq_mul, h _ (FunctionFieldLFunctionRoots.valuation_resLift_residue_sub_lt_one v x), one_mul]
  refine ⟨⟨fun r => χ (FunctionFieldLFunctionRoots.resLift v r), h _ ((residueClass_eq_zero_iff (residueClass_resLift 0).1).1 (residueClass_resLift 0).2), fun a b => ?_⟩, key⟩
  rw [← AddChar.map_add_eq_mul, key _ (add_mem (residueClass_resLift a).1 (residueClass_resLift b).1), residueClass_add (residueClass_resLift a).1 (residueClass_resLift b).1,
    (residueClass_resLift a).2, (residueClass_resLift b).2]

theorem affineSimpleCoord_castSucc (h : GL (Fin (k + 1)) K) (i : Fin k) : AffineSimpleCoord π h i.castSucc = h.val i.castSucc i.succ := by
  simp [AffineSimpleCoord, AffineRootScale, (Fin.castSucc_lt_last i).ne, Matrix.one_apply, (Fin.castSucc_lt_succ (i := i)).ne]
theorem affineSimpleCoord_last (h : GL (Fin (k + 1)) K) : AffineSimpleCoord π h (Fin.last k) = (h.val - 1) (Fin.last k) 0 / π := by
  simp [AffineSimpleCoord, AffineRootScale]
theorem valuation_units_pos (v : P ka K) (π : Kˣ) : 0 < v.1.valuation (π : K) := by simp [zero_lt_iff]

theorem affineSimpleCoord_mem {h : GL (Fin (k + 1)) K} (hh : MemProUnipotentIwahori v π h) (i) : AffineSimpleCoord π h i ∈ v.1 := by
  rw [← v.1.valuation_le_one_iff, AffineSimpleCoord, map_div₀, div_le_one₀ (valuation_units_pos _ _)]
  have := hh i (i + 1)
  cases i using Fin.lastCases with
  | last => simpa [AffineRootScale] using this
  | cast i => simpa [AffineRootScale, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_succ (i := i)).not_ge] using this

theorem residueClass_affineSimpleCoord_mul (hπ : B.IsUnif v (π : K)) {h h' : GL (Fin (k + 1)) K} (hh : MemProUnipotentIwahori v π h) (hh' : MemProUnipotentIwahori v π h') (i) :
    ResidueClassAtPlace v (AffineSimpleCoord π (h * h') i) = ResidueClassAtPlace v (AffineSimpleCoord π h i) + ResidueClassAtPlace v (AffineSimpleCoord π h' i) := by
  have e : (h * h').val - 1 = (h.val - 1) + (h'.val - 1) + (h.val - 1) * (h'.val - 1) := by rw [Units.val_mul]; noncomm_ring
  have l : v.1.valuation (((h.val - 1) * (h'.val - 1)) i (i + 1) / AffineRootScale π i) < 1 := by
    refine lt_of_le_of_lt ?_ hπ.1
    rw [map_div₀, div_le_iff₀ (valuation_units_pos _ _), Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun b _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (hh i b) (hh' b (i + 1))).trans ?_
    cases i using Fin.lastCases with
    | last => simp [AffineRootScale, Fin.le_last]
    | cast i =>
      by_cases hb : b ≤ i.castSucc
      · simp [AffineRootScale, (Fin.castSucc_lt_last i).ne, hb, (Fin.le_castSucc_iff.1 hb).not_ge]
      · simp [AffineRootScale, (Fin.castSucc_lt_last i).ne, hb, Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hb)]
  have l' := (v.1.valuation_le_one_iff _).1 l.le
  have e' : AffineSimpleCoord π (h * h') i = AffineSimpleCoord π h i + AffineSimpleCoord π h' i + ((h.val - 1) * (h'.val - 1)) i (i + 1) / AffineRootScale π i := by
    simp only [AffineSimpleCoord, e, Matrix.add_apply, add_div]
  rw [e', residueClass_add (add_mem (affineSimpleCoord_mem hh i) (affineSimpleCoord_mem hh' i)) l', (residueClass_eq_zero_iff l').2 l, add_zero, residueClass_add (affineSimpleCoord_mem hh i) (affineSimpleCoord_mem hh' i)]

theorem residueClass_affineSimpleCoord_eq_zero (hπ : B.IsUnif v (π : K)) {h : GL (Fin (k + 1)) K} (hh : Cong v 2 h) (i) : ResidueClassAtPlace v (AffineSimpleCoord π h i) = 0 := by
  have l : v.1.valuation (AffineSimpleCoord π h i) < 1 := by
    refine lt_of_le_of_lt ?_ hπ.1
    rw [AffineSimpleCoord, map_div₀, div_le_iff₀ (valuation_units_pos _ _)]
    refine (hh.2 _ hπ _ _).trans ?_
    rw [zpow_two]
    refine mul_le_mul' le_rfl ?_
    unfold AffineRootScale
    split_ifs
    · exact le_rfl
    · simpa using hπ.1.le
  exact (residueClass_eq_zero_iff ((v.1.valuation_le_one_iff _).1 l.le)).2 l

theorem exists_monomial_matrix_conj (σ : Equiv.Perm (Fin k)) (s : Fin k → Kˣ) : ∃ m : GL (Fin k) K, v.1.valuation m.val.det = v.1.valuation ((∏ i, s i : Kˣ) : K) ∧
    ∀ (h : GL (Fin k) K) a b, ((m * h * m⁻¹).val - 1) a b = s a * (h.val - 1) (σ a) (σ b) / s b := by
  have d : v.1.valuation (diagonal (fun i => (s i : K)) * σ.permMatrix K).det = v.1.valuation ((∏ i, s i : Kˣ) : K) := by
    rw [det_mul, det_permutation, det_diagonal, map_mul]
    rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ fun e => (valuation_units_pos v _).ne' (by rw [← d, e, map_zero]), d, fun h a b => ?_⟩
  generalize hm : GeneralLinearGroup.mkOfDetNeZero (diagonal (fun i => (s i : K)) * σ.permMatrix K) _ = m
  have hv : ∀ a b, m.val a b = if σ a = b then (s a : K) else 0 := fun a b => by
    rw [← hm]
    show (diagonal (fun i => (s i : K)) * σ.permMatrix K) a b = _
    simp [diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have e : ((m * h * m⁻¹).val - 1) * m.val = m.val * (h.val - 1) := by
    rw [sub_mul, mul_sub, ← Units.val_mul, inv_mul_cancel_right, one_mul, mul_one, Units.val_mul]
  have e2 := congrFun (congrFun e a) (σ b)
  generalize (m * h * m⁻¹).val - 1 = y' at e2 ⊢
  generalize h.val - 1 = y at e2 ⊢
  rw [eq_div_iff (s b).ne_zero]
  simpa [Matrix.mul_apply, hv] using e2

theorem exists_conj_rotate_affineSimpleCoord (v : P ka K) (π : Kˣ) : ∃ m : GL (Fin (k + 1)) K, v.1.valuation m.val.det = v.1.valuation (π : K) ∧
    ∀ h, MemProUnipotentIwahori v π h → MemProUnipotentIwahori v π (m * h * m⁻¹) ∧ ∀ i, AffineSimpleCoord π (m * h * m⁻¹) i = AffineSimpleCoord π h (i + 1) := by
  obtain ⟨m, d, H⟩ := exists_monomial_matrix_conj (v := v) (Equiv.addRight (1 : Fin (k + 1))) (AffineRootScale π)
  refine ⟨m, by simpa [AffineRootScale] using d, fun h hh => ⟨fun a b => ?_, fun i => ?_⟩⟩
  · rw [H, map_div₀, div_le_iff₀ (valuation_units_pos _ _), map_mul]
    refine (mul_le_mul' le_rfl (hh _ _)).trans ?_
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      simp [AffineRootScale, (Fin.castSucc_lt_last _).ne, Fin.le_last]
  · simp only [AffineSimpleCoord, H, Equiv.coe_addRight]
    field_simp

theorem exists_torus_conj_affineSimpleCoord (l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) (e : ∏ i, l i = ∏ i, l' i) : ∃ m : GL (Fin (k + 1)) K, v.1.valuation m.val.det = 1 ∧
    ∀ h, MemProUnipotentIwahori v π h → MemProUnipotentIwahori v π (m * h * m⁻¹) ∧ ∀ i, l i * ResidueClassAtPlace v (AffineSimpleCoord π (m * h * m⁻¹) i) = l' i * ResidueClassAtPlace v (AffineSimpleCoord π h i) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ, ∀ i, u (i + 1) = u i * (l i / l' i) := by
    refine ⟨fun i => Fin.partialProd (fun i => l i / l' i) i.castSucc, fun i => ?_⟩
    beta_reduce
    rw [← Fin.partialProd_succ]
    cases i using Fin.lastCases with
    | last =>
      have : (List.ofFn fun i => l i / l' i).take (k + 1) = List.ofFn fun i => l i / l' i := List.take_of_length_le (by simp)
      rw [Fin.last_add_one, Fin.castSucc_zero, Fin.partialProd_zero, Fin.partialProd, Fin.succ_last, Fin.val_last, this, List.prod_ofFn,
        Finset.prod_div_distrib, e, div_self']
    | cast i => rw [Fin.coeSucc_eq_succ, Fin.succ_castSucc]
  obtain ⟨m, d, H⟩ := exists_monomial_matrix_conj (v := v) 1 fun i => Units.mk0 _ (FunctionFieldLFunctionRoots.resLift_ne_zero v (u i))
  refine ⟨m, by simpa [FunctionFieldLFunctionRoots.valuation_resLift_unit] using d, fun h hh => ?_⟩
  have h1 : MemProUnipotentIwahori v π (m * h * m⁻¹) := fun a b => by
    rw [H]; simpa [FunctionFieldLFunctionRoots.valuation_resLift_unit] using hh a b
  refine ⟨h1, fun i => ?_⟩
  have e2 : AffineSimpleCoord π (m * h * m⁻¹) i * FunctionFieldLFunctionRoots.resLift v (u (i + 1)).1 = FunctionFieldLFunctionRoots.resLift v (u i).1 * AffineSimpleCoord π h i := by
    have := FunctionFieldLFunctionRoots.resLift_ne_zero v (u (i + 1))
    simp only [AffineSimpleCoord, H, Equiv.Perm.coe_one, id, Units.val_mk0]
    field_simp
  have e3 := congrArg (ResidueClassAtPlace v) e2
  rw [residueClass_mul (affineSimpleCoord_mem h1 i) (residueClass_resLift _).1, residueClass_mul (residueClass_resLift _).1 (affineSimpleCoord_mem hh i), (residueClass_resLift _).2, (residueClass_resLift _).2, hu] at e3
  have := (u i).ne_zero
  have := (l' i).ne_zero
  simp only [Units.val_mul, Units.val_div_eq_div_val] at e3
  field_simp at e3
  linear_combination e3
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
