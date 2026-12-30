import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.RankinSelbergFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

section
variable {R : Type} [CommRing R] {n m : ℕ}
theorem weyl_mul_self (le : m ≤ n) : partialLongWeylElement R n m * partialLongWeylElement R n m = 1 := by
  ext i k
  by_cases h : i.val < m
  · rw [mul_apply, Finset.sum_eq_single i] <;> simp +contextual [partialLongWeylElement, h, h.not_ge, one_apply, eq_comm]
  · have := i.2
    rw [mul_apply, Finset.sum_eq_single ⟨n + m - 1 - i, by omega⟩]
    · simp only [partialLongWeylElement, of_apply, one_apply, Fin.ext_iff]
      rw [if_pos (by omega), one_mul]; congr 1; apply propext; omega
    · intro b _ hb
      simp only [partialLongWeylElement, of_apply, ne_eq, Fin.ext_iff] at hb ⊢
      rw [if_neg (by omega), zero_mul]
    · simp
theorem weyl_transpose (n m : ℕ) : (partialLongWeylElement R n m)ᵀ = partialLongWeylElement R n m := by
  ext i k; have := i.2; have := k.2
  simp only [partialLongWeylElement, transpose_apply, of_apply, Fin.ext_iff]; congr 1; apply propext; omega
theorem weyl_self (n : ℕ) : partialLongWeylElement R n n = 1 := by
  ext i k; have := i.2; simp [partialLongWeylElement, one_apply, this.not_ge]
variable (R) in
def weylUnit (le : m ≤ n) : GL (Fin n) R := ⟨partialLongWeylElement R n m, partialLongWeylElement R n m, weyl_mul_self le, weyl_mul_self le⟩
theorem weylUnit_mul_self (le : m ≤ n) : weylUnit R le * weylUnit R le = 1 := Units.ext (weyl_mul_self le)
theorem weylUnit_self : weylUnit R (le_refl n) = 1 := Units.ext (weyl_self n)
theorem transposeInv_mul (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul h.inv g.inv)
theorem transposeInv_one : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext transpose_one
theorem transposeInv_transposeInv₃ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := rfl
theorem transposeInv_inv (g : GL (Fin n) R) : transposeInverse₃ g⁻¹ = (transposeInverse₃ g)⁻¹ := rfl
theorem transposeInv_weylUnit (le : m ≤ n) : transposeInverse₃ (weylUnit R le) = weylUnit R le := Units.ext (weyl_transpose n m)
theorem transposeInv_blockEmbedding (le : m ≤ n) (h : GL (Fin m) R) : transposeInverse₃ (up le h) = up le (transposeInverse₃ h) := by
  refine Units.ext ?_
  show (1 + inc R n m * (h.inv - 1) * (inc R n m)ᵀ)ᵀ = 1 + inc R n m * (h.invᵀ - 1) * (inc R n m)ᵀ
  simp [transpose_mul, transpose_add, transpose_sub, Matrix.mul_assoc]
theorem transposeInv_diag (t : Fin n → Rˣ) : transposeInverse₃ (dg t) = dg t⁻¹ := Units.ext (diagonal_transpose _)
theorem up_self (h : GL (Fin n) R) : up (le_refl n) h = h := (reductionTheory_matrix_holds R n).reductionTheoryField1.1 h
theorem up_apply (le : m ≤ n) (h : GL (Fin m) R) (i k : Fin n) :
    (up le h).val i k = if hh : i.val < m ∧ k.val < m then h.val ⟨i, hh.1⟩ ⟨k, hh.2⟩ else if i = k then 1 else 0 := ((reductionTheory_matrix_holds R n).up m le h).2.2.2.2 i k
theorem det_up (le : m ≤ n) (h : GL (Fin m) R) : (up le h).val.det = h.val.det := congrArg Units.val ((reductionTheory_matrix_holds R n).up m le h).1
theorem embed_diagonal_eq_diagonal_dite (le : m ≤ n) (t : Fin m → Rˣ) : up le (dg t) = dg fun i => if h : i.val < m then t ⟨i, h⟩ else 1 := by
  ext i k
  rw [up_apply]
  simp only [dg, diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
theorem weylUnit_up (le : m ≤ n) (h : GL (Fin m) R) : weylUnit R le * up le h = up le h * weylUnit R le := by
  refine Units.ext ?_
  have e : partialLongWeylElement R n m * inc R n m = inc R n m := by
    ext i k; have := k.2
    rw [mul_apply, Finset.sum_eq_single (k.castLE le)]
    · simp only [partialLongWeylElement, inc, of_apply, Fin.ext_iff, Fin.val_castLE, if_true, mul_one]; congr 1; apply propext; omega
    · intro b _ hb; simp only [inc, of_apply, ne_eq, Fin.ext_iff, Fin.val_castLE] at hb ⊢; simp [hb]
    · simp
  have e' : (inc R n m)ᵀ * partialLongWeylElement R n m = (inc R n m)ᵀ := by rw [← weyl_transpose, ← transpose_mul, e]
  show partialLongWeylElement R n m * (1 + inc R n m * (h.val - 1) * (inc R n m)ᵀ) = (1 + inc R n m * (h.val - 1) * (inc R n m)ᵀ) * partialLongWeylElement R n m
  rw [mul_add, add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc _ _ (partialLongWeylElement R n m), e', mul_one, one_mul]
theorem weylUnit_mul_diag (t : Fin n → Rˣ) : weylUnit R n.zero_le * dg t = dg (fun i => t i.rev) * weylUnit R n.zero_le := by
  ext i k
  simp only [weylUnit, dg, Units.val_mul, mul_diagonal, diagonal_mul, partialLongWeylElement, of_apply]
  split_ifs with h
  · rw [one_mul, mul_one, show k = i.rev from Fin.ext (by rw [Fin.val_rev]; omega)]
  · simp
theorem diag_mul_diag₂ (t t' : Fin n → Rˣ) : dg t * dg t' = dg (t * t') := ((reductionTheory_matrix_holds R n).dg.1 t t').symm
theorem diagonal_units_inv₂ (t : Fin n → Rˣ) : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl
theorem scalarUnit_eq_diagonal_const (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R) = dg fun _ => z := by ext i k; simp [blockScalarDiagonal, dg, diagonal_apply]
theorem scalarUnit_commute (z : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n z * g = g * blockScalarDiagonal n z := by ext i k; simp [scalarUnit_eq_diagonal_const, dg, mul_comm]
theorem uni_one : Uni (1 : GL (Fin n) R) := fun a b _ => one_apply
theorem uni_mul {u u' : GL (Fin n) R} (h : Uni u) (h' : Uni u') : Uni (u * u') := have M := reductionTheory_matrix_holds R n; (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
theorem uni_inv {u : GL (Fin n) R} (h : Uni u) : Uni u⁻¹ := have M := reductionTheory_matrix_holds R n; (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 h))
theorem uni_det {u : GL (Fin n) R} (h : Uni u) : u.val.det = 1 := congrArg Units.val (((reductionTheory_matrix_holds R n).z0 u).2.2.2.2.2.2 h)
theorem sup_one : sup 0 (1 : GL (Fin n) R) = 0 := by simpa using (reductionTheory_matrix_holds R n).sup 0 1 1 uni_one uni_one
theorem sup_mul {u u' : GL (Fin n) R} (h : Uni u) (h' : Uni u') : sup 0 (u * u') = sup 0 u + sup 0 u' := (reductionTheory_matrix_holds R n).sup 0 _ _ h h'
theorem sup_inv {u : GL (Fin n) R} (h : Uni u) : sup 0 u⁻¹ = -sup 0 u := eq_neg_of_add_eq_zero_right (by rw [← sup_mul h (uni_inv h), mul_inv_cancel, sup_one])
theorem sup_eq_trace (g : GL (Fin n) R) : sup 0 g = (shift R n * g.val).trace := by
  simp only [sup, trace, diag, mul_apply, shift, of_apply, zero_le, true_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; simp only [eq_comm]
theorem uni_up (le : m ≤ n) {u : GL (Fin m) R} (h : Uni u) : Uni (up le u) ∧ sup 0 (up le u) = sup 0 u := ⟨((reductionTheory_matrix_holds R n).z0 _).1.2 ((((reductionTheory_matrix_holds R n).up m le u).2.1 0 m.zero_le).2 (((reductionTheory_matrix_holds R m).z0 _).1.1 h)), ((reductionTheory_matrix_holds R n).up m le u).2.2.2.1 0⟩
theorem unipotent_diag_conj {u : GL (Fin n) R} (h : Uni u) (t : Fin n → Rˣ) : Uni (dg t * u * (dg t)⁻¹) := fun a b e => by
  simp only [diagonal_units_inv₂, Units.val_mul]; simp only [dg, mul_diagonal, diagonal_mul, h a b e]
  split_ifs with c <;> simp [c]
theorem uni_weyl {u : GL (Fin n) R} (h : Uni u) :
    Uni (weylUnit R n.zero_le * transposeInverse₃ u * weylUnit R n.zero_le) ∧ sup 0 (weylUnit R n.zero_le * transposeInverse₃ u * weylUnit R n.zero_le) = -sup 0 u := by
  have e (a b : Fin n) : (weylUnit R n.zero_le * transposeInverse₃ u * weylUnit R n.zero_le).val a b = u⁻¹.val b.rev a.rev := by
    have w (a b : Fin n) : partialLongWeylElement R n 0 a b = if b = a.rev then 1 else 0 := by
      have := a.2; simp only [partialLongWeylElement, of_apply, Fin.ext_iff, Fin.val_rev]; congr 1; apply propext; omega
    simp only [Units.val_mul, weylUnit, mul_apply, w, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b.rev (fun x _ hx => if_neg fun c => hx (by rw [c, Fin.rev_rev])) (by simp), if_pos b.rev_rev.symm]
    rfl
  refine ⟨fun a b c => by rw [e, uni_inv h _ _ (Fin.rev_le_rev.2 c)]; simp [eq_comm], ?_⟩
  rw [← sup_inv h]; simp only [sup, e]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun b => Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
  have := a.2; have := b.2
  simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; apply propext; omega
theorem lastRow_mul₂ (g h : GL (Fin n) R) : lastRow₄ (g * h) = lastRow₄ g ᵥ* h.val := (reductionTheory_matrix_holds R n).lrow g h
theorem lastRow_unipotent_mul₄ {u : GL (Fin n) R} (h : Uni u) (g : GL (Fin n) R) : lastRow₄ (u * g) = lastRow₄ g := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · rw [lastRow_mul₂, (((reductionTheory_matrix_holds R _).z0 u).2.2.2.2.2.1 n.succ_pos).1 fun a b _ => h a b, ← lastRow_mul₂, one_mul]
theorem lastRow_succ (g : GL (Fin (n + 1)) R) : lastRow₄ g = g.val (Fin.last n) := by
  rw [lastRow₄, lastEntry, Finset.sum_eq_single (Fin.last n)] <;> simp +contextual [Fin.ext_iff]
end

section
variable {H : Type} [Group H]
theorem act_single (y : H) (a : ℂ) (W : H → ℂ) (g : H) : act (Finsupp.single y a) W g = a * W (g * y) := Finsupp.sum_single_index (zero_mul _)
theorem act_add (ν ν' : H →₀ ℂ) (W : H → ℂ) : act (ν + ν') W = act ν W + act ν' W := funext fun g => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
theorem act_smul (a : ℂ) (ν : H →₀ ℂ) (W : H → ℂ) : act (a • ν) W = a • act ν W := funext fun g => by
  rw [act, Finsupp.sum_smul_index (by simp), Pi.smul_apply, act, smul_eq_mul, Finsupp.mul_sum]; simp only [mul_assoc]
theorem act_mapDomain {H' : Type} (j : H' → H) (ν : H' →₀ ℂ) (W : H → ℂ) (g : H) : act (ν.mapDomain j) W g = ν.sum fun y c => c * W (g * j y) := Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])
theorem act_act (ν ν' : H →₀ ℂ) : ∃ ρ : H →₀ ℂ, ∀ {H' : Type} [Group H'] (j : H →* H') (W : H' → ℂ), act (ρ.mapDomain j) W = act (ν.mapDomain j) (act (ν'.mapDomain j) W) := by
  refine ⟨ν.sum fun y c => (c • ν').mapDomain (y * ·), fun j W => funext fun g => ?_⟩
  simp only [act_mapDomain]
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  simp only [mul_assoc, map_mul]
theorem act_act' (ν ν' : H →₀ ℂ) : ∃ ρ : H →₀ ℂ, ∀ W, act ρ W = act ν (act ν' W) := by
  obtain ⟨ρ, h⟩ := act_act ν ν'
  exact ⟨ρ, fun W => by simpa [show ⇑(MonoidHom.id H) = id from rfl, Finsupp.mapDomain_id] using h (MonoidHom.id H) W⟩
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {ψ : AddChar (kv v) ℂ} {W : GLv v n → ℂ} {t : kv v}
theorem extendByZero_val (W : GLv v n → ℂ) (g : GLv v n) : ex0 W (of.symm g.val) = W g := by
  have : IsUnit (of (of.symm g.val)) := g.isUnit
  rw [ex0, dif_pos this]; exact congrArg W (Units.ext rfl)
theorem entry_mul {l : ℕ} {x : Matrix (Fin n) (Fin m) (kv v)} {y : Matrix (Fin m) (Fin l) (kv v)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ∀ i k, ‖x i k‖ ≤ a) (hy : ∀ i k, ‖y i k‖ ≤ b) (i k) :
    ‖(x * y) i k‖ ≤ a * b := WeightedShifting.HoweGaussDecomposition.sum_le (mul_nonneg ha hb) fun j => (norm_mul_le _ _).trans (mul_le_mul (hx _ _) (hy _ _) (norm_nonneg _) ha)
theorem entry_one (i k : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (kv v)) i k‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
theorem det_le {x : Matrix (Fin n) (Fin n) (kv v)} (h : ∀ i k, ‖x i k‖ ≤ 1) : ‖x.det‖ ≤ 1 := WeightedShifting.MatrixNormsChangeOfVariables.norm_det (x := of.symm x) ((WeightedShifting.norm_le_iff zero_le_one).2 h)
theorem mem_integralGL_iff_norm_inv_le_one {g : GLv v n} : g ∈ KO v n ↔ ∀ i k, ‖g.val i k‖ ≤ 1 ∧ ‖g⁻¹.val i k‖ ≤ 1 := (adelicAnalysis_aux_three_holds K n).ko v g
theorem mem_integralGL_iff_norm_det_eq_one {g : GLv v n} : g ∈ KO v n ↔ (∀ i k, ‖g.val i k‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := by
  refine mem_integralGL_iff_norm_inv_le_one.trans ⟨fun h => ⟨fun i k => (h i k).1, ?_⟩, fun h i k => ⟨h.1 i k, ?_⟩⟩
  · have a := det_le fun i k => (h i k).1
    have b := det_le fun i k => (h i k).2
    have c : ‖g.val.det‖ * ‖g⁻¹.val.det‖ = 1 := by rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
    nlinarith [norm_nonneg g.val.det, norm_nonneg g⁻¹.val.det]
  · rw [coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, norm_smul, norm_inv, h.2, inv_one, one_mul, adjugate_apply]
    refine det_le fun a b => ?_
    rw [updateRow_apply]; split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact h.1 a b
theorem mem_Kl (ht : ‖t‖ < 1) {g : GLv v n} : g ∈ PrincipalCongruenceSubgroup₉ v n t ↔ ∀ i k, ‖(g.val - 1) i k‖ ≤ ‖t‖ := ⟨fun h => h.2, fun h => ⟨mem_integralGL_iff_norm_det_eq_one.2 ⟨fun i k => by
    simpa using WeightedShifting.HoweGaussDecomposition.add_le ((h i k).trans ht.le) (entry_one i k), (WeightedShifting.MatrixNormsChangeOfVariables.unit (of.symm g.val) (((WeightedShifting.norm_le_iff (norm_nonneg t)).2 h).trans_lt ht)).1⟩, h⟩⟩
theorem exists_Kl (ht : ‖t‖ < 1) {x : Matrix (Fin n) (Fin n) (kv v)} (h : ∀ i k, ‖(x - 1) i k‖ ≤ ‖t‖) : ∃ g ∈ PrincipalCongruenceSubgroup₉ v n t, g.val = x := by
  have a : ‖x.det‖ = 1 := (WeightedShifting.MatrixNormsChangeOfVariables.unit (of.symm x) (((WeightedShifting.norm_le_iff (norm_nonneg t)).2 h).trans_lt ht)).1
  have b : x.det ≠ 0 := fun e => by simp [e] at a
  exact ⟨GeneralLinearGroup.mkOfDetNeZero x b, (mem_Kl ht).2 h, rfl⟩
variable (v) in
def congr (n : ℕ) (t : kv v) : Subgroup (GLv v n) where
  carrier := PrincipalCongruenceSubgroup₉ v n t
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun i k => by
    rw [show (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) by rw [Units.val_mul]; noncomm_ring]
    exact WeightedShifting.HoweGaussDecomposition.add_le (by simpa using entry_mul (norm_nonneg t) zero_le_one ha.2 (mem_integralGL_iff_norm_det_eq_one.1 hb.1).1 i k) (hb.2 i k)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun i k => by
    rw [show a⁻¹.val - 1 = -((a.val - 1) * a⁻¹.val) by rw [sub_mul, ← Units.val_mul]; simp, neg_apply, norm_neg]
    simpa using entry_mul (norm_nonneg t) zero_le_one ha.2 (mem_integralGL_iff_norm_det_eq_one.1 (inv_mem ha.1)).1 i k⟩
theorem mem_congr {g : GLv v n} : g ∈ congr v n t ↔ g ∈ PrincipalCongruenceSubgroup₉ v n t := Iff.rfl
theorem conj_sub (o k : GLv v n) : (o * k * o⁻¹).val - 1 = o.val * (k.val - 1) * o⁻¹.val := by
  rw [mul_sub, sub_mul, mul_one, ← Units.val_mul o o⁻¹, mul_inv_cancel]; rfl
theorem Kl_conj {o k : GLv v n} (ho : o ∈ KO v n) (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : o * k * o⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := ⟨mul_mem (mul_mem ho hk.1) (inv_mem ho), fun i j => by
  rw [conj_sub]; simpa using entry_mul (by positivity) zero_le_one (entry_mul zero_le_one (norm_nonneg t) (mem_integralGL_iff_norm_det_eq_one.1 ho).1 hk.2) (mem_integralGL_iff_norm_det_eq_one.1 (inv_mem ho)).1 i j⟩
theorem Kl_mono {t' : kv v} (h : ‖t‖ ≤ ‖t'‖) : PrincipalCongruenceSubgroup₉ v n t ⊆ PrincipalCongruenceSubgroup₉ v n t' := fun _ a => ⟨a.1, fun i k => (a.2 i k).trans h⟩
theorem exists_lt {ε : ℝ} (h : 0 < ε) : ∃ s : kv v, s ≠ 0 ∧ ‖s‖ < ε := by
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨μ, ψ, -, δ, H⟩ := RankinSelbergComponentFactors.standard v
  obtain ⟨a, ha⟩ := H.exists_small h
  exact ⟨a, a.ne_zero, ha⟩
theorem exists_small {t' : kv v} (ht : t ≠ 0) (ht' : t' ≠ 0) : ∃ s : kv v, s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖s‖ ≤ ‖t‖ ∧ ‖s‖ ≤ ‖t'‖ := by
  obtain ⟨s, a, b⟩ := exists_lt (v := v) (lt_min one_pos (lt_min (norm_pos_iff.2 ht) (norm_pos_iff.2 ht')))
  simp only [lt_min_iff] at b
  exact ⟨s, a, b.1, b.2.1.le, b.2.2.le⟩
theorem Kl_small (y : GLv v n) (ht : t ≠ 0) : ∃ t' ≠ 0, ∀ k ∈ PrincipalCongruenceSubgroup₉ v n t', y⁻¹ * k * y ∈ PrincipalCongruenceSubgroup₉ v n t := by
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  obtain ⟨a, ha⟩ : ∃ a, a = ‖of.symm y⁻¹.val‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = ‖of.symm y⁻¹⁻¹.val‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ norm_nonneg _
  have b0 : 0 ≤ b := hb ▸ norm_nonneg _
  obtain ⟨r, r0, r1⟩ := exists_lt (v := v) (div_pos (norm_pos_iff.2 s0) (by positivity : 0 < a * b + 1))
  refine ⟨r, r0, fun k hk => Kl_mono s2 ((mem_Kl s1).2 fun i j => ?_)⟩
  have := conj_sub y⁻¹ k
  rw [inv_inv] at this hb
  rw [this]
  refine (entry_mul (by positivity) b0 (entry_mul a0 (norm_nonneg r) (fun i k => ha ▸ WeightedShifting.entry_le (of.symm y⁻¹.val) i k) hk.2) (fun i k => hb ▸ WeightedShifting.entry_le (of.symm y.val) i k) i j).trans ?_
  rw [lt_div_iff₀ (by positivity)] at r1
  nlinarith [norm_nonneg r]
theorem transposeInv_mem_KO {o : GLv v n} (ho : o ∈ KO v n) : transposeInverse₃ o ∈ KO v n := mem_integralGL_iff_norm_inv_le_one.2 fun i k => (mem_integralGL_iff_norm_inv_le_one.1 ho k i).symm
theorem transposeInv_mem_congruenceSubgroup {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : transposeInverse₃ k ∈ PrincipalCongruenceSubgroup₉ v n t := ⟨transposeInv_mem_KO hk.1, fun i j => by
  have := ((congr v n t).inv_mem hk).2 j i
  rw [Matrix.sub_apply, one_apply] at this ⊢
  simp only [eq_comm (a := j)] at this
  exact this⟩
theorem up_mem_KO (le : m ≤ n) {o : GLv v m} (ho : o ∈ KO v m) : up le o ∈ KO v n := mem_integralGL_iff_norm_det_eq_one.2 ⟨fun i k => by
  rw [up_apply]; split_ifs
  · exact (mem_integralGL_iff_norm_det_eq_one.1 ho).1 _ _
  all_goals simp, (det_up le o).symm ▸ (mem_integralGL_iff_norm_det_eq_one.1 ho).2⟩
theorem Kl_up (le : m ≤ n) {k : GLv v m} (hk : k ∈ PrincipalCongruenceSubgroup₉ v m t) : up le k ∈ PrincipalCongruenceSubgroup₉ v n t := ⟨up_mem_KO le hk.1, fun i j => by
  rw [Matrix.sub_apply, up_apply, one_apply]
  by_cases h : i.val < m ∧ j.val < m
  · simpa [h, one_apply, Fin.ext_iff] using hk.2 ⟨i, h.1⟩ ⟨j, h.2⟩
  · simp [h]⟩
theorem map_intCast_mem_integralGL (g : GL (Fin n) ℤ) : GeneralLinearGroup.map (Int.castRingHom (kv v)) g ∈ KO v n := mem_integralGL_iff_norm_inv_le_one.2 fun i k => ⟨IsUltrametricDist.norm_intCast_le_one _ (g.val i k), IsUltrametricDist.norm_intCast_le_one _ (g⁻¹.val i k)⟩
theorem weylUnit_mem_KO (le : m ≤ n) : weylUnit (kv v) le ∈ KO v n := mem_integralGL_iff_norm_inv_le_one.2 fun i k => by
  have : ‖partialLongWeylElement (kv v) n m i k‖ ≤ 1 := by rw [partialLongWeylElement, of_apply]; split_ifs <;> simp
  exact ⟨this, this⟩
theorem isCompact_integralGL₇ : IsCompact (KO v n : Set (GLv v n)) := (s_converseTheoremPreliminaries_St_f1 K v n).2.1
theorem isOpen_Kl (ht : t ≠ 0) : IsOpen (PrincipalCongruenceSubgroup₉ v n t) := by
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  refine Subgroup.isOpen_mono (H₁ := congr v n s) (H₂ := congr v n t) (Kl_mono s2) ?_
  rw [show (congr v n s : Set (GLv v n)) = ⋂ i, ⋂ k, (fun g : GLv v n => (g.val - 1) i k) ⁻¹' Metric.closedBall 0 ‖s‖ by ext g; simpa [mem_congr] using mem_Kl s1]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 s0)).preimage
    ((Units.continuous_val.sub continuous_const).matrix_elem i k)
theorem finite_index (ht : t ≠ 0) (U : Subgroup (GLv v n)) (hU : U ≤ KO v n) : ((congr v n t).subgroupOf U).FiniteIndex := by
  have : CompactSpace (KO v n) := isCompact_iff_compactSpace.1 isCompact_integralGL₇
  have : Finite (KO v n ⧸ (congr v n t).subgroupOf (KO v n)) := Subgroup.quotient_finite_of_isOpen _ ((isOpen_Kl ht).preimage continuous_subtype_val)
  have := Subgroup.finiteIndex_of_finite_quotient (H := (congr v n t).subgroupOf (KO v n))
  exact ⟨fun h => this.1 (Subgroup.relIndex_eq_zero_of_le_right hU h)⟩
theorem gauss (ht : ‖t‖ < 1) {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : ∃ u ∈ PrincipalCongruenceSubgroup₉ v n t, ∃ b ∈ PrincipalCongruenceSubgroup₉ v n t, Uni u ∧ (∀ i j, i < j → b.val i j = 0) ∧ k = u * b := by
  by_cases t0 : t = 0
  · have : k = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => by simpa [t0] using hk.2 i j))
    exact ⟨1, this ▸ hk, 1, this ▸ hk, uni_one, fun i j h => one_apply_ne h.ne, by simp [this]⟩
  have r (d) : WeightedShifting.radius (Units.mk0 t t0 ^ 2) (Units.mk0 t t0) d = ‖t‖ := by simp [WeightedShifting.radius, t0]
  obtain ⟨u, -, b, h1, h2, -, -, h3, h4, h5⟩ := WeightedShifting.HoweGaussDecomposition.clear (δ := Units.mk0 t t0 ^ 2) (e := Units.mk0 t t0) ht (h := of.symm k.val) (fun i j => (r _).symm ▸ hk.2 i j) n
  obtain ⟨u', a, rfl⟩ := exists_Kl ht (x := of u) fun i j => r _ ▸ h2 i j
  obtain ⟨b', c, rfl⟩ := exists_Kl ht (x := of b) fun i j => r _ ▸ h3 i j
  exact ⟨u', a, b', c, h1, fun i j h => h4 i j h (by omega), Units.ext h5⟩
theorem sup_Kl {k k' : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) (hk' : k' ∈ PrincipalCongruenceSubgroup₉ v n t) : ‖sup 0 (k * k') - sup 0 k - sup 0 k'‖ ≤ ‖t‖ ^ 2 := by
  simp only [sup, ← Finset.sum_sub_distrib]
  refine WeightedShifting.HoweGaussDecomposition.sum_le (by positivity) fun i => WeightedShifting.HoweGaussDecomposition.sum_le (by positivity) fun j => ?_
  split_ifs with h
  · have := entry_mul (norm_nonneg t) (norm_nonneg t) hk.2 hk'.2 i j
    rw [show (k.val - 1) * (k'.val - 1) = (k * k').val - k.val - k'.val + 1 by rw [Units.val_mul]; noncomm_ring, Matrix.add_apply, one_apply_ne (fun e => by simp [e] at h), add_zero, ← sq] at this
    exact this
  · simp
theorem smoothOfLevel_iff : IsCongruenceRightInvariant v t W ↔ ∀ k ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, W (g * k) = W g := ⟨fun h k a => h k a.1 a.2, fun h k a b => h k ⟨a, b⟩⟩
theorem smoothOfLevel_mono {t' : kv v} (h : IsCongruenceRightInvariant v t W) (ht : ‖t'‖ ≤ ‖t‖) : IsCongruenceRightInvariant v t' W := smoothOfLevel_iff.2 fun k a => smoothOfLevel_iff.1 h k (Kl_mono ht a)
theorem isLocallyConstant_of_smoothOfLevel (ht : t ≠ 0) (h : IsCongruenceRightInvariant v t W) : IsLocallyConstant W := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  filter_upwards [((isOpen_Kl ht).preimage (continuous_const_mul g⁻¹)).mem_nhds (show g⁻¹ * g ∈ congr v n t by simp)] with y hy
  simpa using smoothOfLevel_iff.1 h _ hy g
theorem exists_smoothOfLevel_act (ν : GLv v n →₀ ℂ) (ht : t ≠ 0) : ∃ t' ≠ 0, ∀ W, IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t' (act ν W) := by
  induction ν using Finsupp.induction_linear with
  | zero => exact ⟨t, ht, fun W _ k _ _ g => rfl⟩
  | add a b ha hb =>
    obtain ⟨s, s0, hs⟩ := ha
    obtain ⟨r, r0, hr⟩ := hb
    obtain ⟨x, x0, -, x1, x2⟩ := exists_small s0 r0
    exact ⟨x, x0, fun W h k c d g => by rw [act_add, Pi.add_apply, Pi.add_apply, smoothOfLevel_mono (hs W h) x1 k c d, smoothOfLevel_mono (hr W h) x2 k c d]⟩
  | single y a =>
    obtain ⟨s, s0, hs⟩ := Kl_small y ht
    refine ⟨s, s0, fun W h => smoothOfLevel_iff.2 fun k c g => ?_⟩
    rw [act_single, act_single, ← smoothOfLevel_iff.1 h _ (hs k c) (g * y)]; simp [mul_assoc]
theorem levelInvariant_row {Φ : (Fin n → kv v) → ℂ} (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) : ∃ t ≠ 0, ∀ k ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, Φ (x ᵥ* k.val) = Φ x := by
  obtain ⟨R, R0, hR⟩ := h'.isBounded.exists_pos_norm_le
  obtain ⟨ε, e0, he⟩ := WeightedShifting.TestFunctionsFourierInversion.lebesgue h R
  obtain ⟨s, s0, s1⟩ := exists_lt (v := v) (div_pos e0 R0)
  have key : ∀ k ∈ PrincipalCongruenceSubgroup₉ v n s, ∀ x, ‖x‖ ≤ R → Φ (x ᵥ* k.val) = Φ x := fun k hk x hx => he x _ hx <| by
    rw [show x ᵥ* k.val - x = x ᵥ* (k.val - 1) by rw [vecMul_sub, vecMul_one]]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => WeightedShifting.HoweGaussDecomposition.sum_le (r := ‖s‖ * R) (f := fun i => x i * (k.val - 1) i j) (by positivity) fun i => ?_) ((lt_div_iff₀ R0).1 s1)
    rw [mul_comm, norm_mul]
    exact mul_le_mul (hk.2 i j) ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) (norm_nonneg _)
  refine ⟨s, s0, fun k hk x => ?_⟩
  by_cases a : ‖x‖ ≤ R
  · exact key k hk x a
  by_cases b : ‖x ᵥ* k.val‖ ≤ R
  · rw [← key _ ((congr v n s).inv_mem hk) _ b, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  · rw [image_eq_zero_of_notMem_tsupport fun c => a (hR _ c), image_eq_zero_of_notMem_tsupport fun c => b (hR _ c)]
theorem Left.act (h : Left ψ W) (ν : GLv v n →₀ ℂ) : Left ψ (act ν W) := fun u g hu => by
  rw [WhittakerRays.act, WhittakerRays.act, Finsupp.mul_sum]; exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, h u _ hu, mul_left_comm]
theorem Central.act {η} (h : Central η W) (ν : GLv v n →₀ ℂ) : Central η (act ν W) := fun u g => by
  rw [WhittakerRays.act, WhittakerRays.act, Finsupp.mul_sum]; exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, h u, mul_left_comm]
theorem IsWhittaker.act (h : IsWhittaker ψ W) (ν : GLv v n →₀ ℂ) : IsWhittaker ψ (act ν W) := have ⟨_, t0, ht⟩ := h.2; have ⟨s, s0, hs⟩ := exists_smoothOfLevel_act ν t0; ⟨h.1.act ν, s, s0, hs W ht⟩
theorem self_mem_translates (W : GLv v n → ℂ) : W ∈ translates W := ⟨Finsupp.single 1 1, funext fun g => by simp [act_single]⟩
theorem act_mem_translates {W' : GLv v n → ℂ} (h : W' ∈ translates W) (ν : GLv v n →₀ ℂ) : act ν W' ∈ translates W := by
  obtain ⟨ν', rfl⟩ := h
  obtain ⟨ρ, e⟩ := act_act' ν ν'
  exact ⟨ρ, e W⟩
theorem right_mem_translates {W' : GLv v n → ℂ} (h : W' ∈ translates W) (a : ℂ) (y : GLv v n) : (fun g => a * W' (g * y)) ∈ translates W := funext (act_single y a W') ▸ act_mem_translates h (Finsupp.single y a)
theorem exists_one (h : W ≠ 0) : ∃ W' ∈ translates W, W' 1 = 1 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h
  exact ⟨_, right_mem_translates (self_mem_translates W) (W y)⁻¹ y, by simpa using inv_mul_cancel₀ hy⟩

theorem sharp_eq (le : m ≤ n) (W : GLv v n → ℂ) (g : GLv v n) : sharp m W g = W (weylUnit _ n.zero_le * transposeInverse₃ g * weylUnit _ le) := by
  rw [← extendByZero_val W]; rfl
theorem sharp_sharp (le : m ≤ n) (W : GLv v n → ℂ) : sharp m (sharp m W) = W := funext fun g => by
  simp only [sharp_eq le, transposeInv_mul, transposeInv_weylUnit, transposeInv_transposeInv₃, ← mul_assoc, weylUnit_mul_self, one_mul]
  rw [mul_assoc, weylUnit_mul_self, mul_one]
theorem sharp_act (le : m ≤ n) (ν : GLv v n →₀ ℂ) (W : GLv v n → ℂ) : sharp m (act ν W) = act (ν.mapDomain fun y => weylUnit _ le * transposeInverse₃ y * weylUnit _ le) (sharp m W) := funext fun g => by
  rw [act_mapDomain]; simp only [sharp_eq le, transposeInv_mul, transposeInv_weylUnit, transposeInv_transposeInv₃, mul_assoc, weylUnit_mul_self, mul_one, act]
theorem sharp_mem_translates (le : m ≤ n) {W' : GLv v n → ℂ} (h : W' ∈ translates W) : sharp m W' ∈ translates (sharp m W) := by
  obtain ⟨ν, rfl⟩ := h
  exact ⟨_, (sharp_act le ν W).symm⟩
theorem Left.sharp (le : m ≤ n) (h : Left ψ W) : Left ψ⁻¹ (sharp m W) := fun u g hu => by
  rw [sharp_eq le, sharp_eq le, AddChar.inv_apply, ← (uni_weyl hu).2, ← h _ _ (uni_weyl hu).1, transposeInv_mul]
  simp only [← mul_assoc]; rw [mul_assoc _ (weylUnit _ n.zero_le) (weylUnit _ n.zero_le), weylUnit_mul_self, mul_one]
theorem smoothOfLevel_sharp (le : m ≤ n) (h : IsCongruenceRightInvariant v t W) : IsCongruenceRightInvariant v t (sharp m W) := smoothOfLevel_iff.2 fun k hk g => by
  rw [sharp_eq le, sharp_eq le, ← smoothOfLevel_iff.1 h _ (Kl_conj (inv_mem (weylUnit_mem_KO le)) (transposeInv_mem_congruenceSubgroup hk)) (_ * transposeInverse₃ g * _), transposeInv_mul]
  simp only [mul_assoc, inv_inv, mul_inv_cancel_left]
theorem IsWhittaker.sharp (le : m ≤ n) (h : IsWhittaker ψ W) : IsWhittaker ψ⁻¹ (sharp m W) := ⟨h.1.sharp le, h.2.imp fun _ a => ⟨a.1, smoothOfLevel_sharp le a.2⟩⟩

theorem block_mul (le : m ≤ n) (h h' : GLv v m) (x x' : Fin (n - m - 1) → Fin m → kv v) :
    of (block n h x) * of (block n h' x') = of (block n (h * h') (of.symm (of x * h'.val) + x')) := by
  refine Matrix.ext fun i k => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp [block, mul_apply, Fin.ext_iff, (Nat.lt_add_right _ (Fin.is_lt _)).ne]
  · simp [block, Fin.ext_iff, (Nat.lt_add_right _ (Fin.is_lt _)).ne]
  · rw [Finset.sum_eq_single i (fun x _ hx => by simp [block, hx.symm]) (by simp)]
    by_cases hi : i.val < j - 1 <;> simp [block, mul_apply, hi]
  · simp [block, (Fin.ext_iff (a := Fin.castAdd _ _)), (Nat.lt_add_right _ (Fin.is_lt _)).ne]
theorem block_zero (le : m ≤ n) (h : GLv v m) : of (block n h 0) = (up le h).val := by
  ext i k
  rw [up_apply]; simp only [of_apply, block, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
def rows (le : m ≤ n) (x : Fin (n - m - 1) → Fin m → kv v) : GLv v n := ⟨of (block n 1 x), of (block n 1 (-x)), by simp [block_mul le, block_zero le], by simp [block_mul le, block_zero le]⟩
theorem rows_add (le : m ≤ n) (x x' : Fin (n - m - 1) → Fin m → kv v) : rows le (x + x') = rows le x * rows le x' := Units.ext (by simp [rows, block_mul le])
theorem rows_zero (le : m ≤ n) : rows le (0 : Fin (n - m - 1) → Fin m → kv v) = 1 := Units.ext (by simp [rows, block_zero le])
theorem rows_up (le : m ≤ n) (x : Fin (n - m - 1) → Fin m → kv v) (h : GLv v m) : rows le x * up le h = up le h * rows le (of.symm (of x * h.val)) := Units.ext (by simp [rows, ← block_zero le, block_mul le])
theorem rows_Kl (le : m ≤ n) (ht : ‖t‖ < 1) {x : Fin (n - m - 1) → Fin m → kv v} (hx : ‖x‖ ≤ ‖t‖) : rows le x ∈ PrincipalCongruenceSubgroup₉ v n t := (mem_Kl ht).2 fun i k => by
  simp only [rows, Matrix.sub_apply, of_apply, block, Units.val_one, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simpa using ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x _)).trans hx
theorem extendByZero_block (le : m ≤ n) (W : GLv v n → ℂ) (h : GLv v m) (x) : ex0 W (block n h x) = W (up le h * rows le x) := by
  rw [← extendByZero_val W]; simp [rows, ← block_zero le, block_mul le]
theorem rowIntegral_eq (μ : Measure (kv v)) (le : m ≤ n) (W : GLv v n → ℂ) (h : GLv v m) : rowIntegral μ W h = ∫ x, W (up le h * rows le x) ∂muM μ (n - m - 1) m := by simp only [rowIntegral, extendByZero_block le]
theorem rowIntegral_of_le (μ : Measure (kv v)) (le : m ≤ n) (hn : n ≤ m + 1) (W : GLv v n → ℂ) (h : GLv v m) : rowIntegral μ W h = W (up le h) := by
  have : IsEmpty (Fin (n - m - 1)) := ⟨fun i => by have := i.2; omega⟩
  rw [rowIntegral_eq μ le, muM, Measure.pi_of_empty _ 0, integral_dirac, rows_zero, mul_one]

theorem norm_unif {ϖ : (kv v)ˣ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement K).nrm v ϖ.val).2.1 1).1 h
theorem one_lt_q : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
theorem norm_zpow (x : (kv v)ˣ) : ∃ j : ℤ, ‖x.val‖ = q v ^ j := ⟨_, (((adelic_analysis_basis_statement K).nrm v x.val).2.1 (-WithZero.log (Valued.v x.val))).1 (by rw [neg_neg, WithZero.exp_log (by simp)])⟩
theorem mulShift_neg_one (ψ : AddChar (kv v) ℂ) : ψ.mulShift (((-1 : ℤˣ).val : ℤ) : kv v) = ψ⁻¹ := by ext x; simp [AddChar.inv_apply]
theorem mulShift_one' (ψ : AddChar (kv v) ℂ) : ψ.mulShift (((1 : ℤˣ).val : ℤ) : kv v) = ψ := by ext x; simp
namespace Place
variable (L : Place v)
def inv : Place v := ⟨L.μ, L.ψ⁻¹, L.δ, L.ϖ, (WeightedShifting.s_basic _ _ _ _ 1 L.self one_pos).inv, L.unif⟩
theorem exists_scale {ε : ℝ} (h : 0 < ε) : ∃ c e, L.Scale c e ∧ ‖e.val‖ ≤ ε := by
  obtain ⟨e, he⟩ := L.self.exists_small (lt_min one_pos h)
  exact ⟨L.δ / e ^ 2, e, ⟨(lt_min_iff.1 he).1, by simp⟩, (lt_min_iff.1 he).2.le⟩
variable {L} {c e : (kv v)ˣ}
theorem Scale.neg (h : L.Scale c e) : L.Scale (-c) e := ⟨h.1, by simpa using h.2⟩
theorem Scale.eq_one (h : L.Scale c e) {x : kv v} (hx : ‖x‖ ≤ ‖e.val‖ ^ 2) : L.ψ (c * x) = 1 := L.self.eq_one (by rw [norm_mul, ← h.2]; gcongr)
theorem Scale.ker (h : L.Scale c e) (y : kv v) : (∀ x, ‖x‖ ≤ ‖e.val‖ → L.ψ (c * (x * y)) = 1) ↔ ‖y‖ ≤ ‖e.val‖ := by
  have e0 := norm_pos_iff.2 e.ne_zero
  have c0 := norm_pos_iff.2 c.ne_zero
  refine ⟨fun a => ?_, fun a x hx => h.eq_one (by rw [norm_mul, sq]; gcongr)⟩
  have := (L.self.ker (c * e * y)).1 fun x hx => by
    rw [← a (x * e) (by rw [norm_mul]; exact mul_le_of_le_one_left e0.le hx)]; congr 1; ring
  rw [← h.2, norm_mul, norm_mul, sq, ← mul_assoc] at this
  exact le_of_mul_le_mul_left this (mul_pos c0 e0)
theorem Scale.vol (h : L.Scale c e) : ‖e.val‖ / √‖L.δ.val‖ = (√‖c.val‖)⁻¹ := by
  have e0 := norm_pos_iff.2 e.ne_zero
  rw [← h.2, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq e0.le]; field_simp
theorem norm_δ (h : IsStandard L.μ L.ψ) {D : (Ad K)ˣ} (hD : IsDif D) : ‖L.δ.val‖ = ‖pv v D.val‖ := by
  have := s_Ra_adelesLocallyCompact K
  have k (y : kv v) : ‖y‖ ≤ ‖L.δ.val‖ ↔ ‖y‖ ≤ ‖pv v D.val‖ := by rw [← L.self.ker, ← RankinSelbergComponentFactors.ker hD]; simp only [h.1]
  exact le_antisymm ((k _).1 le_rfl) ((k _).2 le_rfl)
end Place
theorem exists_place {μ ψ ϖ} (h : IsStandard (v := v) μ ψ) (hϖ : Unif v ϖ) : ∃ L : Place v, L.μ = μ ∧ L.ψ = ψ ∧ L.ϖ = ϖ := have ⟨δ, s⟩ := h.2; ⟨⟨μ, ψ, δ, ϖ, s, hϖ⟩, rfl, rfl, rfl⟩
theorem exists_standard (L₀ : Place v) (h : IsStandard L₀.μ L₀.ψ) : ∃ L : ∀ u : Pl K, Place u, (∀ u, IsStandard (L u).μ (L u).ψ) ∧ L v = L₀ := by
  have := s_Ra_adelesLocallyCompact K
  have e (u : Pl K) : ∃ L : Place u, IsStandard L.μ L.ψ := by
    obtain ⟨μ, ψ, h⟩ := RankinSelbergComponentFactors.standard u
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K 1 u).1
    obtain ⟨L, rfl, rfl, -⟩ := exists_place h hϖ
    exact ⟨L, h⟩
  choose L hL using e
  refine ⟨Function.update L v L₀, fun u => ?_, Function.update_self ..⟩
  by_cases c : u = v
  · subst c; rwa [Function.update_self]
  · rw [Function.update_of_ne c]; exact hL u
theorem exists_standard' (K : Type) [Field K] [NumberField K] : ∃ L : ∀ u : Pl K, Place u, ∀ u, IsStandard (L u).μ (L u).ψ := by
  have := s_Ra_adelesLocallyCompact K
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨u⟩ : Nonempty (Pl K) := inferInstance
  obtain ⟨μ, ψ, h⟩ := RankinSelbergComponentFactors.standard u
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K 1 u).1
  obtain ⟨L, rfl, rfl, -⟩ := exists_place h hϖ
  exact (exists_standard L h).imp fun _ a => a.1
def loc (χ : (Ad K)ˣ →* ℂ) (u : Pl K) : (kv u)ˣ →* ℂ where
  toFun := GammaMultiplicativity.cu χ u
  map_one' := by rw [GammaMultiplicativity.cu, show (blockScalarDiagonal 1 1 : GL (Fin 1) (kv u)) = 1 by ext i k; simp [blockScalarDiagonal]]; simp
  map_mul' x y := by simp only [GammaMultiplicativity.cu, ← map_mul, scalarUnit_eq_diagonal_const, diag_mul_diag₂]; rfl
theorem coe_loc (χ : (Ad K)ˣ →* ℂ) (u : Pl K) : ⇑(loc χ u) = GammaMultiplicativity.cu χ u := rfl

end GeneralLinearForms.Pairs
