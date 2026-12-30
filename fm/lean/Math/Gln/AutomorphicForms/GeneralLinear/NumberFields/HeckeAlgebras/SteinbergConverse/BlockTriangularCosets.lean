import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.ProductsOverPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
namespace Fac
open GeneralLinearForms.Proofs₂.SymmetricHeckeCosets (tI perm)
open GeneralLinearForms.Proofs₂.CompletedIntegersResidueField (res_zero res_rep card_res resEquiv)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)

section
variable {R : Type} [CommRing R]
def mt (a : R) (b : Fin n → R) (t : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of (Fin.cons (Fin.cons a b) fun i => Fin.cons 0 (t i))
@[simp] theorem blockTriangular_zero_zero (a : R) (b : Fin n → R) (t) : mt a b t 0 0 = a := rfl
@[simp] theorem blockTriangular_zero_succ (a : R) (b : Fin n → R) (t j) : mt a b t 0 (Fin.succ j) = b j := rfl
@[simp] theorem blockTriangular_succ_zero (a : R) (b : Fin n → R) (t i) : mt a b t (Fin.succ i) 0 = 0 := rfl
@[simp] theorem blockTriangular_succ_succ (a : R) (b : Fin n → R) (t i j) : mt a b t (Fin.succ i) (Fin.succ j) = t i j := rfl
theorem blockTriangularMatrix_mul (a a' : R) (b b' : Fin n → R) (t t') : mt a b t * mt a' b' t' = mt (a * a') (a • b' + b ᵥ* t') (t * t') :=
  Matrix.ext fun i j => by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]
theorem blockTriangularMatrix_one : mt (1 : R) (0 : Fin n → R) 1 = 1 := Matrix.ext fun i j => by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
def pm (a : Rˣ) (b : Fin n → R) (t : GL (Fin n) R) : GL (Fin (n + 1)) R :=
  ⟨mt a b t.val, mt (a⁻¹).val (-((a⁻¹).val • b ᵥ* (t⁻¹).val)) (t⁻¹).val, by rw [blockTriangularMatrix_mul, ← blockTriangularMatrix_one, Units.mul_inv, Units.mul_inv]; simp [smul_smul],
    by rw [blockTriangularMatrix_mul, ← blockTriangularMatrix_one, Units.inv_mul, Units.inv_mul, neg_vecMul, smul_vecMul, vecMul_vecMul, Units.inv_mul]; simp⟩
theorem blockTriangular_mul₄ (a a' : Rˣ) (b b' : Fin n → R) (t t') : pm a b t * pm a' b' t' = pm (a * a') (a.val • b' + b ᵥ* t'.val) (t * t') :=
  Units.ext (blockTriangularMatrix_mul ..)
theorem blockTriangular_inv₅ (a : Rˣ) (b : Fin n → R) (t) : (pm a b t)⁻¹ = pm a⁻¹ (-((a⁻¹).val • b ᵥ* (t⁻¹).val)) t⁻¹ := Units.ext rfl
theorem longestWeyl_conj_val_eq_rev (A : GL (Fin n) R) (i j : Fin n) : (wl n * A * (wl n)⁻¹).val i j = A.val i.rev j.rev := by
  simp [wl, mul_apply, one_apply, Units.inv_mk]
end

variable {v : Pl k}
theorem low_eq (t : AdicGeneralLinear v n) : low v t = pm 1 0 t := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [show low v t = wl (n + 1) * up n.le_succ (wl n * t * (wl n)⁻¹) * (wl (n + 1))⁻¹ from rfl, longestWeyl_conj_val_eq_rev,
    ((reductionTheory_matrix_holds _ (n + 1)).up n n.le_succ _).2.2.2.2]
  simp only [longestWeyl_conj_val_eq_rev]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [pm, Fin.rev_succ, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  rw [dif_pos i.pos]
  exact congrArg₂ t.val (Fin.rev_rev i) (Fin.rev_rev j)
theorem mem_integral_iff_norm_le_one₂ {x : AdicGeneralLinear v n} : x ∈ KO v n ↔ (∀ a b, ‖x.val a b‖ ≤ 1) ∧ ∀ a b, ‖(x⁻¹).val a b‖ ≤ 1 :=
  ((adelicAnalysis_aux_three_holds k n).ko v x).trans ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
theorem vm1 {x : Fin n → v.adicCompletion k} {M : Matrix (Fin n) (Fin m) _} (h : ‖x‖ ≤ 1) (h' : ∀ a b, ‖M a b‖ ≤ 1) : ‖x ᵥ* M‖ ≤ 1 :=
  (AdelicHeights.norm_vecMul_le_of_isUltrametric x zero_le_one h').trans (by rwa [one_mul])
theorem norm_blockTriangularMatrix_le_one_iff {a : v.adicCompletion k} {b : Fin n → _} {t} : (∀ i j, ‖mt a b t i j‖ ≤ 1) ↔ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ∀ i j, ‖t i j‖ ≤ 1 := by
  simp [Fin.forall_fin_succ, pi_norm_le_iff_of_nonneg, and_assoc]
theorem blockTriangular_mem_maximalCompact_iff {b : Fin n → _} {t : AdicGeneralLinear v n} : pm 1 b t ∈ KO v (n + 1) ↔ ‖b‖ ≤ 1 ∧ t ∈ KO v n := by
  rw [mem_integral_iff_norm_le_one₂, blockTriangular_inv₅, mem_integral_iff_norm_le_one₂]
  simp only [pm, norm_blockTriangularMatrix_le_one_iff, inv_one, Units.val_one, norm_one, le_refl, true_and, one_smul, norm_neg]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, vm1 h.1 h.2.2, h.2.2⟩⟩
abbrev X (v : Pl k) (n : ℕ) := AdicGeneralLinear v n ⧸ KO v n
theorem blockTriangular_coset_eq_iff {a} {b b' : Fin n → _} {t t' : AdicGeneralLinear v n} : (pm a b t : X v (n + 1)) = pm a b' t' ↔
    ‖(a⁻¹).val • (b' - b ᵥ* (t⁻¹ * t').val)‖ ≤ 1 ∧ (t : X v n) = t' := by
  rw [QuotientGroup.eq, QuotientGroup.eq, blockTriangular_inv₅, blockTriangular_mul₄, inv_mul_cancel, blockTriangular_mem_maximalCompact_iff, neg_vecMul, smul_vecMul, vecMul_vecMul, smul_sub, sub_eq_add_neg]; rfl
theorem norm_le_one_of_blockTriangular_coset_eq {a a'} {b b' : Fin n → _} {t t' : AdicGeneralLinear v n} (h : (pm a b t : X v (n + 1)) = pm a' b' t') : ‖(a⁻¹ * a').val‖ ≤ 1 := by
  rw [QuotientGroup.eq, blockTriangular_inv₅, blockTriangular_mul₄] at h
  exact (mem_integral_iff_norm_le_one₂.1 h).1 0 0
theorem exists_eq_blockTriangular_of_unipotent {u : AdicGeneralLinear v (n + 1)} (h : Uni u) : ∃ b t, u = pm 1 b t := by
  have d : (u.val.submatrix Fin.succ Fin.succ).det = 1 := by
    rw [det_of_upperTriangular fun i j e => by simpa [(show j < i from e).ne'] using h i.succ j.succ (Fin.succ_le_succ_iff.2 (le_of_lt e))]
    exact Finset.prod_eq_one fun i _ => by simpa using h i.succ i.succ le_rfl
  refine ⟨fun j => u.val 0 j.succ, GeneralLinearGroup.mkOfDetNeZero _ (d ▸ one_ne_zero), Units.ext (Matrix.ext fun i j => ?_)⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa [pm] using h 0 0 le_rfl
  · rfl
  · simpa [pm, Fin.succ_ne_zero] using h i.succ 0 (Fin.zero_le _)
  · rfl

variable {ϖ : (v.adicCompletion k)ˣ}
def tail (I : Finset (Fin (n + 1))) : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ I
theorem card_tail (I : Finset (Fin (n + 1))) : I.card = (tail I).card + if 0 ∈ I then 1 else 0 := by
  rw [← Finset.filter_univ_mem I, tail, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]; simp
theorem ex_tail (I : Finset (Fin n)) (p : Prop) : ∃ J, tail J = I ∧ (0 ∈ J ↔ p) :=
  ⟨Finset.univ.filter (Fin.cases p (· ∈ I)), by ext; simp [tail], by simp⟩
theorem uniformizerDiagonal_eq_blockTriangular (I : Finset (Fin (n + 1))) : tI ϖ I = pm (if 0 ∈ I then ϖ else 1) 0 (tI ϖ (tail I)) := Units.ext (Matrix.ext fun i j => by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [tI, dg, pm, tail, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm])
theorem nrm (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement k).nrm v ϖ.val).2.1 1).1 h
theorem q1 (v : Pl k) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
theorem norm_uniformizer_le_one (h : Unif v ϖ) : ‖ϖ.val‖ ≤ 1 := (nrm h).trans_le (inv_le_one_of_one_le₀ (q1 v).le)
theorem norm_tI_le_one (h : Unif v ϖ) (I : Finset (Fin n)) (a b) : ‖(tI ϖ I).val a b‖ ≤ 1 := by
  simp only [tI, dg, diagonal_apply]; split_ifs <;> simp [norm_uniformizer_le_one h]

variable (ϖ n) in
def BlockTriangularCosetSet (j : ℕ) : Set (X v n) := {x | ∃ κ ∈ KO v n, ∃ I : Finset (Fin n), I.card = j ∧ x = ↑(κ * tI ϖ I)}
theorem or_empty {j : ℕ} (h : n < j) : BlockTriangularCosetSet n ϖ j = ∅ := Set.eq_empty_of_forall_notMem (by
  rintro _ ⟨_, _, I, rfl, _⟩
  exact h.not_ge (by simpa using I.card_le_univ))
theorem or_eq {j : ℕ} (h : j ≤ n) : MulAction.orbit (KO v n) ((blockScalarDiagonal j ϖ : AdicGeneralLinear v n) : X v n) = BlockTriangularCosetSet n ϖ j := by
  let J := Finset.univ.filter fun i : Fin n => i.val < j
  have Jc : J.card = j := by simp [J, Fin.card_filter_val_lt, h]
  have tJ : blockScalarDiagonal j ϖ = tI ϖ J := Units.ext (by simp [blockScalarDiagonal, tI, dg, J, apply_ite Units.val])
  rw [tJ]
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨κ, rfl⟩
    exact ⟨κ, κ.2, J, Jc, rfl⟩
  · rintro ⟨κ, hκ, I, hI, rfl⟩
    obtain ⟨w, w1, e⟩ := perm ϖ (hI.trans Jc.symm)
    exact ⟨⟨_, mul_mem hκ w1⟩, Eq.trans (congrArg QuotientGroup.mk ((mul_assoc _ _ _).trans ((congrArg _ e).trans
      (mul_assoc _ _ _).symm))) (QuotientGroup.mk_mul_of_mem (κ * tI ϖ I) w1)⟩
theorem or_fin (j : ℕ) : (BlockTriangularCosetSet n ϖ j).Finite := by
  rcases le_or_gt j n with h | h
  · rw [← or_eq h]; exact s_EigenvectorFromZeros_doubleCosetFiniteUnion k v n _
  · rw [or_empty h]; exact Set.finite_empty
theorem or_uni (h : Unif v ϖ) {j : ℕ} (hj : j ≤ n) {x} (hx : x ∈ BlockTriangularCosetSet n ϖ j) :
    ∃ u ∈ KO v n, Uni u ∧ ∃ I : Finset (Fin n), I.card = j ∧ x = ↑(u * tI ϖ I) := by
  obtain ⟨U, h1, h2⟩ := symmetric_functions_aux_one k v n j ϖ h hj
  obtain ⟨⟨I, u⟩, ⟨a, b⟩, e⟩ := h2.surjOn (or_eq (ϖ := ϖ) hj ▸ hx)
  exact ⟨u, ((h1 I).2 u b).1, ((h1 I).2 u b).2, I, a, e.symm⟩

abbrev O (v : Pl k) := v.adicCompletionIntegers k
abbrev F (v : Pl k) := IsLocalRing.ResidueField (O v)
instance : Finite (F v) := have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot; .of_equiv _ (resEquiv v).toEquiv
instance : Fintype (F v) := Fintype.ofFinite _
theorem card_F : (Fintype.card (F v) : ℝ) = q v := by rw [← card_res, Nat.card_eq_fintype_card]
theorem O_le (x : O v) : ‖x.1‖ ≤ 1 := ((adelic_analysis_basis_statement k).nrm v x.1).1.2 x.2
theorem res_iff (h : Unif v ϖ) (x : O v) : ‖(ϖ⁻¹).val * x.1‖ ≤ 1 ↔ IsLocalRing.residue _ x = 0 := by
  rw [res_zero, ((adelic_analysis_basis_statement k).nrm v _).1, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h,
    inv_mul_le_one₀ (by simp)]
  exact ⟨fun h => h.trans_lt Proofs₂.MaximalCompactMembership₂.exp_neg_one_lt, Proofs₂.MaximalCompactMembership₂.le_exp_neg_one⟩
def rp (c : Fin n → F v) : Fin n → v.adicCompletion k := fun i => (Proofs₂.CompletedIntegersResidueField.rep v (c i)).1
theorem norm_auxiliary_le_one (c : Fin n → F v) : ‖rp c‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => O_le _
theorem exists_residueLift_congr (h : Unif v ϖ) {b : Fin n → v.adicCompletion k} (hb : ‖b‖ ≤ 1) : ∃ c, ‖(ϖ⁻¹).val • (b - rp c)‖ ≤ 1 := by
  let b' : Fin n → O v := fun i => ⟨b i, ((adelic_analysis_basis_statement k).nrm v _).1.1 ((norm_le_pi_norm b i).trans hb)⟩
  refine ⟨fun i => IsLocalRing.residue _ (b' i), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
  exact (res_iff h (b' i - Proofs₂.CompletedIntegersResidueField.rep v (IsLocalRing.residue _ (b' i)))).2 (by rw [map_sub, res_rep, sub_self])
theorem count (h : Unif v ϖ) {κ : AdicGeneralLinear v n} (hκ : κ ∈ KO v n) (I : Finset (Fin n)) (c₀ : Fin n → F v) :
    ((Finset.univ.filter fun c => ‖(ϖ⁻¹).val • ((rp c₀ - rp c) ᵥ* (κ * tI ϖ I).val)‖ ≤ 1).card : ℝ) = q v ^ I.card := by
  obtain ⟨κ, rfl⟩ := hκ
  let l := GeneralLinearGroup.map (IsLocalRing.residue (O v)) κ
  let e : (Fin n → F v) ≃ (Fin n → F v) := ⟨fun c => (c₀ - c) ᵥ* l.val, fun d => c₀ - d ᵥ* l.inv,
    fun c => by simp only [vecMul_vecMul, l.val_inv, vecMul_one, sub_sub_cancel], fun d => by simp only [vecMul_vecMul, l.inv_val, vecMul_one, sub_sub_cancel]⟩
  rw [Finset.card_equiv e (t := Fintype.piFinset fun i => if i ∈ I then Finset.univ else {0}) fun c => ?_, Fintype.card_piFinset, ← card_F]
  · simp [apply_ite Finset.card]
  let r : Fin n → O v := fun i => Proofs₂.CompletedIntegersResidueField.rep v (c₀ i) - Proofs₂.CompletedIntegersResidueField.rep v (c i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i => ?_
  have e1 : ((rp c₀ - rp c) ᵥ* (GeneralLinearGroup.map (O v).subtype κ).val) i = ((r ᵥ* κ.val) i).1 := (RingHom.map_vecMul (O v).subtype κ.val r i).symm
  have e2 : e c i = IsLocalRing.residue _ ((r ᵥ* κ.val) i) := by
    rw [RingHom.map_vecMul]
    refine congrFun (congrArg (· ᵥ* l.val) (funext fun j => ?_)) i
    simp [r, res_rep]
  rw [Units.val_mul, ← vecMul_vecMul, Pi.smul_apply, show ∀ x, (x ᵥ* (tI ϖ I).val) i = x i * _ from fun x => vecMul_diagonal x _ i, e1, e2, smul_eq_mul]
  beta_reduce
  split_ifs
  · rw [mul_left_comm, Units.inv_mul, mul_one]; exact iff_of_true (O_le _) (Finset.mem_univ _)
  · rw [Units.val_one, mul_one, res_iff h, Finset.mem_singleton]

end Fac
end GeneralLinearForms.Steinberg
