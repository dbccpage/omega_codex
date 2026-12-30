import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Averaging
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RootSubgroups
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {n : ℕ}
section gen
variable {k : Type} [Field k] [StarRing k]
def sw : OddUnitaryIndex n → OddUnitaryIndex n := Sum.map Sum.swap id
@[simp] theorem indexSwap_indexSwap (i : OddUnitaryIndex n) : sw (sw i) = i := by rcases i with (i | i) | i <;> simp [sw]
theorem eq_indexSwap_comm₂ {i j : OddUnitaryIndex n} : i = sw j ↔ j = sw i := ⟨fun h => by simp [h], fun h => by simp [h]⟩
theorem oddHermitianForm_apply (i j : OddUnitaryIndex n) : OddFormMatrix n k i j = if j = sw i then 1 else 0 := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [OddFormMatrix, EvenFormMatrix, sw, one_apply, eq_comm]
theorem oddFormMatrix_apply_eq_ite (i j : OddUnitaryIndex n) : OddFormMatrix n k i j = if i = sw j then 1 else 0 := by
  rw [oddHermitianForm_apply]; by_cases h : i = sw j
  · simp [h]
  · rw [if_neg (fun e => h (eq_indexSwap_comm₂.2 e)), if_neg h]
theorem form_mul_mul_form_apply_swap (A : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) k) (i j) : (OddFormMatrix n k * A * OddFormMatrix n k) i j = A (sw i) (sw j) := by
  rw [mul_apply, Finset.sum_eq_single (sw j) (fun m _ h => by rw [oddFormMatrix_apply_eq_ite, if_neg h, mul_zero]) (by simp),
    oddFormMatrix_apply_eq_ite, if_pos rfl, mul_one, mul_apply, Finset.sum_eq_single (sw i) (fun m _ h => by
      rw [oddHermitianForm_apply, if_neg h, zero_mul]) (by simp), oddHermitianForm_apply, if_pos rfl, one_mul]
theorem mat_mul (g h : GG n k) : mat (g * h) = mat g * mat h := rfl
theorem mat_one : mat (1 : GG n k) = 1 := rfl
theorem inv_val (g : GG n k) : mat g⁻¹ = OddFormMatrix n k * (mat g)ᴴ * OddFormMatrix n k := by
  have h : mat g * OddFormMatrix n k * (mat g)ᴴ = OddFormMatrix n k := g.2
  refine Units.inv_eq_of_mul_eq_one_right ?_
  show mat g * _ = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, oddFormMatrix_mul_self]
theorem inv_apply (g : GG n k) (i j) : mat g⁻¹ i j = star (mat g (sw j) (sw i)) := by
  rw [inv_val, form_mul_mul_form_apply_swap, conjTranspose_apply]
theorem orth (g : GG n k) (i j) : ∑ l, mat g i l * star (mat g j (sw l)) = if i = sw j then 1 else 0 := by
  have := congrFun (congrFun (show mat g * mat g⁻¹ = 1 by rw [← mat_mul, mul_inv_cancel, mat_one]) i) (sw j)
  simpa [mul_apply, inv_apply, one_apply] using this
theorem orth' (g : GG n k) (i j) : ∑ l, star (mat g (sw l) (sw i)) * mat g l j = if i = j then 1 else 0 := by
  have := congrFun (congrFun (show mat g⁻¹ * mat g = 1 by rw [← mat_mul, inv_mul_cancel, mat_one]) i) j
  simpa [mul_apply, inv_apply, one_apply] using this
variable {r : ℕ} (f : Fin r → OddUnitaryIndex n)
def PP (k : Type) [Field k] (f : Fin r → OddUnitaryIndex n) : Matrix (OddUnitaryIndex n) (Fin r) k := Matrix.of fun i p => if i = f p then 1 else 0
def AntidiagonalMatrix₄ (r : ℕ) (k : Type) [Field k] : Matrix (Fin r) (Fin r) k := Matrix.of fun p q => if q = p.rev then 1 else 0
def Φ (M : Matrix (Fin r) (Fin r) k) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) k := 1 + PP k f * (M - 1) * (PP k f)ᵀ
variable {f}
theorem embedding_mul_mul_transpose_apply (X : Matrix (Fin r) (Fin r) k) (i j) :
    (PP k f * X * (PP k f)ᵀ) i j = ∑ p, ∑ q, if i = f p ∧ j = f q then X p q else 0 := by
  simp only [mul_apply, PP, of_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all
variable (hf : Function.Injective f) (hs : ∀ p, sw (f p) = f p.rev)
include hf in
theorem PtP : (PP k f)ᵀ * PP k f = 1 := by
  ext p q
  rw [mul_apply, Finset.sum_eq_single (f p) (fun b _ h => by simp [PP, h]) (by simp)]
  simp [PP, one_apply, hf.eq_iff]
include hs in
theorem oddForm_mul_blockEmbedding_eq_mul_antidiagonal : OddFormMatrix n k * PP k f = PP k f * AntidiagonalMatrix₄ r k := by
  ext i p
  rw [mul_apply, Finset.sum_eq_single (sw i) (fun b _ h => by rw [oddHermitianForm_apply, if_neg h, zero_mul]) (by simp),
    oddHermitianForm_apply, if_pos rfl, one_mul, mul_apply, Finset.sum_eq_single p.rev (fun b _ h => by
      simp [AntidiagonalMatrix₄, Ne.symm h, show p ≠ b.rev from fun e => h (by rw [e, Fin.rev_rev])]) (by simp)]
  have e : (i = sw (f p)) ↔ (sw i = f p) := ⟨fun h => by rw [h, indexSwap_indexSwap], fun h => by rw [← h, indexSwap_indexSwap]⟩
  simp only [PP, AntidiagonalMatrix₄, Matrix.of_apply, ← hs, e, Fin.rev_rev, if_true, mul_one]
theorem oddHermitianForm_transpose : (OddFormMatrix n k)ᵀ = OddFormMatrix n k := by ext i j; simp [oddHermitianForm_apply, eq_indexSwap_comm₂]
theorem Jr_transpose : (AntidiagonalMatrix₄ r k)ᵀ = AntidiagonalMatrix₄ r k := by
  ext p q; simp only [AntidiagonalMatrix₄, transpose_apply, Matrix.of_apply]; by_cases h : q = p.rev
  · simp [h]
  · rw [if_neg, if_neg h]; rintro rfl; simp at h
include hs in
theorem PtS : (PP k f)ᵀ * OddFormMatrix n k = AntidiagonalMatrix₄ r k * (PP k f)ᵀ := by
  rw [← oddHermitianForm_transpose, ← Jr_transpose, ← transpose_mul, oddForm_mul_blockEmbedding_eq_mul_antidiagonal hs, transpose_mul]
theorem PP_conjTranspose_eq_transpose : (PP k f)ᴴ = (PP k f)ᵀ := by ext; simp [PP, apply_ite star]
theorem PP_transpose_conjTranspose : (PP k f)ᵀᴴ = PP k f := by ext; simp [PP, apply_ite star]
include hf hs in
theorem Φ_unit {M : Matrix (Fin r) (Fin r) k} (hM : M * AntidiagonalMatrix₄ r k * Mᴴ = AntidiagonalMatrix₄ r k) :
    Φ f M * OddFormMatrix n k * (Φ f M)ᴴ = OddFormMatrix n k := by
  have e1 : (Φ f M)ᴴ = 1 + PP k f * (Mᴴ - 1) * (PP k f)ᵀ := by
    simp [Φ, conjTranspose_mul, PP_conjTranspose_eq_transpose, PP_transpose_conjTranspose, Matrix.mul_assoc, conjTranspose_sub]
  have a : ∀ X Y : Matrix (Fin r) (Fin r) k, PP k f * X * (PP k f)ᵀ * OddFormMatrix n k * (PP k f * Y * (PP k f)ᵀ) =
      PP k f * (X * AntidiagonalMatrix₄ r k * Y) * (PP k f)ᵀ := fun X Y => by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (PP k f)ᵀ, PtS hs, Matrix.mul_assoc, ← Matrix.mul_assoc (PP k f)ᵀ,
      PtP hf, Matrix.one_mul]
  have b : ∀ X : Matrix (Fin r) (Fin r) k, PP k f * X * (PP k f)ᵀ * OddFormMatrix n k = PP k f * (X * AntidiagonalMatrix₄ r k) * (PP k f)ᵀ := fun X => by
    simp only [Matrix.mul_assoc]; rw [PtS hs]
  have c : ∀ X : Matrix (Fin r) (Fin r) k, OddFormMatrix n k * (PP k f * X * (PP k f)ᵀ) = PP k f * (AntidiagonalMatrix₄ r k * X) * (PP k f)ᵀ := fun X => by
    simp only [← Matrix.mul_assoc]; rw [oddForm_mul_blockEmbedding_eq_mul_antidiagonal hs]
  have key : (M - 1) * AntidiagonalMatrix₄ r k + AntidiagonalMatrix₄ r k * (Mᴴ - 1) + (M - 1) * AntidiagonalMatrix₄ r k * (Mᴴ - 1) = 0 := by
    have : (M - 1) * AntidiagonalMatrix₄ r k * (Mᴴ - 1) = M * AntidiagonalMatrix₄ r k * Mᴴ - M * AntidiagonalMatrix₄ r k - AntidiagonalMatrix₄ r k * Mᴴ + AntidiagonalMatrix₄ r k := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [this, hM]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [e1, Φ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; rw [a, b, c]
  calc _ = OddFormMatrix n k + PP k f * ((M - 1) * AntidiagonalMatrix₄ r k + AntidiagonalMatrix₄ r k * (Mᴴ - 1) + (M - 1) * AntidiagonalMatrix₄ r k * (Mᴴ - 1)) * (PP k f)ᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = _ := by rw [key]; simp
include hf in
theorem Φ_mul (M N : Matrix (Fin r) (Fin r) k) : Φ f (M * N) = Φ f M * Φ f N := by
  have e : M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := by noncomm_ring
  simp only [Φ, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, e]
  rw [show PP k f * (M - 1) * (PP k f)ᵀ * (PP k f * (N - 1) * (PP k f)ᵀ) = PP k f * ((M - 1) * (N - 1)) * (PP k f)ᵀ by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (PP k f)ᵀ, PtP hf, Matrix.one_mul]]
  abel
theorem Φ_one : Φ f (1 : Matrix (Fin r) (Fin r) k) = 1 := by simp [Φ]
include hf in
theorem blockEmbedding_apply_apply (M : Matrix (Fin r) (Fin r) k) (p q) : Φ f M (f p) (f q) = M p q := by
  rw [Φ, Matrix.add_apply, embedding_mul_mul_transpose_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · rw [if_pos ⟨rfl, rfl⟩]; simp [one_apply, hf.eq_iff]
  · intro q' _ h; exact if_neg fun e => h (hf e.2.symm)
  · simp
  · intro p' _ h; exact Finset.sum_eq_zero fun q' _ => if_neg fun e => h (hf e.1.symm)
  · simp
theorem Φ_off (M : Matrix (Fin r) (Fin r) k) {i j : OddUnitaryIndex n} (h : (∀ p, i ≠ f p) ∨ ∀ p, j ≠ f p) :
    Φ f M i j = (1 : Matrix _ _ k) i j := by
  rw [Φ, Matrix.add_apply, embedding_mul_mul_transpose_apply, add_eq_left]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => if_neg fun e => h.elim (· p e.1) (· q e.2)
end gen
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
abbrev OddUnitaryAtPlace (n : ℕ) (v : Pl F) [StarRing (Fv F v)] := GG n (Fv F v)
theorem norm_inv (g : OddUnitaryAtPlace n v) (i j) : ‖mat g⁻¹ i j‖ = ‖mat g (sw j) (sw i)‖ := by rw [inv_apply, norm_star]
theorem U_closed : IsClosed ((UG (OddFormMatrix n (Fv F v)) : Set (GL (OddUnitaryIndex n) (Fv F v)))) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
    Units.continuous_val.matrix_conjTranspose) continuous_const
variable (n v) in
def OddUnitaryIntegralSubgroup : Subgroup (OddUnitaryAtPlace n v) := (IntegralGLSubgroup v (OddUnitaryIndex n)).comap (UG _).subtype
theorem mem_oddUnitaryIntegralSubgroup_iff {g : OddUnitaryAtPlace n v} : g ∈ OddUnitaryIntegralSubgroup n v ↔ ∀ i j, ‖mat g i j‖ ≤ 1 :=
  mem_integralGLSubgroup.trans ⟨And.left, fun h => ⟨h, fun i j => by
    show ‖mat g⁻¹ i j‖ ≤ 1; rw [norm_inv]; exact h _ _⟩⟩
theorem isCompact_oddUnitaryIntegralSubgroup : IsCompact (OddUnitaryIntegralSubgroup n v : Set (OddUnitaryAtPlace n v)) := U_closed.isClosedEmbedding_subtypeVal.isCompact_preimage integralGLSubgroup_compact
def pp : OddUnitaryIndex n → ℤ := wG (wtB n)
theorem pp_sw (i : OddUnitaryIndex n) : pp (sw i) = -pp i := by rcases i with (i | i) | i <;> simp [pp, wG, wtB, sw]
theorem neg_le_position_and_le (i : OddUnitaryIndex n) : -(n : ℤ) ≤ pp i ∧ pp i ≤ n := by
  rcases i with (i | i) | i <;> simp [pp, wG, wtB] <;> omega
theorem eq_iff_position_eq {i j : OddUnitaryIndex n} : i = j ↔ pp i = pp j := ⟨congrArg _, fun e => by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [pp, wG, wtB, Fin.ext_iff] at e ⊢ <;> omega⟩
def cq (v : Pl F) (n : ℕ) : ℝ := qv v ^ ((2 * n + 1 : ℕ) : ℝ)⁻¹
theorem one_lt_residueCardRoot₂ : 1 < cq v n := Real.one_lt_rpow (one_lt_residueCard₇ v) (by positivity)
theorem zero_lt_cq : 0 < cq v n := one_pos.trans one_lt_residueCardRoot₂
theorem residueCardRoot_zpow_mul (m : ℤ) : cq v n ^ ((2 * n + 1) * m) = qv v ^ m := by
  rw [_root_.zpow_mul, show (2 * n + 1 : ℤ) = (2 * n + 1 : ℕ) by simp, zpow_natCast, cq,
    Real.rpow_inv_natCast_pow (residueCard_pos₃ v).le (by omega)]
theorem le_c {x : ℝ} {e m : ℤ} (h : x ≤ qv v ^ m) (l : (2 * n + 1) * m ≤ e) : x ≤ cq v n ^ e :=
  h.trans (residueCardRoot_zpow_mul (n := n) (v := v) m ▸ zpow_le_zpow_right₀ one_lt_residueCardRoot₂.le l)
theorem of_c {x : Fv F v} {e m : ℤ} (h : ‖x‖ ≤ cq v n ^ e) (l : e < (2 * n + 1) * (m + 1)) : ‖x‖ ≤ qv v ^ m :=
  (norm_lt_zpow_iff x m).1 (h.trans_lt (residueCardRoot_zpow_mul (n := n) (v := v) (m + 1) ▸ zpow_lt_zpow_right₀ one_lt_residueCardRoot₂ l))
def Bd (P : OddUnitaryIndex n → ℤ) (g : OddUnitaryAtPlace n v) : Prop := ∀ i j, ‖mat g i j‖ ≤ cq v n ^ (P i - P j)
variable (n v) in
def UnitaryIwahori : Subgroup (OddUnitaryAtPlace n v) where
  carrier := {k | Bd pp k}
  one_mem' i j := by
    by_cases e : i = j
    · simp [e, mat_one]
    · rw [mat_one, one_apply_ne e, norm_zero]; exact (zpow_pos zero_lt_cq _).le
  mul_mem' {x y} hx hy i j := by
    rw [mat_mul, mul_apply]
    refine norm_sum_le_of_le_local _ _ (zpow_pos zero_lt_cq _).le fun c _ => ?_
    rw [norm_mul, show pp i - pp j = (pp i - pp c) + (pp c - pp j) by ring, zpow_add₀ zero_lt_cq.ne']
    exact mul_le_mul (hx _ _) (hy _ _) (norm_nonneg _) (zpow_pos zero_lt_cq _).le
  inv_mem' {x} hx i j := by
    rw [norm_inv]; convert hx _ _ using 2; simp only [pp_sw]; ring
theorem mem_I {k : OddUnitaryAtPlace n v} : k ∈ UnitaryIwahori n v ↔ (∀ i j, ‖mat k i j‖ ≤ 1) ∧ ∀ i j, pp i < pp j → ‖mat k i j‖ ≤ (qv v)⁻¹ := by
  refine ⟨fun h => ⟨fun i j => ?_, fun i j l => ?_⟩, fun h i j => ?_⟩ <;> have := neg_le_position_and_le i <;> have := neg_le_position_and_le j
  · have h' : Bd pp k := h
    simpa using of_c (m := 0) (h' i j) (by omega)
  · have h' : Bd pp k := h
    simpa using of_c (m := -1) (h' i j) (by omega)
  · by_cases l : pp i < pp j
    · exact le_c (m := -1) (by simpa using h.2 i j l) (by omega)
    · exact le_c (m := 0) (by simpa using h.1 i j) (by omega)
theorem I_le : UnitaryIwahori n v ≤ OddUnitaryIntegralSubgroup n v := fun _ h => mem_oddUnitaryIntegralSubgroup_iff.2 (mem_I.1 h).1
theorem I_open : IsOpen (UnitaryIwahori n v : Set (OddUnitaryAtPlace n v)) := by
  refine Subgroup.isOpen_mono (H₁ := (PrincipalCongruenceSubgroupGL v (OddUnitaryIndex n) 1).comap (UG _).subtype) (fun g h => mem_I.2 ⟨fun i j => ?_, fun i j l => ?_⟩)
    ((principalCongruenceSubgroupGL_open 1).preimage continuous_subtype_val)
  · exact (cong_zero.1 (Cong.mono (mem_principalCongruenceSubgroupGL.1 h).1 (Nat.zero_le 1))) i j
  · have := (mem_principalCongruenceSubgroupGL.1 h).1 i j
    rwa [Matrix.sub_apply, one_apply_ne (eq_iff_position_eq.not.2 l.ne), sub_zero, pow_one] at this
theorem I_cpt : IsCompact (UnitaryIwahori n v : Set (OddUnitaryAtPlace n v)) :=
  isCompact_oddUnitaryIntegralSubgroup.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ I_open) I_le
theorem ml1 {x y c : ℝ} (h : x ≤ c) (h' : y ≤ 1) (h0 : 0 ≤ x) : x * y ≤ c := (mul_le_of_le_one_right h0 h').trans h
theorem qInv_lt : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
theorem I_diag {k : OddUnitaryAtPlace n v} (h : k ∈ UnitaryIwahori n v) (i) : ‖mat k i i‖ = 1 := by
  have h1 := mem_I.1 h; have h2 := mem_I.1 (inv_mem h)
  refine (h1.1 i i).eq_or_lt.resolve_right fun l => (qInv_lt (v := v)).not_ge ?_
  have e : (mat k * mat k⁻¹) i i = 1 := by rw [← mat_mul, mul_inv_cancel]; exact one_apply_eq i
  have q := (inv_pos.2 (residueCard_pos₃ v)).le
  rw [← norm_one (α := Fv F v), ← e, mul_apply]
  refine norm_sum_le_of_le_local _ _ q fun c _ => ?_
  rw [norm_mul]
  rcases lt_trichotomy (pp i) (pp c) with x | x | x
  · exact ml1 (h1.2 _ _ x) (h2.1 _ _) (norm_nonneg _)
  · obtain rfl := eq_iff_position_eq.2 x
    exact ml1 ((norm_lt_one_iff _).1 l) (h2.1 _ _) (norm_nonneg _)
  · rw [mul_comm]; exact ml1 (h2.2 _ _ x) (h1.1 _ _) (norm_nonneg _)
def Mon (g : OddUnitaryAtPlace n v) (σ : Equiv.Perm (OddUnitaryIndex n)) (d : OddUnitaryIndex n → ℤ) : Prop :=
  (∀ i j, ‖mat g i j‖ = if j = σ i then qv v ^ (-d i) else 0) ∧ (∀ i, σ (sw i) = sw (σ i)) ∧ ∀ i, d (sw i) = -d i
theorem Mon.row {g : OddUnitaryAtPlace n v} {σ d} (h : Mon g σ d) (k : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) (i j) :
    ‖(mat g * k) i j‖ = qv v ^ (-d i) * ‖k (σ i) j‖ := by
  rw [mul_apply, Finset.sum_eq_single (σ i) (fun c _ e => by
    rw [norm_eq_zero.1 ((h.1 i c).trans (if_neg e)), zero_mul]) (by simp), norm_mul, h.1, if_pos rfl]
theorem Mon.mul {g g' : OddUnitaryAtPlace n v} {σ σ' d d'} (h : Mon g σ d) (h' : Mon g' σ' d') :
    Mon (g * g') (σ' * σ) fun i => d i + d' (σ i) :=
  ⟨fun i j => by
    rw [mat_mul, h.row, h'.1, Equiv.Perm.mul_apply]; split_ifs
    · rw [← zpow_add₀ (residueCard_ne_zero₄ v), neg_add]
    · simp, fun i => by simp [h.2.1, h'.2.1], fun i => by simp [h.2.1, h.2.2, h'.2.2, add_comm]⟩
theorem Mon.conj {g : OddUnitaryAtPlace n v} {σ d} (h : Mon g σ d) (k : OddUnitaryAtPlace n v) (i j) :
    ‖mat (g * k * g⁻¹) i j‖ = qv v ^ (d j - d i) * ‖mat k (σ i) (σ j)‖ := by
  rw [mul_assoc, mat_mul, h.row, show k * g⁻¹ = (g * k⁻¹)⁻¹ by group, norm_inv, mat_mul, h.row, norm_inv,
    h.2.1, h.2.2, indexSwap_indexSwap, indexSwap_indexSwap, ← mul_assoc, ← zpow_add₀ (residueCard_ne_zero₄ v)]
  congr 2; ring
def Pg (σ : Equiv.Perm (OddUnitaryIndex n)) (d : OddUnitaryIndex n → ℤ) (i : OddUnitaryIndex n) : ℤ := pp (σ i) - (2 * n + 1) * d i
theorem Mon.sym {g : OddUnitaryAtPlace n v} {σ d} (h : Mon g σ d) (i) : Pg σ d (sw i) = -Pg σ d i := by
  simp only [Pg, h.2.1, h.2.2, pp_sw]; ring
theorem Mon.bd {g k : OddUnitaryAtPlace n v} {σ d} (h : Mon g σ d) (H : Bd (Pg σ d) k) : g⁻¹ * k * g ∈ UnitaryIwahori n v := fun i j => by
  obtain ⟨i, rfl⟩ := σ.surjective i; obtain ⟨j, rfl⟩ := σ.surjective j
  have c := zero_lt_cq (v := v) (n := n)
  have := h.conj (g⁻¹ * k * g) i j
  rw [show g * (g⁻¹ * k * g) * g⁻¹ = k by group, ← residueCardRoot_zpow_mul (n := n)] at this
  refine le_of_mul_le_mul_left ((this ▸ H i j).trans_eq ?_) (zpow_pos c ((2 * n + 1) * (d j - d i)))
  rw [← zpow_add₀ c.ne', Pg, Pg]; congr 1; ring
theorem Mon.of_bd {g k : OddUnitaryAtPlace n v} {σ d} (h : Mon g σ d) (H : g⁻¹ * k * g ∈ UnitaryIwahori n v) : Bd (Pg σ d) k := fun i j => by
  have c := zero_lt_cq (v := v) (n := n)
  have := h.conj (g⁻¹ * k * g) i j
  rw [show g * (g⁻¹ * k * g) * g⁻¹ = k by group, ← residueCardRoot_zpow_mul (n := n)] at this
  rw [this]
  refine (mul_le_mul_of_nonneg_left (H (σ i) (σ j)) (zpow_pos c _).le).trans_eq ?_
  rw [← zpow_add₀ c.ne', Pg, Pg]; congr 1; ring
theorem bd_of {P : OddUnitaryIndex n → ℤ} {k : OddUnitaryAtPlace n v}
    (H : ∀ i j, mat k i j = 0 ∨ ∃ m, ‖mat k i j‖ ≤ qv v ^ m ∧ (2 * n + 1) * m ≤ P i - P j) : Bd P k := fun i j =>
  (H i j).elim (fun e => by rw [e, norm_zero]; exact (zpow_pos zero_lt_cq _).le) fun ⟨m, x, y⟩ => le_c x y
theorem Mon.bd0 {k : OddUnitaryAtPlace n v} {d} (h : Mon k 1 d) (h0 : ∀ i, d i = 0) (P) : Bd P k := bd_of fun i j => by
  by_cases e : j = i
  · exact .inr ⟨0, by simp [h.1, e, h0], by simp [e]⟩
  · exact .inl (norm_eq_zero.1 ((h.1 i j).trans (if_neg e)))
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ}
abbrev l (a : SymplecticIndex₂ n) : OddUnitaryIndex n := Sum.inl a
abbrev o : OddUnitaryIndex n := Sum.inr ()
theorem indexSwap_isotropic (a : SymplecticIndex₂ n) : sw (l a) = l a.swap := rfl
theorem indexSwap_middle : sw (o : OddUnitaryIndex n) = o := rfl
theorem position_isotropic_eq_weight (a : SymplecticIndex₂ n) : pp (l a) = wtB n a := rfl
theorem pp_o_eq_zero : pp (o : OddUnitaryIndex n) = 0 := rfl
def f3 (a : SymplecticIndex₂ n) : Fin 3 → OddUnitaryIndex n := ![l a, o, l a.swap]
def f4 (a b : SymplecticIndex₂ n) : Fin 4 → OddUnitaryIndex n := ![l a, l b, l b.swap, l a.swap]
theorem f3_inj (a : SymplecticIndex₂ n) : Function.Injective (f3 a) := by
  have := swap_ne a
  intro p q h; fin_cases p <;> fin_cases q <;> simp_all [f3, Ne.symm this]
theorem quadrupleIndex_injective {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) : Function.Injective (f4 a b) := by
  have H := ns h e
  intro p q h; fin_cases p <;> fin_cases q <;> simp_all [f4]
theorem indexSwap_tripleIndex (a : SymplecticIndex₂ n) (p) : sw (f3 a p) = f3 a p.rev := by
  fin_cases p <;> simp [f3, sw, show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
    show (2 : Fin 3).rev = 0 from rfl]
theorem indexSwap_quadrupleIndex (a b : SymplecticIndex₂ n) (p) : sw (f4 a b p) = f4 a b p.rev := by
  fin_cases p <;> simp [f4, sw, show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 4).rev = 2 from rfl,
    show (2 : Fin 4).rev = 1 from rfl, show (3 : Fin 4).rev = 0 from rfl]
section gen
variable {k : Type} [Field k] [StarRing k]
theorem J3 : AntidiagonalMatrix₄ 3 k = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [AntidiagonalMatrix₄, Fin.ext_iff, Fin.val_rev]
theorem J4 : AntidiagonalMatrix₄ 4 k = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [AntidiagonalMatrix₄, Fin.ext_iff, Fin.val_rev]
def XBm (x b : k) : Matrix (Fin 3) (Fin 3) k := !![1, -star x, b; 0, 1, x; 0, 0, 1]
def Mam (u : k) : Matrix (Fin 3) (Fin 3) k := !![0, 0, u; 0, 1, 0; (star u)⁻¹, 0, 0]
def XAm (c : k) : Matrix (Fin 4) (Fin 4) k := !![1, c, 0, 0; 0, 1, 0, 0; 0, 0, 1, -star c; 0, 0, 0, 1]
def SAm : Matrix (Fin 4) (Fin 4) k := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
theorem rankOneUnipotentMatrix_preserves_form {x b : k} (h : b + star b + star x * x = 0) : XBm x b * AntidiagonalMatrix₄ 3 k * (XBm x b)ᴴ = AntidiagonalMatrix₄ 3 k := by
  rw [J3]; ext p q; fin_cases p <;> fin_cases q <;> simp [XBm, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linear_combination h
theorem Mam_u {u : k} (h : u ≠ 0) : Mam u * AntidiagonalMatrix₄ 3 k * (Mam u)ᴴ = AntidiagonalMatrix₄ 3 k := by
  have : star u ≠ 0 := by simpa using h
  rw [J3]; ext p q; fin_cases p <;> fin_cases q <;> simp [Mam, Matrix.mul_apply, Fin.sum_univ_three, h, this]
set_option maxHeartbeats 2000000 in
theorem rootMatrixFour_preserves_form (c : k) : XAm c * AntidiagonalMatrix₄ 4 k * (XAm c)ᴴ = AntidiagonalMatrix₄ 4 k := by
  rw [J4]; ext p q; fin_cases p <;> fin_cases q <;> simp [XAm, Matrix.mul_apply, Fin.sum_univ_four]
set_option maxHeartbeats 2000000 in
theorem reflectionMatrixFour_preserves_form : SAm * AntidiagonalMatrix₄ 4 k * SAmᴴ = AntidiagonalMatrix₄ 4 k := by
  rw [J4]; ext p q; fin_cases p <;> fin_cases q <;> simp [SAm, Matrix.mul_apply, Fin.sum_univ_four]
end gen
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
def rankOneRootElement (a : SymplecticIndex₂ n) (x b : Fv F v) (h : b + star b + star x * x = 0) : OddUnitaryAtPlace n v :=
  mkU oddFormMatrix_mul_self (Φ (f3 a) (XBm x b)) (Φ_unit (f3_inj a) (indexSwap_tripleIndex a) (rankOneUnipotentMatrix_preserves_form h))
def mA (a : SymplecticIndex₂ n) (u : Fv F v) (h : u ≠ 0) : OddUnitaryAtPlace n v :=
  mkU oddFormMatrix_mul_self (Φ (f3 a) (Mam u)) (Φ_unit (f3_inj a) (indexSwap_tripleIndex a) (Mam_u h))
def xA {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) (c : Fv F v) : OddUnitaryAtPlace n v :=
  mkU oddFormMatrix_mul_self (Φ (f4 a b) (XAm c)) (Φ_unit (quadrupleIndex_injective h e) (indexSwap_quadrupleIndex a b) (rootMatrixFour_preserves_form c))
def sA {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) : OddUnitaryAtPlace n v :=
  mkU oddFormMatrix_mul_self (Φ (f4 a b) SAm) (Φ_unit (quadrupleIndex_injective h e) (indexSwap_quadrupleIndex a b) reflectionMatrixFour_preserves_form)
theorem ne3 (a : SymplecticIndex₂ n) : l a ≠ o ∧ o ≠ l a ∧ l a ≠ l a.swap ∧ l a.swap ≠ l a ∧ l a.swap ≠ o ∧ o ≠ l a.swap := by
  have := swap_ne a; simp_all [Ne.symm this]
theorem mat_rankOneUnipotent (a : SymplecticIndex₂ n) (x b : Fv F v) (h) : mat (rankOneRootElement a x b h) =
    1 + single (l a) o (-star x) + single (l a) (l a.swap) b + single o (l a.swap) x := by
  have H := ne3 a
  ext i j
  by_cases hi : ∃ p, i = f3 a p
  · by_cases hj : ∃ q, j = f3 a q
    · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj
      rw [mat, rankOneRootElement, mkU]; simp only
      rw [blockEmbedding_apply_apply (f3_inj a)]
      fin_cases p <;> fin_cases q <;> simp [XBm, f3, single_apply, H, one_apply]
    · push Not at hj
      have j0 : j ≠ l a := hj 0
      have j1 : j ≠ o := hj 1
      have j2 : j ≠ l a.swap := hj 2
      rw [mat, rankOneRootElement, mkU]; simp only
      rw [Φ_off _ (.inr hj)]
      obtain ⟨p, rfl⟩ := hi
      fin_cases p <;> simp [f3, single_apply, one_apply, Ne.symm j0, Ne.symm j1, Ne.symm j2, j0, j1, j2]
  · push Not at hi
    have h0 : i ≠ l a := hi 0
    have h1 : i ≠ o := hi 1
    rw [mat, rankOneRootElement, mkU]; simp only
    rw [Φ_off _ (.inl hi)]
    simp [single_apply, Ne.symm h0, Ne.symm h1]
theorem ne4 {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) : l a ≠ l b ∧ l b ≠ l a ∧ l a ≠ l a.swap ∧ l a.swap ≠ l a ∧
    l b ≠ l b.swap ∧ l b.swap ≠ l b ∧ l b ≠ l a.swap ∧ l a.swap ≠ l b ∧ l a ≠ l b.swap ∧ l b.swap ≠ l a ∧
    l a.swap ≠ l b.swap ∧ l b.swap ≠ l a.swap := by
  have := ns h e; simp_all
theorem mat_xA {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) (c : Fv F v) : mat (xA h e c) =
    1 + single (l a) (l b) c + single (l b.swap) (l a.swap) (-star c) := by
  have H := ne4 h e
  ext i j
  by_cases hi : ∃ p, i = f4 a b p
  · by_cases hj : ∃ q, j = f4 a b q
    · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj
      rw [mat, xA, mkU]; simp only
      rw [blockEmbedding_apply_apply (quadrupleIndex_injective h e)]
      fin_cases p <;> fin_cases q <;> simp [XAm, f4, single_apply, H, one_apply]
    · push Not at hj
      have j0 : j ≠ l a := hj 0
      have j1 : j ≠ l b := hj 1
      have j2 : j ≠ l b.swap := hj 2
      have j3 : j ≠ l a.swap := hj 3
      rw [mat, xA, mkU]; simp only
      rw [Φ_off _ (.inr hj)]
      obtain ⟨p, rfl⟩ := hi
      fin_cases p <;> simp [f4, single_apply, one_apply, Ne.symm j0, Ne.symm j1, Ne.symm j2, Ne.symm j3]
  · push Not at hi
    have h0 : i ≠ l a := hi 0
    have h2 : i ≠ l b.swap := hi 2
    rw [mat, xA, mkU]; simp only
    rw [Φ_off _ (.inl hi)]
    rw [Matrix.add_apply, Matrix.add_apply, single_apply, single_apply, if_neg (fun e => h0 e.1.symm),
      if_neg (fun e => h2 e.1.symm)]; simp
theorem mon_Φ {r : ℕ} {f : Fin r → OddUnitaryIndex n} (hf : Function.Injective f) (hs) {M : Matrix (Fin r) (Fin r) (Fv F v)} (hM)
    {σ0 : Fin r → Fin r} {d0 : Fin r → ℤ} (hM' : ∀ p q, ‖M p q‖ = if q = σ0 p then qv v ^ (-d0 p) else 0)
    {σ : Equiv.Perm (OddUnitaryIndex n)} {d : OddUnitaryIndex n → ℤ} (h1 : ∀ p, σ (f p) = f (σ0 p)) (h2 : ∀ i, (∀ p, i ≠ f p) → σ i = i)
    (h3 : ∀ p, d (f p) = d0 p) (h4 : ∀ i, (∀ p, i ≠ f p) → d i = 0) (h5 : ∀ i, σ (sw i) = sw (σ i))
    (h6 : ∀ i, d (sw i) = -d i) : Mon (mkU oddFormMatrix_mul_self (Φ f M) (Φ_unit hf hs hM) : OddUnitaryAtPlace n v) σ d := by
  refine ⟨fun i j => ?_, h5, h6⟩
  show ‖Φ f M i j‖ = _
  by_cases hi : ∃ p, i = f p
  · obtain ⟨p, rfl⟩ := hi
    by_cases hj : ∃ q, j = f q
    · obtain ⟨q, rfl⟩ := hj
      rw [blockEmbedding_apply_apply hf, hM', h1, h3]; simp only [hf.eq_iff]
    · push Not at hj
      rw [Φ_off _ (.inr hj), h1, if_neg (hj _), one_apply_ne (Ne.symm (hj p)), norm_zero]
  · push Not at hi
    rw [Φ_off _ (.inl hi), h2 _ hi, h4 _ hi, one_apply]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg e, if_neg (Ne.symm e)]; simp
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
