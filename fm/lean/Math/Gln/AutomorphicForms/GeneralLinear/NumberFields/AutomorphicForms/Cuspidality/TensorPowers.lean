import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
namespace Ten
variable {k n : ℕ} {b : Bool}
abbrev ComplexSquareMatrix₅ (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

def kron : (Fin k → ComplexSquareMatrix₅ n) →* TensorPowerOperator k n where
  toFun F := of fun s t => ∏ i, F i (s i) (t i)
  map_one' := (tensorPower k).map_one
  map_mul' F G := by
    ext s t
    simp only [of_apply, Pi.mul_apply, mul_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
theorem kron_apply (F : Fin k → ComplexSquareMatrix₅ n) (s t) : kron F s t = ∏ i, F i (s i) (t i) := rfl
theorem tensorPower_apply (X : ComplexSquareMatrix₅ n) (s t : Fin k → Fin n) : tensorPower k X s t = ∏ i, X (s i) (t i) := rfl
theorem tensorPower_eq_kronecker (X : ComplexSquareMatrix₅ n) : tensorPower k X = kron fun _ => X := rfl
theorem kronecker_conjTranspose (F : Fin k → ComplexSquareMatrix₅ n) : (kron F)ᴴ = kron fun i => (F i)ᴴ := by
  ext s t; simp [kron_apply]
theorem kron_tr (F : Fin k → ComplexSquareMatrix₅ n) : (kron F)ᵀ = kron fun i => (F i)ᵀ := rfl
theorem conjTranspose_tensorPower (X : ComplexSquareMatrix₅ n) : (tensorPower k X)ᴴ = tensorPower k Xᴴ := kronecker_conjTranspose _
theorem tensorPower_transpose (X : ComplexSquareMatrix₅ n) : (tensorPower k X)ᵀ = tensorPower k Xᵀ := rfl
theorem tensorPower_smul₂ (c : ℂ) (X : ComplexSquareMatrix₅ n) : tensorPower k (c • X) = c ^ k • tensorPower k X := by
  ext s t; simp [tensorPower_apply, prod_mul_distrib]
theorem kron_diagonal (x : Fin k → Fin n → ℂ) : kron (fun i => diagonal (x i)) = diagonal fun t => ∏ i, x i (t i) := by
  ext s t
  by_cases h : s = t
  · subst h; simp [kron_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, kron_apply]
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)
theorem tensorPower_diagonal (x : Fin n → ℂ) : tensorPower k (diagonal x) = diagonal fun t => ∏ i, x (t i) := kron_diagonal fun _ => x
theorem trace_kron (F : Fin k → ComplexSquareMatrix₅ n) : (kron F).trace = ∏ i, (F i).trace := by
  simp only [trace, Matrix.diag, kron_apply, prod_univ_sum, Fintype.piFinset_univ]
theorem continuous_tensorPower : Continuous fun X : ComplexSquareMatrix₅ n => tensorPower k X :=
  continuous_matrix fun s t => by simp only [tensorPower_apply]; fun_prop
theorem tensorPower_mem_unitaryGroup {U : ComplexSquareMatrix₅ n} (h : U ∈ unitaryGroup (Fin n) ℂ) : tensorPower k U ∈ unitaryGroup (Fin k → Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h ⊢
  rw [conjTranspose_tensorPower, ← map_mul, h, map_one]

def atSlot (i : Fin k) : ComplexSquareMatrix₅ n →* TensorPowerOperator k n := kron.comp (MonoidHom.mulSingle (fun _ => ComplexSquareMatrix₅ n) i)
theorem atSlot_eq (i : Fin k) (X : ComplexSquareMatrix₅ n) : atSlot i X = kron (Pi.mulSingle i X) := rfl
theorem atSlot_apply (i : Fin k) (X : ComplexSquareMatrix₅ n) (s t) : atSlot i X s t = X (s i) (t i) * ∏ j ∈ univ.erase i, if s j = t j then 1 else 0 := by
  rw [atSlot_eq, kron_apply, ← mul_prod_erase _ _ (mem_univ i), Pi.mulSingle_eq_same]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Pi.mulSingle_eq_of_ne (ne_of_mem_erase hj), one_apply]
theorem der_eq (X : ComplexSquareMatrix₅ n) : der k X = ∑ i, atSlot i X := by
  ext s t; simp only [der, of_apply, Matrix.sum_apply, atSlot_apply]
theorem atSlot_comm {i j : Fin k} (h : i ≠ j) (X Y : ComplexSquareMatrix₅ n) : Commute (atSlot i X) (atSlot j Y) :=
  (Pi.mulSingle_commute (f := fun _ => ComplexSquareMatrix₅ n) h X Y).map kron

def tensorDerivationLinearMap (k n : ℕ) : ComplexSquareMatrix₅ n →ₗ[ℂ] TensorPowerOperator k n where
  toFun := der k
  map_add' X Y := by ext s t; simp [der, add_mul, sum_add_distrib]
  map_smul' c X := by ext s t; simp [der, mul_sum, mul_assoc]
theorem der_add (X Y : ComplexSquareMatrix₅ n) : der k (X + Y) = der k X + der k Y := (tensorDerivationLinearMap k n).map_add X Y
theorem der_sub (X Y : ComplexSquareMatrix₅ n) : der k (X - Y) = der k X - der k Y := (tensorDerivationLinearMap k n).map_sub X Y
theorem der_neg (X : ComplexSquareMatrix₅ n) : der k (-X) = -der k X := (tensorDerivationLinearMap k n).map_neg X
theorem der_smul (c : ℂ) (X : ComplexSquareMatrix₅ n) : der k (c • X) = c • der k X := (tensorDerivationLinearMap k n).map_smul c X
theorem der_zero : der k (0 : ComplexSquareMatrix₅ n) = 0 := (tensorDerivationLinearMap k n).map_zero
theorem der_one : der k (1 : ComplexSquareMatrix₅ n) = (k : ℂ) • 1 := by simp [der_eq, Nat.cast_smul_eq_nsmul]
theorem derivation_conjTranspose (X : ComplexSquareMatrix₅ n) : (der k X)ᴴ = der k Xᴴ := by
  ext s t; simp [der, eq_comm, apply_ite]
theorem der_tr (X : ComplexSquareMatrix₅ n) : (der k X)ᵀ = der k Xᵀ := by
  ext s t; simp [der, eq_comm]
theorem der_lie (X Y : ComplexSquareMatrix₅ n) : der k (X * Y - Y * X) = der k X * der k Y - der k Y * der k X := by
  rw [der_sub]
  simp only [der_eq, sum_mul_sum]
  rw [sum_comm (f := fun i j => atSlot i Y * atSlot j X), ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single i (fun j _ h => sub_eq_zero.2 (atSlot_comm h.symm X Y).eq) (by simp), map_mul, map_mul]
theorem der_conj {U V : ComplexSquareMatrix₅ n} (h : U * V = 1) (X : ComplexSquareMatrix₅ n) : der k (U * X * V) = tensorPower k U * der k X * tensorPower k V := by
  simp only [der_eq, mul_sum, sum_mul, tensorPower_eq_kronecker, atSlot_eq, ← map_mul]
  refine sum_congr rfl fun i _ => congrArg _ (funext fun j => ?_)
  by_cases e : j = i
  · subst e; simp
  · simp [e, h]
theorem der_conj' {U : ComplexSquareMatrix₅ n} (h : U * Uᴴ = 1) (X : ComplexSquareMatrix₅ n) : der k (U * X * Uᴴ) = tensorPower k U * der k X * (tensorPower k U)ᴴ := by
  rw [der_conj h, conjTranspose_tensorPower]
theorem der_diagonal (x : Fin n → ℂ) : der k (diagonal x) = diagonal fun t => ∑ i, x (t i) := by
  ext s t
  by_cases h : s = t
  · subst h; simp [der]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, der, of_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases e : j = i
    · subst e; rw [diagonal_apply_ne _ hj, zero_mul]
    · rw [prod_eq_zero (i := j) (by simp [e]) (if_neg hj), mul_zero]

def slot (n : ℕ) (σ : Perm (Fin k)) : TensorPowerOperator k n := of fun s t => if s = t ∘ σ then 1 else 0
def sg (b : Bool) (σ : Perm (Fin k)) : ℂ := if b then 1 else ((Perm.sign σ : ℤ) : ℂ)
@[simp] theorem symmetrizerSign_one : sg b (1 : Perm (Fin k)) = 1 := by cases b <;> simp [sg]
theorem slotPermutation_mul (σ τ : Perm (Fin k)) : sg b (σ * τ) = sg b σ * sg b τ := by cases b <;> simp [sg]
@[simp] theorem symmetrizerSign_inv (σ : Perm (Fin k)) : sg b σ⁻¹ = sg b σ := by cases b <;> simp [sg]
theorem symmetrizerSign_mul_self (σ : Perm (Fin k)) : sg b σ * sg b σ = 1 := by
  nth_rw 1 [← symmetrizerSign_inv]; rw [← slotPermutation_mul, inv_mul_cancel, symmetrizerSign_one]
@[simp] theorem star_symmetrizerSign (σ : Perm (Fin k)) : star (sg b σ) = sg b σ := by cases b <;> simp [sg]
theorem symmetrizerSign_swap {i j : Fin k} (h : i ≠ j) : sg b (Equiv.swap i j) = if b then 1 else -1 := by cases b <;> simp [sg, h]
theorem comp_iff (σ : Perm (Fin k)) (s t : Fin k → Fin n) : s = t ∘ σ ↔ t = s ∘ ⇑σ⁻¹ := by
  constructor <;> (rintro rfl; ext i; simp)
theorem mul_slot {m : Type} (A : Matrix m (Fin k → Fin n) ℂ) (σ : Perm (Fin k)) (s t) : (A * slot n σ) s t = A s (t ∘ σ) := by
  simp [slot, mul_apply]
theorem slot_mul {m : Type} (A : Matrix (Fin k → Fin n) m ℂ) (σ : Perm (Fin k)) (s t) : (slot n σ * A) s t = A (s ∘ ⇑σ⁻¹) t := by
  simp only [slot, mul_apply, of_apply, comp_iff σ s]; simp
theorem slot_mulVec (σ : Perm (Fin k)) (v : (Fin k → Fin n) → ℂ) (s) : (slot n σ *ᵥ v) s = v (s ∘ ⇑σ⁻¹) := by
  simp only [slot, mulVec, dotProduct, of_apply, comp_iff σ s]; simp
theorem slot_slot (σ τ : Perm (Fin k)) : slot n σ * slot n τ = slot n (τ * σ) := by
  ext s t; rw [mul_slot]; rfl
@[simp] theorem slot_one : slot n (1 : Perm (Fin k)) = 1 := by ext s t; simp [slot, one_apply]
theorem slot_conjTranspose (σ : Perm (Fin k)) : (slot n σ)ᴴ = slot n σ⁻¹ := by
  ext s t; simp only [slot, conjTranspose_apply, of_apply, comp_iff σ t]; split_ifs <;> simp
theorem slot_comm {A : TensorPowerOperator k n} {σ : Perm (Fin k)} (h : ∀ s t, A (s ∘ σ) (t ∘ σ) = A s t) : Commute (slot n σ) A := by
  ext s t
  rw [mul_slot, slot_mul, ← h]
  congr 1; ext i; simp
theorem slot_kron (σ : Perm (Fin k)) (F : Fin k → ComplexSquareMatrix₅ n) : slot n σ * kron F = kron (F ∘ σ) * slot n σ := by
  ext s t
  rw [mul_slot, slot_mul, kron_apply, kron_apply, ← Equiv.prod_comp σ]
  simp
theorem commute_slot_tensorPower (σ : Perm (Fin k)) (X : ComplexSquareMatrix₅ n) : Commute (slot n σ) (tensorPower k X) := slot_kron σ fun _ => X
theorem slot_der (σ : Perm (Fin k)) (X : ComplexSquareMatrix₅ n) : Commute (slot n σ) (der k X) := by
  simp only [Commute, SemiconjBy, der_eq, mul_sum, sum_mul, atSlot_eq, slot_kron]
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  congr 2; ext1 j
  simp [Pi.mulSingle_apply]

theorem proj_eq : proj b k n = (k.factorial : ℂ)⁻¹ • ∑ σ, sg b σ • slot n σ := by
  ext s t; simp only [proj, slot, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; rfl
theorem proj_apply (s t) : proj b k n s t = (k.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin k), if s = t ∘ σ then sg b σ else 0 := rfl
theorem slot_proj (σ : Perm (Fin k)) : slot n σ * proj b k n = sg b σ • proj b k n := by
  rw [proj_eq, mul_smul_comm, smul_comm, mul_sum, smul_sum (r := sg b σ), ← Equiv.sum_comp (Equiv.mulRight σ⁻¹)]
  simp [slot_slot, slotPermutation_mul, smul_smul, mul_comm]
theorem proj_slot (σ : Perm (Fin k)) : proj b k n * slot n σ = sg b σ • proj b k n := by
  rw [proj_eq, smul_mul_assoc, smul_comm, sum_mul, smul_sum (r := sg b σ), ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  simp [slot_slot, slotPermutation_mul, smul_smul]
theorem proj_mul_of {m : Type} {A : Matrix (Fin k → Fin n) m ℂ} (h : ∀ σ, slot n σ * A = sg b σ • A) : proj b k n * A = A := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [proj_eq, Matrix.smul_mul, Matrix.sum_mul, sum_congr rfl fun σ _ => (Matrix.smul_mul _ _ _).trans (congrArg _ (h σ))]
  simp only [smul_smul, symmetrizerSign_mul_self, one_smul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_mul_cancel₀ this]
theorem mul_proj_of {m : Type} {A : Matrix m (Fin k → Fin n) ℂ} (h : ∀ σ, A * slot n σ = sg b σ • A) : A * proj b k n = A := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [proj_eq, Matrix.mul_smul, Matrix.mul_sum, sum_congr rfl fun σ _ => (Matrix.mul_smul _ _ _).trans (congrArg _ (h σ))]
  simp only [smul_smul, symmetrizerSign_mul_self, one_smul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_mul_cancel₀ this]
theorem proj_proj : proj b k n * proj b k n = proj b k n := proj_mul_of slot_proj
theorem proj_conjTranspose : (proj b k n)ᴴ = proj b k n := by
  rw [proj_eq, conjTranspose_smul, conjTranspose_sum, ← Equiv.sum_comp (Equiv.inv _)]
  simp [slot_conjTranspose]
theorem proj_star : IsStarProjection (proj b k n) := ⟨proj_proj, proj_conjTranspose⟩
theorem proj_comm {A : TensorPowerOperator k n} (h : ∀ σ, Commute (slot n σ) A) : Commute (proj b k n) A := by
  rw [proj_eq]; exact (Commute.sum_left _ _ _ fun σ _ => (h σ).smul_left _).smul_left _
theorem commute_proj_tensorPower (X : ComplexSquareMatrix₅ n) : Commute (proj b k n) (tensorPower k X) := proj_comm fun σ => commute_slot_tensorPower σ X
theorem proj_der (X : ComplexSquareMatrix₅ n) : Commute (proj b k n) (der k X) := proj_comm fun σ => slot_der σ X
theorem proj_mul_comp {m : Type} (A : Matrix (Fin k → Fin n) m ℂ) (σ : Perm (Fin k)) (s t) : (proj b k n * A) (s ∘ σ) t = sg b σ * (proj b k n * A) s t := by
  have := slot_mul (proj b k n * A) σ⁻¹ s t
  rw [← Matrix.mul_assoc, slot_proj, Matrix.smul_mul, inv_inv, symmetrizerSign_inv] at this
  exact this.symm
theorem mul_proj_comp {m : Type} (A : Matrix m (Fin k → Fin n) ℂ) (σ : Perm (Fin k)) (s t) : (A * proj b k n) s (t ∘ σ) = sg b σ * (A * proj b k n) s t := by
  rw [← mul_slot (A * proj b k n), Matrix.mul_assoc, proj_slot, Matrix.mul_smul]; rfl
theorem comp_swap {t : Fin k → Fin n} {i j} (h : t i = t j) : t ∘ Equiv.swap i j = t := funext fun x => Equiv.apply_swap_eq_self h x
theorem alt_mul_zero {m : Type} (A : Matrix (Fin k → Fin n) m ℂ) {s} (h : ¬ Function.Injective s) (t) : (proj false k n * A) s t = 0 := by
  obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 h
  have := proj_mul_comp (b := false) A (Equiv.swap i j) s t
  rw [comp_swap e, symmetrizerSign_swap ne] at this
  linear_combination (norm := (simp; try ring)) this / 2
theorem mul_alt_zero {m : Type} (A : Matrix m (Fin k → Fin n) ℂ) (s) {t} (h : ¬ Function.Injective t) : (A * proj false k n) s t = 0 := by
  obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 h
  have := mul_proj_comp (b := false) A (Equiv.swap i j) s t
  rw [comp_swap e, symmetrizerSign_swap ne] at this
  linear_combination (norm := (simp; try ring)) this / 2
theorem proj_inj {t : Fin k → Fin n} (h : Function.Injective t) : proj b k n t t = (k.factorial : ℂ)⁻¹ := by
  rw [proj_apply, sum_eq_single 1 _ (by simp)]
  · simp
  · exact fun σ _ e => if_neg fun q => e (Equiv.ext fun i => (h (congrFun q i)).symm)
theorem proj_const (i : Fin n) : proj true k n (fun _ => i) (fun _ => i) = 1 := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp [proj_apply, sg, Function.comp_def, Fintype.card_perm, this]
theorem proj_ne_zero (hn : 0 < n) : proj b k n ≠ 0 ↔ (b = false → k ≤ n) := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  cases b
  · simp only [forall_const]
    constructor
    · intro h
      by_contra c
      refine h ?_
      ext s t
      rw [← Matrix.mul_one (proj false k n)]
      exact alt_mul_zero _ (fun i => c (by simpa using Fintype.card_le_of_injective s i)) t
    · intro h e
      have q := proj_inj (b := false) (Fin.castLE_injective h)
      rw [e] at q
      exact inv_ne_zero this q.symm
  · simp only [Bool.true_eq_false, false_imp_iff, iff_true]
    intro e
    have := proj_const (k := k) ⟨0, hn⟩
    simp_all

theorem orbit_sum {m : Multiset (Fin n)} (hm : m.card = k) : ∑ t : Fin k → Fin n, (if univ.val.map t = m then proj true k n t t else 0) = 1 := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  obtain ⟨u, rfl⟩ : ∃ u : Fin k → Fin n, univ.val.map u = m := by
    induction m using Quotient.inductionOn with | h l => ?_
    subst hm
    exact ⟨l.get, (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))⟩
  trans ∑ t, proj true k n t u
  · refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · obtain ⟨e, he⟩ := LanglandsGroupTheory.Forms.exists_reorder h
      have := mul_proj_comp (b := true) (1 : TensorPowerOperator k n) e t u
      rwa [Matrix.one_mul, show u ∘ e = t from funext he, sg, if_pos rfl, one_mul] at this
    · rw [proj_apply, sum_eq_zero, mul_zero]
      refine fun σ _ => if_neg ?_
      rintro rfl
      exact h (by rw [← Multiset.map_map, Multiset.map_univ_val_equiv])
  · simp only [proj_apply]
    rw [← mul_sum, sum_comm]
    simp [sg, Fintype.card_perm, this]
theorem sum_orbits {ι : Type} (I : Finset ι) (μ : ι → Multiset (Fin n)) (h : ∀ a ∈ I, (μ a).card = k) (x : Fin n → ℂ) :
    ∑ a ∈ I, ((μ a).map x).prod = ∑ t : Fin k → Fin n, (∑ a ∈ I, if univ.val.map t = μ a then proj true k n t t else 0) * ∏ i, x (t i) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← one_mul (Multiset.prod _), ← orbit_sum (h a ha), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with e
  · rw [← e, Multiset.map_map]; rfl
  · simp
theorem sum_exterior (x : Fin n → ℂ) : (exterior k (univ.val.map x)).sum = ∑ a ∈ powersetCard k univ, ∏ i ∈ a, x i :=
  Finset.esymm_map_val x univ k
theorem trace_proj_diagonal (x : Fin n → ℂ) : (proj b k n * tensorPower k (diagonal x)).trace = ((if b then symmetric k else exterior k) (univ.val.map x)).sum := by
  simp only [tensorPower_diagonal, trace, Matrix.diag, mul_diagonal]
  cases b
  · refine .symm ((sum_exterior x).trans ((sum_orbits (k := k) _ Finset.val (fun a ha => (mem_powersetCard.1 ha).2) x).trans (sum_congr rfl fun t _ => ?_)))
    congr 1
    by_cases h : Function.Injective t
    · rw [sum_eq_single (univ.map ⟨t, h⟩) (fun a _ e => if_neg fun q => e (val_injective q.symm)) (by simp [mem_powersetCard]), if_pos (by rfl), proj_inj h, proj_inj h]
    · rw [← Matrix.mul_one (proj false k n), alt_mul_zero _ h]
      exact sum_eq_zero fun a _ => if_neg fun q => h (Fintype.nodup_map_univ_iff_injective.1 (q ▸ a.nodup))
  · rw [if_pos rfl, LanglandsGroupTheory.Forms.symmetric_map]
    refine .symm ((sum_orbits (k := k) univ (fun s : Sym (Fin n) k => s.1) (fun a _ => a.2) x).trans (sum_congr rfl fun t _ => ?_))
    congr 1
    refine (sum_eq_single (Sym.mk (univ.val.map t) (by simp) : Sym (Fin n) k) (fun a _ e => ?_) (by simp)).trans (if_pos rfl)
    exact if_neg fun q => e (Subtype.ext q.symm)
theorem trace_proj_mul_tensorPower (U : UnitaryMatrixGroup₂ n) : (proj b k n * tensorPower k U.val).trace = ((if b then symmetric k else exterior k) U.val.charpoly.roots).sum := by
  obtain ⟨V, l, v1, -, e⟩ := uni_diag U
  rw [e, roots_conj v1, ← trace_proj_diagonal, map_mul, map_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← (commute_proj_tensorPower _).eq, mul_assoc (proj b k n), ← map_mul, v1, map_one, mul_one]
theorem trace_proj : (proj b k n).trace = if b then ((n + k - 1).choose k : ℂ) else n.choose k := by
  have := trace_proj_diagonal (b := b) (k := k) (n := n) fun _ => 1
  rw [diagonal_one, map_one, mul_one] at this
  rw [this]
  cases b
  · exact (sum_exterior _).trans (by simp)
  · rw [if_pos rfl, LanglandsGroupTheory.Forms.symmetric_map]
    simp [Sym.card_sym_eq_choose]
end Ten
end GeneralLinearForms.Cuspidal
