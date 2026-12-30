import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.LocalUnipotentComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (e_cc e_cl e_inv)

section pure
variable {R : Type} [CommRing R] {n : ℕ}

def LastRowMatrix₅ (ρ : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => if i = Fin.last n then ρ j else if i = j then 1 else 0

theorem rs (σ τ : Fin (n + 1) → R) (j : Fin (n + 1)) :
    ∑ l, σ l * LastRowMatrix₅ τ l j = σ (Fin.last n) * τ j + if j = Fin.last n then 0 else σ j := by
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp [LastRowMatrix₅]
  · have h : ∀ i : Fin n, σ i.castSucc * LastRowMatrix₅ τ i.castSucc j = if i.castSucc = j then σ j else 0 := fun i => by
      unfold LastRowMatrix₅
      rw [if_neg (Fin.castSucc_lt_last i).ne]
      split_ifs with e
      · rw [e, mul_one]
      · rw [mul_zero]
    simp_rw [h]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [if_pos rfl]
      exact Finset.sum_eq_zero fun i _ => if_neg (Fin.castSucc_lt_last i).ne
    · rw [if_neg (Fin.castSucc_lt_last j').ne, Finset.sum_eq_single j']
      · rw [if_pos rfl]
      · intro b _ hb
        exact if_neg fun e => hb (Fin.castSucc_injective _ e)
      · intro h; exact absurd (Finset.mem_univ _) h

theorem Lr_mul (σ τ : Fin (n + 1) → R)
    (h : ∀ j, σ (Fin.last n) * τ j + (if j = Fin.last n then 0 else σ j) = if j = Fin.last n then 1 else 0) :
    LastRowMatrix₅ σ * LastRowMatrix₅ τ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    have : ∀ l, LastRowMatrix₅ σ (Fin.last n) l = σ l := fun l => if_pos rfl
    simp_rw [this]
    rw [rs, h, Matrix.one_apply]
    by_cases e : j = Fin.last n
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
  · have : ∀ l, LastRowMatrix₅ σ i l = if i = l then 1 else 0 := fun l => if_neg hi
    simp_rw [this]
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul, Matrix.one_apply]
    exact if_neg hi

end pure

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_eq_one_of_norm_sub_one_lt_one₁₁ (B : AdeleComponentProperties k) {v : Pl k} {z : v.adicCompletion k} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := ((B.nrm v (z - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := ((B.nrm v (1 - z)).2.2 z).2
    rw [sub_add_cancel, norm_one, norm_sub_rev] at this
    rcases le_max_iff.1 this with h' | h'
    · exact absurd h (not_lt.2 h')
    · exact h'

theorem k1_dec (K : AdelicBasicFactsHold) {v : Pl k} {M : (Ad k)ˣ} (hM : ‖pv v M.val‖ < 1) {κ : GL (Fin (m + 1)) (v.adicCompletion k)}
    (hκ : K1 v M κ) : ∃ (b : Fin m → v.adicCompletion k) (a : GL (Fin m) (v.adicCompletion k))
      (L : GL (Fin (m + 1)) (v.adicCompletion k)), (∀ i, ‖b i‖ ≤ 1) ∧ a ∈ KO v m ∧ L ∈ KO v (m + 1) ∧
      (∀ i j, ‖(L.val - 1) i j‖ ≤ ‖pv v M.val‖) ∧ κ = col m b * up m.le_succ a * L := by
  have B := K.bas k
  have C := K.cmp k (m + 1)
  have A := K.mat (v.adicCompletion k) (m + 1)
  set ρ : Fin (m + 1) → v.adicCompletion k := fun j => κ.val (Fin.last m) j with hρ
  have hd1 : ‖ρ (Fin.last m)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₁₁ B (by
    have := hκ.2 (Fin.last m)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    exact lt_of_le_of_lt this hM)
  have hd : ρ (Fin.last m) ≠ 0 := fun e => by rw [e, norm_zero] at hd1; exact zero_ne_one hd1
  set τ : Fin (m + 1) → v.adicCompletion k := fun j => if j = Fin.last m then (ρ (Fin.last m))⁻¹ else -ρ j / ρ (Fin.last m)
    with hτ
  have t1 : ∀ j, ρ (Fin.last m) * τ j + (if j = Fin.last m then 0 else ρ j) = if j = Fin.last m then 1 else 0 :=
    fun j => by
      by_cases e : j = Fin.last m
      · simp only [hτ, if_pos e]; rw [mul_inv_cancel₀ hd, add_zero]
      · simp only [hτ, if_neg e]; field_simp; ring
  have t2 : ∀ j, τ (Fin.last m) * ρ j + (if j = Fin.last m then 0 else τ j) = if j = Fin.last m then 1 else 0 :=
    fun j => by
      by_cases e : j = Fin.last m
      · simp only [hτ, if_pos e, if_true]; rw [e, inv_mul_cancel₀ hd, add_zero]
      · simp only [hτ, if_neg e, if_true]; field_simp; ring
  let L : GL (Fin (m + 1)) (v.adicCompletion k) := ⟨LastRowMatrix₅ ρ, LastRowMatrix₅ τ, Lr_mul ρ τ t1, Lr_mul τ ρ t2⟩
  have hρ1 : ∀ j, ‖ρ j‖ ≤ 1 := fun j => ((C.ko v κ).1 hκ.1 _ j).1
  have hτ1 : ∀ j, ‖τ j‖ ≤ 1 := fun j => by
    by_cases e : j = Fin.last m
    · simp only [hτ, if_pos e]; rw [norm_inv, hd1, inv_one]
    · simp only [hτ, if_neg e]; rw [norm_div, norm_neg, hd1, div_one]; exact hρ1 j
  have lr1 : ∀ σ : Fin (m + 1) → v.adicCompletion k, (∀ j, ‖σ j‖ ≤ 1) → ∀ i j, ‖LastRowMatrix₅ σ i j‖ ≤ 1 := fun σ h i j => by
    unfold LastRowMatrix₅; split_ifs
    · exact h j
    · simp
    · simp
  have hL : L ∈ KO v (m + 1) := (C.ko v L).2 fun i j => ⟨lr1 ρ hρ1 i j, lr1 τ hτ1 i j⟩
  have hP : IsUnipotentFromRow m (κ * L⁻¹) := by
    intro a' b' ha _
    have ea : a' = Fin.last m := Fin.ext (by have := a'.2; simp only [Fin.val_last]; omega)
    subst ea
    show (κ.val * LastRowMatrix₅ τ) (Fin.last m) b' = _
    rw [Matrix.mul_apply]
    have := rs ρ τ b'
    rw [t1] at this
    rw [this]
    by_cases e : b' = Fin.last m
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
  obtain ⟨y, a, hy, e⟩ := (A.qz m m.le_succ _).1 hP
  obtain ⟨b, y', hy', rfl⟩ := A.zc m y hy
  obtain rfl : y' = 1 := (A.z0 y').2.2.2.1.1 hy'
  rw [one_mul] at e
  have hPK : col m b * up m.le_succ a ∈ KO v (m + 1) := by rw [← e]; exact mul_mem hκ.1 (inv_mem hL)
  have hk := (C.ko v _).1 hPK
  refine ⟨b, a, L, fun i => ?_, ((K.cmp k m).ko v a).2 fun i j => ⟨?_, ?_⟩, hL, fun i j => ?_, ?_⟩
  · rw [← e_cl K.mat b a i]; exact (hk _ _).1
  · rw [← e_cc K.mat b a i j]; exact (hk _ _).1
  · have := (hk i.castSucc j.castSucc).2
    have e' : (col m b * up m.le_succ a : GL (Fin (m + 1)) (v.adicCompletion k)).inv i.castSucc j.castSucc = a.inv i j :=
      e_inv K.mat b a i j
    rwa [e'] at this
  · show ‖(LastRowMatrix₅ ρ - 1) i j‖ ≤ _
    by_cases hi : i = Fin.last m
    · subst hi
      have := hκ.2 j
      rw [Matrix.sub_apply] at this ⊢
      have e2 : LastRowMatrix₅ ρ (Fin.last m) j = κ.val (Fin.last m) j := if_pos rfl
      rw [e2]; exact this
    · rw [Matrix.sub_apply, Matrix.one_apply]
      unfold LastRowMatrix₅
      rw [if_neg hi, sub_self, norm_zero]; exact norm_nonneg _
  · rw [← e, inv_mul_cancel_right]

end GeneralLinearForms.Proofs₂.LevelInvariance
