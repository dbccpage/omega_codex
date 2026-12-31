import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Localised
variable {R : Type} [CommRing R] {n m : ℕ}

def turn (_le : m ≤ n) (k : Fin n) : Fin n := if k.val < m then k else ⟨n - 1 - (k.val - m), by have := k.2; omega⟩
theorem weyl_apply (le : m ≤ n) (i k : Fin n) : partialLongWeylElement R n m i k = if i = turn le k then 1 else 0 := by
  have := i.2; have := k.2
  simp only [partialLongWeylElement, of_apply, turn]
  refine if_congr ?_ rfl rfl
  split_ifs with h <;> simp only [Fin.ext_iff] <;> omega
theorem turn_val (le : m ≤ n) (k : Fin n) : (turn le k).val = if k.val < m then k.val else n - 1 - (k.val - m) := by
  unfold turn; split_ifs <;> rfl
theorem mul_weyl (le : m ≤ n) (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) : (M * partialLongWeylElement R n m) i k = M i (turn le k) := by
  simp [mul_apply, weyl_apply le]
theorem weyl_mul (le : m ≤ n) (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) : (partialLongWeylElement R n m * M) i k = M (turn le i) k := by
  rw [← weyl_transpose]; simp [mul_apply, weyl_apply le]
theorem weylUnit_val (le : m ≤ n) : (weylUnit R le).val = partialLongWeylElement R n m := rfl

theorem cycle_eq (le : m ≤ n) : cycle R n m = (weylUnit R n.zero_le * up le (weylUnit R m.zero_le) * weylUnit R le).val := by
  ext i k
  have hi := i.2; have hk := k.2
  have h : (i.val + m) % n = if i.val + m < n then i.val + m else i.val + m - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Units.val_mul, weylUnit_val, mul_weyl le, weyl_mul n.zero_le, up_apply, cycle, of_apply, h, weyl_apply m.zero_le, Fin.ext_iff, turn_val, Nat.not_lt_zero, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem trace_shift : (shift R n).trace = 0 := by simp [trace, shift]
theorem sup_conj (ξ k : GL (Fin n) R) : sup 0 (ξ⁻¹ * k * ξ) = (ξ.val * shift R n * ξ⁻¹.val * (k.val - 1)).trace := by
  rw [sup_eq_trace, Matrix.mul_sub, trace_sub, Matrix.mul_one, trace_mul_cycle ξ.val, Units.inv_mul, Matrix.one_mul, trace_shift, sub_zero]
  simp only [Units.val_mul, ← Matrix.mul_assoc]
  rw [trace_mul_comm]; simp only [← Matrix.mul_assoc]

theorem sum_castLE (le : m ≤ n) (f : Fin n → R) (h : ∀ i : Fin n, m ≤ i.val → f i = 0) : ∑ i, f i = ∑ i : Fin m, f (i.castLE le) := by
  refine (Fintype.sum_of_injective _ (Fin.castLE_injective le) _ _ (fun i hi => h i ?_) fun _ => rfl).symm
  by_contra hh
  exact hi ⟨⟨i, by omega⟩, rfl⟩
theorem trace_up (le : m ≤ n) (τ : Matrix (Fin n) (Fin n) R) (k : GL (Fin m) R) :
    (τ * ((up le k).val - 1)).trace = (τ.submatrix (Fin.castLE le) (Fin.castLE le) * (k.val - 1)).trace := by
  have h0 : ∀ i j : Fin n, m ≤ i.val ∨ m ≤ j.val → ((up le k).val - 1) i j = 0 := fun i j h => by
    rw [Matrix.sub_apply, up_apply, dif_neg (by omega), one_apply, sub_self]
  simp only [trace, diag, mul_apply]
  rw [sum_castLE le _ fun i hi => Finset.sum_eq_zero fun j _ => by rw [h0 _ _ (.inr hi), mul_zero]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_castLE le _ fun j hj => by rw [h0 _ _ (.inl hj), mul_zero]]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [up_apply, one_apply]

structure Frame (le : m + 1 ≤ n) (ξ ξ' p : GL (Fin n) R) (h₀ : GL (Fin (m + 1)) R) : Prop where
  uni : Uni ξ
  uni' : Uni ξ'
  val : h₀.val = -(shift R (m + 1) - 1) ^ n
  poly : p.val = (1 + shift R n) ^ (m + 1)
  eq : weylUnit R n.zero_le * up le (weylUnit R (m + 1).zero_le) * weylUnit R le * (up le h₀⁻¹ * ξ) * p = ξ'
  type k : sup 0 (ξ⁻¹ * up le k * ξ) = sup 0 k - (k.val - 1).trace + if m + 1 = n then (lastRow₄ k - lastRow₄ 1) ⬝ᵥ (fun i => h₀.val i 0) else 0
  far s : (∀ i k : Fin n, k.val ≤ i.val + 1 → (s.val - 1) i k = 0) → sup 0 (ξ⁻¹ * s * ξ) = 0
  sum : sup 0 ξ' + (if m + 1 = n then lastRow₄ 1 ⬝ᵥ (fun i => h₀.val i 0) else 0) = sup 0 ξ + n * (m + 1)

theorem exists_frame (h : St_matrices) (R : Type) [CommRing R] (le : m + 1 ≤ n) : ∃ (ξ ξ' : GL (Fin n) ℤ) (h₀ : GL (Fin (m + 1)) ℤ), ∃ p,
    Frame le (GeneralLinearGroup.map (Int.castRingHom R) ξ) (GeneralLinearGroup.map (Int.castRingHom R) ξ') p (GeneralLinearGroup.map (Int.castRingHom R) h₀) := by
  obtain ⟨ξ, ξ', h₀, u, u', hv, he, ht, hf, hs⟩ := h n m le
  set f := Int.castRingHom R
  have val : ∀ {N : ℕ} (g : GL (Fin N) ℤ), (GeneralLinearGroup.map f g).val = f.mapMatrix g.val := fun _ => rfl
  have ap : ∀ {N : ℕ} (g : GL (Fin N) ℤ) i k, (GeneralLinearGroup.map f g).val i k = f (g.val i k) := fun _ _ _ => rfl
  have uni : ∀ g : GL (Fin n) ℤ, Uni g → Uni (GeneralLinearGroup.map f g) := fun g hg a b hab => by
    rw [ap, hg a b hab]; split_ifs <;> simp
  have sh : ∀ N, f.mapMatrix (shift ℤ N) = shift R N := fun N => by
    ext i k; simp [shift]
  have cy : f.mapMatrix (cycle ℤ n (m + 1)) = cycle R n (m + 1) := by
    ext i k; simp [cycle]
  have hup : ∀ g, GeneralLinearGroup.map f (up le g) = up le (GeneralLinearGroup.map f g) := fun g => by
    ext i k; rw [ap, up_apply, up_apply]; split_ifs <;> simp [ap]
  have su : ∀ g : GL (Fin n) ℤ, sup 0 (GeneralLinearGroup.map f g) = f (sup 0 g) := fun g => by
    simp only [sup, ap, map_sum, apply_ite f, map_zero]
  have tau : ∀ i k, ((GeneralLinearGroup.map f ξ).val * shift R n * (GeneralLinearGroup.map f ξ)⁻¹.val) i k = f ((ξ.val * shift ℤ n * ξ⁻¹.val) i k) := fun i k => by
    rw [← map_inv, val, val, ← sh, ← map_mul, ← map_mul]; rfl
  refine ⟨ξ, ξ', h₀, _, uni _ u, uni _ u', ?_, ?_, mul_inv_cancel_left _ _, fun k => ?_, fun s hs => ?_, ?_⟩
  · rw [val, hv, map_neg, map_pow, map_sub, sh, map_one]
  · have := congrArg f.mapMatrix he
    rw [map_mul, map_mul, cy, map_pow, map_add, map_one, sh, ← val, ← val, map_mul, hup, map_inv, cycle_eq le, ← Units.val_mul] at this
    rw [Units.val_mul, ← this, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · rw [sup_conj, trace_up]
    have : ((GeneralLinearGroup.map f ξ).val * shift R n * (GeneralLinearGroup.map f ξ)⁻¹.val).submatrix (Fin.castLE le) (Fin.castLE le) =
        shift R (m + 1) - 1 + of fun i k : Fin (m + 1) => if k.val + 1 = n then f (h₀.val i 0) else 0 := by
      ext i k
      rw [submatrix_apply, tau, ht, ← sh]
      simp only [map_add, map_sub, apply_ite f, Matrix.add_apply, Matrix.sub_apply, of_apply, one_apply, map_zero, map_one]; rfl
    rw [this, Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub, Matrix.one_mul, Matrix.mul_sub, trace_sub, Matrix.mul_one, trace_shift, sub_zero, ← sup_eq_trace]
    congr 1
    simp only [trace, diag, mul_apply, of_apply, lastRow_succ, dotProduct, ap]
    split_ifs with hn
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (Fin.last m) (fun b _ hb => by
        rw [if_neg (fun hh => hb (Fin.ext (by simp; omega))), zero_mul]) (by simp), if_pos (by simpa using hn), mul_comm]; rfl
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by have := j.2; omega), zero_mul]
  · rw [sup_conj]
    simp only [trace, diag, mul_apply (N := s.val - 1)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hh : j.val + 1 < i.val
    · rw [tau, hf _ _ hh, map_zero, zero_mul]
    · rw [hs _ _ (by omega), mul_zero]
  · have := congrArg f hs
    simp only [map_add, map_sub, map_mul, map_natCast, map_one, apply_ite f, map_zero] at this
    rw [su, su, ← this, lastRow_succ]
    have : (1 : GL (Fin (m + 1)) R).val (Fin.last m) ⬝ᵥ (fun i => (GeneralLinearGroup.map f h₀).val i 0) = f (h₀.val (Fin.last m) 0) := by
      simp [dotProduct, one_apply, ap]
    rw [this]; ring

end Localised
end GeneralLinearForms.Pairs
