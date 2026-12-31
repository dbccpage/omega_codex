import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives

open MumfordTateTateForms.LG Finset

variable {L Γ ι : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Fintype ι] (v : Valuation L Γ)
  {n g N : ℕ} {a b C D : Γ}

theorem natCast_le_one (k : ℕ) : v k ≤ 1 := natCast_mem v.integer k

section Leibniz

variable {f h : (Fin g →₀ ℕ) → L} {α : Fin g →₀ ℕ}

theorem leibnizProduct_comm : hm f h α = hm h f α := by
  rw [hm, hm, Finsupp.sum_antidiagonal_swap α fun x y => ((∏ k, (α k).choose (x k) : ℕ) : L) * (f x * h y)]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_comm (f _), ← HasAntidiagonal.mem_antidiagonal.1 hx]
  congr 2
  exact prod_congr rfl fun _ _ => Nat.choose_symm_add.symm

theorem leibnizProduct_apply_zero : hm f h 0 = f 0 * h 0 := by simp [hm]

theorem valuation_leibnizProduct_sub_le (hf : ∀ β : Fin g →₀ ℕ, β.degree ≤ α.degree → v (f β) ≤ a * D ^ β.degree)
    (hh : ∀ β : Fin g →₀ ℕ, β.degree < α.degree → v (h β) ≤ b * D ^ β.degree) :
    v (hm f h α - f 0 * h α) ≤ a * b * D ^ α.degree := by
  rw [hm, ← add_sum_erase _ _ (a := (0, α)) (by simp)]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right, prod_const_one, Nat.cast_one,
    one_mul, add_sub_cancel_left]
  refine v.map_sum_le fun ⟨x, y⟩ hx => ?_
  obtain ⟨ne, e⟩ := mem_erase.1 hx
  obtain rfl : x + y = α := HasAntidiagonal.mem_antidiagonal.1 e
  have pos : x.degree ≠ 0 := fun z => ne (by simp [(Finsupp.degree_eq_zero_iff x).1 z])
  rw [map_add] at hf hh ⊢
  rw [map_mul, map_mul, pow_add, mul_mul_mul_comm a]
  exact mul_le_of_le_one_of_le (natCast_le_one v _) (mul_le_mul' (hf x (by omega)) (hh y (by omega)))

theorem valuation_leibnizProduct_le (hf : ∀ β : Fin g →₀ ℕ, β.degree ≤ α.degree → v (f β) ≤ a * D ^ β.degree)
    (hh : ∀ β : Fin g →₀ ℕ, β.degree ≤ α.degree → v (h β) ≤ b * D ^ β.degree) :
    v (hm f h α) ≤ a * b * D ^ α.degree := by
  rw [← sub_add_cancel (hm f h α) (f 0 * h α)]
  refine v.map_add_le (valuation_leibnizProduct_sub_le v hf fun β k => hh β k.le) ?_
  rw [map_mul, mul_assoc]
  exact mul_le_mul' (by simpa using hf 0) (hh α le_rfl)

theorem le_of_valuation_leibnizProduct_le (ne : f 0 ≠ 0)
    (hf : ∀ β : Fin g →₀ ℕ, β.degree ≤ α.degree → v (f β) ≤ v (f 0) * D ^ β.degree)
    (hh : ∀ β : Fin g →₀ ℕ, β.degree < α.degree → v (h β) ≤ b * D ^ β.degree)
    (le : v (hm f h α) ≤ v (f 0) * b * D ^ α.degree) : v (h α) ≤ b * D ^ α.degree := by
  have := v.map_sub_le le (valuation_leibnizProduct_sub_le v hf hh)
  rw [sub_sub_cancel, map_mul, mul_assoc] at this
  exact le_of_mul_le_mul_left this (v.pos_iff.2 ne)

theorem valuation_jetShift_le_iff (k : Fin g) : v (sh k f α) ≤ a * D * D ^ α.degree ↔
    v (f (α + .single k 1)) ≤ a * D ^ (α + .single k 1).degree := by
  simp [sh, pow_succ', mul_assoc]

theorem eq_zero_or_add_single (α : Fin g →₀ ℕ) : α = 0 ∨ ∃ β k, α = β + .single k 1 :=
  or_iff_not_imp_left.2 fun ne => (Finsupp.ne_iff.1 ne).elim fun k hk =>
    ⟨_, k, (Finsupp.sub_add_single_one_cancel hk).symm⟩

end Leibniz

variable {c : TowerCoefficients ι g L} {Z : Tab n ι g L} {ζ : L} (rel : Rel c N Z) (hc : c.All (v · ≤ C)) (one : 1 ≤ C)
include rel hc one

theorem jets_le_of_first (le : C ≤ D) {m j} (ne : Z m j 0 ≠ 0) (largest : ∀ i, v (Z m i 0) ≤ v (Z m j 0))
    (first : ∀ k, v (sh k (Z m j) 0) ≤ v (Z m j 0) * D) (i α) :
    v (Z m i α) ≤ v (Z m j 0) * D ^ α.degree := by
  obtain ⟨-, -, -, -, wr, hs⟩ := hc
  induction hd : α.degree using Nat.strong_induction_on generalizing i α with | _ d ih => ?_
  replace ih (i) (β : Fin g →₀ ℕ) (h : β.degree < d) := ih _ h i β rfl
  have ih₁ (i k) (β : Fin g →₀ ℕ) (h : β.degree + 1 < d) := (valuation_jetShift_le_iff v k).2 (ih i (β + _) (by simpa))
  have quadric (q : ι × ι → L) (hq : ∀ p, v (q p) ≤ C) (β : Fin g →₀ ℕ) (h : β.degree < d) :
      v (∑ p, q p * hm (Z m p.1) (Z m p.2) β) ≤ v (Z m j 0) * (v (Z m j 0) * D) * D ^ β.degree :=
    v.map_sum_le fun p _ => (map_mul ..).trans_le <| (mul_le_mul' ((hq p).trans le)
      (valuation_leibnizProduct_le v (fun γ _ => ih _ γ (by omega)) fun γ _ => ih _ γ (by omega))).trans_eq (by ac_rfl)
  have own (k) (β : Fin g →₀ ℕ) (h : β.degree < d) :
      v (sh k (Z m j) β) ≤ v (Z m j 0) * D * D ^ β.degree := by
    obtain rfl | ⟨γ, k', rfl⟩ := eq_zero_or_add_single β
    · simpa using first k
    replace h : γ.degree + 1 < d := by simpa using h
    refine (valuation_jetShift_le_iff v k').1 (le_of_valuation_leibnizProduct_le v ne (fun β _ => ih _ β (by omega))
      (fun β _ => (valuation_jetShift_le_iff v k').2 (ih₁ _ _ _ (by simp; omega))) ?_)
    rw [eq_add_of_sub_eq (rel.hs m k' k j γ)]
    exact v.map_add_le ((quadric _ (hs _ _ _) γ (by omega)).trans
        (mul_le_mul' (mul_le_mul' le_rfl (le_mul_of_one_le_right' (one.trans le))) le_rfl))
      ((valuation_leibnizProduct_le v (fun β _ => ih₁ _ _ β (by omega)) fun β _ => ih₁ _ _ β (by omega)).trans_eq (by ac_rfl))
  rw [← hd]
  obtain rfl | ⟨γ, k, rfl⟩ := eq_zero_or_add_single α
  · simpa using largest i
  replace hd : γ.degree + 1 = d := by simpa using hd
  refine (valuation_jetShift_le_iff v k).1 (le_of_valuation_leibnizProduct_le v ne (fun β _ => ih _ β (by omega))
    (fun β _ => ih₁ _ _ β (by omega)) ?_)
  rw [leibnizProduct_comm, eq_add_of_sub_eq (rel.wr m k i j γ)]
  exact v.map_add_le (quadric _ (wr _ _ _) γ (by omega))
    (valuation_leibnizProduct_le v (fun β _ => ih _ β (by omega)) fun β _ => own _ β (by omega))

section Largest

variable {j : (Fin n → ℤ) → ι} (ne : ∀ m, Z m (j m) 0 ≠ 0) (largest : ∀ m i, v (Z m i 0) ≤ v (Z m (j m) 0))
include ne largest

theorem largest_bounds (per : Per N ζ Z) (hN : N ≠ 0) (m) :
    v (Z m (j m) 0) ≤ C ∧ 1 ≤ C * v (Z m (j m) 0) := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨-, hr, null, add, -⟩ := hc
  have root : v ζ = 1 := (pow_eq_one_iff_of_nonneg zero_le hN).1 (by rw [← map_pow, per.1, map_one])
  have finite : (Set.range fun m => v (Z m (j m) 0)).Finite := by
    refine (Set.finite_range fun x : (Fin n → ZMod N) × ι =>
      v (Z (fun s => (x.1 s).val) x.2 0)).subset (Set.range_subset_iff.2 fun m => ⟨(fun s => m s, j m), ?_⟩)
    obtain ⟨e, he⟩ := per.2 m (fun s => (m s : ZMod N).val) (by simp)
    simp only [he, map_mul, map_pow, root, one_pow, one_mul]
  constructor
  · obtain ⟨_, ⟨x, rfl⟩, max⟩ := Set.exists_max_image _ id finite (Set.range_nonempty _)
    replace max (m) : v (Z m (j m) 0) ≤ v (Z x (j x) 0) := max _ ⟨m, rfl⟩
    refine (max m).trans (le_of_pow_le_pow_left₀ three_ne_zero zero_le
      (le_trans (le_of_mul_le_mul_right ?_ (v.pos_iff.2 (ne x))) (le_self_pow₀ one three_ne_zero)))
    rw [← pow_succ, ← map_pow, rel.null]
    exact v.map_sum_le fun p _ => (map_mul ..).trans_le (mul_le_mul' (null _ _) ((largest _ p).trans (max _)))
  · obtain ⟨_, ⟨x, rfl⟩, min⟩ := Set.exists_min_image _ id finite (Set.range_nonempty _)
    replace min (m) : v (Z x (j x) 0) ≤ v (Z m (j m) 0) := min _ ⟨m, rfl⟩
    refine le_trans ?_ (mul_le_mul' le_rfl (min m))
    have pos := v.pos_iff.2 (ne x)
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_of_mul_le_mul_right ?_ (mul_pos pos pos))
    rw [one_pow, one_mul]
    refine (mul_le_mul' (min (x + x)) (min (x - x))).trans ?_
    rw [← map_mul, rel.add]
    refine v.map_sum_le fun p _ => ?_
    simp only [map_mul]
    exact (mul_le_mul' ((add _ _ p).trans (le_mul_of_one_le_right' one))
      (mul_le_mul' (mul_le_mul' (largest _ _) (largest _ _))
        (mul_le_mul' (largest _ _) (largest _ _)))).trans_eq (by rw [sq]; ac_rfl)

theorem zeta_add (per : Per N ζ Z) (hN : N ≠ 0) (two : 1 ≤ C * v 2) {k} {z : (Fin n → ℤ) → L}
    (hz : ∀ m, sh k (Z m (j m)) 0 = z m * Z m (j m) 0) (m m') : v (z (m + m') - z m - z m') ≤ C ^ 9 := by
  have bounds := largest_bounds v rel hc one ne largest per hN
  have value (m i) : v (Z m i 0) ≤ C := (largest m i).trans (bounds m).1
  have error (m i) : v (sh k (Z m i) 0 - z m * Z m i 0) ≤ C * C := by
    refine le_of_mul_le_mul_right ?_ (v.pos_iff.2 (ne m))
    have := rel.wr m k i (j m) 0
    simp only [leibnizProduct_apply_zero, hz] at this
    rw [← map_mul, sub_mul, mul_comm (z m), mul_assoc, this, mul_assoc]
    refine v.map_sum_le fun p _ => ?_
    simp only [map_mul]
    exact mul_le_mul' (hc.2.2.2.2.1 _ _ _ p) (mul_le_mul' (value _ _) (largest _ _))
  let e m i i' := (sh k (Z m i) 0 - z m * Z m i 0) * Z m i' 0 + (sh k (Z m i') 0 - z m * Z m i' 0) * Z m i 0
  have term (m m' i i' r r') : v (e m i i' * (Z m' r 0 * Z m' r' 0)) ≤ C * C * C * (C * C) := by
    rw [map_mul, map_mul]
    refine mul_le_mul' (v.map_add_le ?_ ?_) (mul_le_mul' (value _ _) (value _ _)) <;>
      exact (map_mul ..).trans_le (mul_le_mul' (error _ _) (value _ _))
  have key : v (2 * sh k (Z (m + m') (j (m + m'))) 0 * Z (m - m') (j (m - m')) 0 - 2 * (z m + z m') *
      (Z (m + m') (j (m + m')) 0 * Z (m - m') (j (m - m')) 0)) ≤ C * (C * C * C * (C * C)) := by
    rw [rel.add1, rel.add, mul_sum, ← sum_sub_distrib]
    refine v.map_sum_le fun p _ => le_of_eq_of_le ?_ (mul_le_mul' (hc.2.2.2.1 (j (m + m')) (j (m - m')) p)
      (v.map_add_le (term m m' p.1 p.2.1 p.2.2.1 p.2.2.2) (term m' m p.2.2.1 p.2.2.2 p.1 p.2.1)))
    rw [← map_mul]
    exact congrArg v (by ring)
  rw [hz, show ∀ x y : L, 2 * (z (m + m') * x) * y - 2 * (z m + z m') * (x * y) =
    (z (m + m') - z m - z m') * (2 * (x * y)) from fun _ _ => by ring] at key
  refine (le_mul_of_one_le_right' (one_le_mul two (one_le_mul (bounds (m + m')).2 (bounds (m - m')).2))).trans ?_
  refine le_of_eq_of_le ?_ ((mul_le_mul' key (le_refl (C * C * C))).trans_eq ?_)
  · simp only [map_mul]; ac_rfl
  · simp only [pow_succ, pow_zero, one_mul, mul_assoc]

end Largest

theorem jets_le (per : Per N ζ Z) (unit : v N = 1) (two : 1 ≤ C * v 2) (nonzero : ∀ m, ∃ i, Z m i 0 ≠ 0)
    (m i α) : v (Z m i α) ≤ C ^ (1 + 9 * α.degree) := by
  have : Nonempty ι := ⟨i⟩
  have hN : N ≠ 0 := by rintro rfl; simp at unit
  choose j largest using fun f : ι → (Fin g →₀ ℕ) → L => Finite.exists_max fun i => v (f i 0)
  have ne (m) : Z m (j (Z m)) 0 ≠ 0 := (nonzero m).elim fun i h =>
    v.pos_iff.1 ((v.pos_iff.2 h).trans_le (largest _ i))
  rw [pow_add, pow_one, pow_mul]
  refine (jets_le_of_first v rel hc one (le_self_pow₀ one (n := 9) (by omega)) (ne m) (largest _)
    (fun k => ?_) i α).trans
    (mul_le_mul' (largest_bounds v rel hc one ne (fun _ => largest _) per hN m).1 le_rfl)
  let z m := sh k (Z m (j (Z m))) 0 / Z m (j (Z m)) 0
  have hz (m) : sh k (Z m (j (Z m))) 0 = z m * Z m (j (Z m)) 0 := (div_mul_cancel₀ _ (ne m)).symm
  have add := zeta_add v rel hc one ne (fun _ => largest _) per hN two hz
  have multiple (r : ℕ) : v (z ((r : ℤ) • m) - z 0 - r * z m) ≤ C ^ 9 := by
    induction r with
    | zero => simp
    | succ r ih =>
      refine le_of_eq_of_le (congrArg v ?_) (v.map_add_le ih (add ((r : ℤ) • m) m))
      rw [Nat.cast_succ, Nat.cast_succ, add_smul, one_smul]
      ring
  have top := multiple N
  rw [show z ((N : ℤ) • m) = z 0 by simp only [z, rel.top], sub_self, zero_sub, v.map_neg, map_mul, unit,
    one_mul] at top
  rw [hz, map_mul, mul_comm]
  exact mul_le_mul' le_rfl top

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives
