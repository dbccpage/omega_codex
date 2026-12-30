import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {G : Type} [Group G]

theorem hp_zero {n : ℕ} (γ : Fin n → G) : headProd γ 0 = 1 := by simp [headProd]

theorem hp_succ {n : ℕ} (γ : Fin n → G) (k : ℕ) (hk : k < n) :
    headProd γ (k + 1) = headProd γ k * γ ⟨k, hk⟩ := by
  unfold headProd
  rw [List.prod_take_succ _ _ (by simpa using hk)]
  simp

theorem hp_map {H : Type} [Group H] (f : G →* H) {n : ℕ} (γ : Fin n → G) (k : ℕ) :
    f (headProd γ k) = headProd (fun i => f (γ i)) k := by
  unfold headProd
  rw [map_list_prod, List.map_take, List.map_ofFn]; rfl

theorem hp_tail {n : ℕ} (g : Fin (n + 1) → G) (k : ℕ) (hk : k ≤ n) :
    headProd (fun i : Fin n => g i.succ) k = (g 0)⁻¹ * headProd g (k + 1) := by
  induction k with
  | zero => rw [hp_zero, hp_succ g 0 (by omega), hp_zero]; simp
  | succ k ih =>
    rw [hp_succ _ k (by omega), ih (by omega), hp_succ g (k + 1) (by omega), mul_assoc]; rfl

def skipIdx (i k : ℕ) : ℕ := if k < i then k else k + 1

theorem hp_contract {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) (k : ℕ) (hk : k ≤ n) :
    headProd (Fin.contractNth j (· * ·) g) k = headProd g (skipIdx (j + 1) k) := by
  induction k with
  | zero => simp [hp_zero, skipIdx]
  | succ k ih =>
    rw [hp_succ _ k (by omega), ih (by omega)]
    have e1 := hp_succ g k (by omega)
    have e2 := hp_succ g (k + 1) (by omega)
    simp only [Fin.contractNth, skipIdx]
    split_ifs <;> first | omega | skip
    all_goals first
      | (rw [e1]; rfl)
      | (rw [e2, e1, mul_assoc]; rfl)
      | (rw [e2]; rfl)

theorem hp_castAdd {b q : ℕ} (γ : Fin (b + q) → G) (k : ℕ) (hk : k ≤ b) :
    headProd (fun j : Fin b => γ (Fin.castAdd q j)) k = headProd γ k := by
  induction k with
  | zero => simp [hp_zero]
  | succ k ih => rw [hp_succ _ k (by omega), ih (by omega), hp_succ γ k (by omega)]; rfl

variable {Λ V W : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

def diffMul {n : ℕ} (μ : MultilinearMap Λ (fun _ : Fin n => V) W) (a : ℕ → V) : W :=
  μ fun j => a (j + 1) - a j

theorem diffMul_congr {n : ℕ} (μ : MultilinearMap Λ (fun _ : Fin n => V) W) {a a' : ℕ → V}
    (h : ∀ k ≤ n, a k = a' k) : diffMul μ a = diffMul μ a' := by
  unfold diffMul; congr 1; funext j; rw [h _ (by omega), h _ (by omega)]

theorem diffMul_piece {n : ℕ} (μ : MultilinearMap Λ (fun _ : Fin n => V) W) (a : ℕ → V) (i : ℕ)
    (hi : i ≤ n + 1) :
    diffMul μ (fun k => a (skipIdx i k)) = (if i ≤ n then μ (fun j => a (skipIdx i j + 1) - a (skipIdx i j)) else 0) +
      (if i = 0 then 0 else μ (fun j => a (skipIdx (i - 1) j + 1) - a (skipIdx (i - 1) j))) := by
  unfold diffMul
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos (Nat.zero_le _), if_pos rfl, add_zero]
    congr 1
  by_cases hn : i = n + 1
  · subst hn
    rw [if_neg (by omega), if_neg h0, zero_add]
    congr 1; funext j
    have := j.2
    simp only [skipIdx, Nat.add_sub_cancel, if_pos j.2, if_pos (show (j : ℕ) < n + 1 by omega),
      if_pos (show (j : ℕ) + 1 < n + 1 by omega)]
  rw [if_pos (by omega), if_neg h0]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set F : Fin n → V := fun j => a (skipIdx (m + 1) j + 1) - a (skipIdx (m + 1) j) with hF
  let j₀ : Fin n := ⟨m, by omega⟩
  have h1 : (fun j : Fin n => a (skipIdx (m + 1) (j + 1)) - a (skipIdx (m + 1) j)) =
      Function.update F j₀ (F j₀ + (a (m + 2) - a (m + 1))) := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp only [Function.update_self, F, j₀, skipIdx]
      simp only [if_pos (show m < m + 1 by omega), if_neg (show ¬ m + 1 < m + 1 by omega)]
      abel
    · rw [Function.update_of_ne hj]
      have : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
      simp only [F, skipIdx]
      split_ifs <;> first | rfl | omega
  have h2 : (fun j : Fin n => a (skipIdx m j + 1) - a (skipIdx m j)) = Function.update F j₀ (a (m + 2) - a (m + 1)) := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp only [Function.update_self, j₀, skipIdx, if_neg (lt_irrefl m)]
    · rw [Function.update_of_ne hj]
      have : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
      simp only [F, skipIdx]
      split_ifs <;> first | rfl | omega
  rw [h1, h2, MultilinearMap.map_update_add, Function.update_eq_self]

theorem diffMul_alt {n : ℕ} (μ : MultilinearMap Λ (fun _ : Fin n => V) W) (a : ℕ → V) :
    ∑ i ∈ Finset.range (n + 2), (-1 : Λ) ^ i • diffMul μ (fun k => a (skipIdx i k)) = 0 := by
  let E : ℕ → W := fun i => μ (fun j => a (skipIdx i j + 1) - a (skipIdx i j))
  let G' : ℕ → W := fun i => (-1 : Λ) ^ i • (if i ≤ n then E i else 0)
  let H : ℕ → W := fun i => if i = 0 then 0 else G' (i - 1)
  have key : ∀ i ∈ Finset.range (n + 2), (-1 : Λ) ^ i • diffMul μ (fun k => a (skipIdx i k)) = H (i + 1) - H i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [diffMul_piece μ a i (by omega)]
    rcases i with _ | m
    · simp [H, G', E]
    · simp only [H, G', E, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero m),
        if_pos (show m ≤ n by omega), pow_succ, mul_neg, mul_one, neg_smul, smul_add]
      split_ifs <;> (try simp only [smul_zero, zero_add]) <;> abel
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub]
  simp [H, G']

theorem isCocycle_multilinear_translates (M : Rep.{0} Λ G) (ρ : Representation Λ G V) (x : G → V)
    (hx : ∀ g h, x (g * h) = x g + ρ g (x h)) {n : ℕ} (μ : MultilinearMap Λ (fun _ : Fin n => V) M.V)
    (hμ : ∀ g v, μ (fun j => ρ g (v j)) = M.ρ g (μ v)) :
    IsCoc M n (fun γ => μ fun j => ρ (headProd γ j) (x (γ j))) := by
  have hω : ∀ γ : Fin n → G, μ (fun j => ρ (headProd γ j) (x (γ j))) = diffMul μ (fun k => x (headProd γ k)) := by
    intro γ; unfold diffMul; congr 1; funext j
    show _ = x (headProd γ (j + 1)) - x (headProd γ j)
    rw [hp_succ γ j j.2, hx]; simp
  unfold IsCoc
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  set A : ℕ → V := fun k => x (headProd g k)
  have t0 : M.ρ (g 0) (μ fun j => ρ (headProd (fun i : Fin n => g i.succ) j) (x (g (Fin.succ j)))) =
      diffMul μ (fun k => A (skipIdx 0 k)) := by
    have := hω (fun i => g i.succ)
    rw [this]; unfold diffMul
    rw [← hμ]; congr 1; funext j
    have h1 := hp_tail g j (by omega)
    have h2 := hp_tail g (j + 1) (by omega)
    simp only [A, skipIdx, Nat.not_lt_zero, if_false, map_sub]
    rw [h1, h2]
    have e : ∀ y, ρ (g 0) (x ((g 0)⁻¹ * y)) = x y - x (g 0) := by
      intro y; have := hx (g 0) ((g 0)⁻¹ * y); rw [mul_inv_cancel_left] at this; rw [this]; abel
    rw [e, e]; abel
  have tj : ∀ j : Fin (n + 1), (μ fun i => ρ (headProd (Fin.contractNth j (· * ·) g) i)
      (x (Fin.contractNth j (· * ·) g i))) = diffMul μ (fun k => A (skipIdx (j + 1) k)) := by
    intro j
    rw [hω]; exact diffMul_congr μ fun k hk => by simp only [A]; rw [hp_contract j g k hk]
  simp only [tj]
  rw [t0]
  have := diffMul_alt μ A
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun i => (-1 : Λ) ^ (i + 1) • diffMul μ (fun k => A (skipIdx (i + 1) k)))] at this
  rw [Pi.zero_apply, add_comm]; simpa using this

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]

def fibFact {n σ : ℕ} (c : Fin n → Fin σ) : ℕ :=
  ∏ t : Fin σ, (Finset.univ.filter fun j => c j = t).card.factorial

def divMul (σ : ℕ) (s : Fin σ → Module.End Λ V) (n : ℕ) :
    MultilinearMap Λ (fun _ : Fin n => V) (⋀[Λ]^n V) :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin σ => Monotone c),
    Ring.inverse (fibFact c : Λ) • (exteriorPower.ιMulti Λ n).toMultilinearMap.compLinearMap (fun j => s (c j))

theorem divMul_apply (σ : ℕ) (s : Fin σ → Module.End Λ V) (n : ℕ) (v : Fin n → V) :
    divMul σ s n v = ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin σ => Monotone c),
      Ring.inverse (fibFact c : Λ) • exteriorPower.ιMulti Λ n (fun j => s (c j) (v j)) := by
  simp [divMul]

theorem fibFact_perm {n σ : ℕ} (c : Fin n → Fin σ) (τ : Equiv.Perm (Fin n)) : fibFact (c ∘ τ) = fibFact c := by
  unfold fibFact
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  refine Finset.card_bij (fun j _ => τ j) (by simp) (by simp) ?_
  intro b hb
  exact ⟨τ.symm b, by simpa using hb, by simp⟩

theorem card_mono {n σ : ℕ} (d : Fin n → Fin σ) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => Monotone (d ∘ τ)).card = fibFact d := by
  set τ₀ := Tuple.sort d
  have h0 : Monotone (d ∘ τ₀) := Tuple.monotone_sort d
  have : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => Monotone (d ∘ τ)).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => d ∘ π = d).card := by
    refine Finset.card_nbij' (fun τ => τ * τ₀⁻¹) (fun π => π * τ₀) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
      have hu := Tuple.unique_monotone hτ h0
      funext x
      have := congrFun hu (τ₀⁻¹ x)
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at this ⊢
      rw [this]; simp
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hπ]; exact h0
    · intro τ _; simp
    · intro π _; simp
  rw [this, ← Fintype.card_subtype, DomMulAct.stabilizer_card]
  unfold fibFact
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fintype.card_subtype]

theorem fact_unit (six : IsUnit (6 : Λ)) (k : ℕ) (hk : k ≤ 4) : IsUnit ((k.factorial : ℕ) : Λ) := by
  have h2 : IsUnit (2 : Λ) := isUnit_of_mul_isUnit_left (show IsUnit ((2 : Λ) * 3) by norm_num; exact six)
  interval_cases k
  · simp
  · simp
  · simpa [Nat.factorial] using h2
  · simpa [Nat.factorial] using six
  · have : ((Nat.factorial 4 : ℕ) : Λ) = 6 * 2 * 2 := by norm_num [Nat.factorial]
    rw [this]; exact (six.mul h2).mul h2

theorem fibFact_unit {n σ : ℕ} (six : IsUnit (6 : Λ)) (d : Fin n → Fin σ)
    (h : ∀ t, (Finset.univ.filter fun j => d j = t).card ≤ 4) : IsUnit ((fibFact d : ℕ) : Λ) := by
  unfold fibFact
  rw [Nat.cast_prod]
  exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    fun t _ => fact_unit six _ (h t)

theorem vanish {n σ : ℕ} {M : Type} [AddCommGroup M] [Module Λ M]
    (f : MultilinearMap Λ (fun _ : Fin n => V) M) (d : Fin n → Fin σ) (E : Fin σ → Fin 4 → V)
    (hf : ∀ v i j, i ≠ j → d i = d j → v i = v j → f v = 0) (u : Fin n → V)
    (hu : ∀ i, u i ∈ Submodule.span Λ (Set.range (E (d i)))) (t : Fin σ)
    (ht : 4 < (Finset.univ.filter fun j => d j = t).card) : f u = 0 := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun Λ).1 (hu i)
  have : u = fun i => ∑ m, a i m • E (d i) m := funext fun i => (ha i).symm
  rw [this, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  obtain ⟨i, hi, j, hj, hij, hr⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset (Fin 4))) (by simpa using ht) (f := r) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [hf _ i j hij (by rw [hi, hj]) (by show E (d i) (r i) = E (d j) (r j); rw [hr, hi, hj]), smul_zero]

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]

theorem sign_sq_smul {M : Type} [AddCommGroup M] (τ : Equiv.Perm (Fin n)) (x : M) :
    (Equiv.Perm.sign τ : ℤ) • (Equiv.Perm.sign τ : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem sum_sign_smul_divMul_eq_iotaMulti {n σ : ℕ} (s : Fin σ → Module.End Λ V) (orth : CompleteOrthogonalIdempotents s)
    (four : ∀ i, ∃ e : Fin 4 → V, LinearMap.range (s i) = Submodule.span Λ (Set.range e))
    (six : IsUnit (6 : Λ)) (v : Fin n → V) :
    ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • divMul σ s n (fun i => v (τ i)) =
      exteriorPower.ιMulti Λ n v := by
  choose E hE using four
  set T : (Fin n → Fin σ) → ⋀[Λ]^n V := fun d => exteriorPower.ιMulti Λ n (fun i => s (d i) (v i)) with hT
  have h1 : ∀ (τ : Equiv.Perm (Fin n)) (c : Fin n → Fin σ),
      exteriorPower.ιMulti Λ n (fun j => s (c j) (v (τ j))) = (Equiv.Perm.sign τ : ℤ) • T (c ∘ τ.symm) := by
    intro τ c
    have := (exteriorPower.ιMulti Λ n).map_perm (fun i => s (c (τ.symm i)) (v i)) τ
    rw [Units.smul_def] at this
    rw [show T (c ∘ τ.symm) = exteriorPower.ιMulti Λ n (fun i => s (c (τ.symm i)) (v i)) from rfl, ← this]
    congr 1; funext j; simp
  have h2 : ∀ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • divMul σ s n (fun i => v (τ i)) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin n → Fin σ => Monotone (d ∘ τ)), Ring.inverse (fibFact d : Λ) • T d := by
    intro τ
    rw [divMul_apply, Finset.smul_sum]
    refine Finset.sum_nbij' (fun c => c ∘ τ.symm) (fun d => d ∘ τ) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      convert hc using 1; funext j; simp
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd
    · intro c _; funext j; show c (τ.symm (τ j)) = c j; simp
    · intro d _; funext j; show d (τ (τ.symm j)) = d j; simp
    · intro c _
      rw [smul_comm, h1, sign_sq_smul, fibFact_perm]
  simp only [h2]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hv : v = fun i => ∑ t, s t (v i) := by
    funext i; rw [← LinearMap.sum_apply, orth.complete]; rfl
  conv_rhs => rw [hv]
  rw [show (exteriorPower.ιMulti Λ n) (fun i => ∑ t, s t (v i)) = ∑ r : Fin n → Fin σ, T r from
    (exteriorPower.ιMulti Λ n).toMultilinearMap.map_sum (fun i t => s t (v i))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_mono, ← Nat.cast_smul_eq_nsmul Λ, smul_smul]
  by_cases h : ∀ t, (Finset.univ.filter fun j => d j = t).card ≤ 4
  · rw [Ring.mul_inverse_cancel _ (fibFact_unit six d h), one_smul]
  · push Not at h
    obtain ⟨t, ht⟩ := h
    have hz : T d = 0 := vanish (exteriorPower.ιMulti Λ n).toMultilinearMap d E
      (fun u i j hij _ hu => (exteriorPower.ιMulti Λ n).map_eq_zero_of_eq u hu hij) _
      (fun i => hE (d i) ▸ LinearMap.mem_range_self _ _) t ht
    rw [hz, smul_zero]

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V R : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group R] {b : ℕ}

def extRep (ρ : Representation Λ R V) (n : ℕ) : Representation Λ R (⋀[Λ]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by simp only [map_one, Module.End.one_eq_id, exteriorPower.map_id]
  map_mul' g h := by simp only [map_mul, Module.End.mul_eq_comp, exteriorPower.map_comp]

theorem extRep_apply (ρ : Representation Λ R V) (n : ℕ) (g : R) (w : ⋀[Λ]^n V) :
    extRep ρ n g w = exteriorPower.map n (ρ g) w := rfl

theorem divMul_eqv (B : Blocks Λ V R b) (n : ℕ) (r : R) (v : Fin n → V) :
    divMul B.σ B.s n (fun j => B.ρ r (v j)) = extRep B.ρ n r (divMul B.σ B.s n v) := by
  rw [divMul_apply, divMul_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, extRep_apply, exteriorPower.map_apply_ιMulti]
  congr 2; funext j
  show B.s (c j) (B.ρ r (v j)) = B.ρ r (B.s (c j) (v j))
  rw [← Module.End.mul_apply, B.comm, Module.End.mul_apply]

theorem phi_swap (B : Blocks Λ V R b) (w : Fin b → V) {x y : Fin b} (hxy : x ≠ y) (hb : B.bl x = B.bl y) :
    B.φ (w ∘ Equiv.swap x y) = - B.φ w := by
  have hz : ∀ u : Fin b → V, u x = u y → B.φ u = 0 := fun u h => B.alt u x y hxy hb h
  have e0 := hz (Function.update (Function.update w x (w x + w y)) y (w x + w y))
    (by simp [Function.update_apply, hxy, hxy.symm])
  have u1 : Function.update (Function.update w x (w x + w y)) y (w x) =
      Function.update (Function.update w y (w x)) x (w x + w y) := Function.update_comm hxy _ _ _
  have u2 : Function.update (Function.update w x (w x + w y)) y (w y) = Function.update w x (w x + w y) := by
    rw [Function.update_comm hxy, Function.update_eq_self]
  rw [MultilinearMap.map_update_add, u1, u2, MultilinearMap.map_update_add, MultilinearMap.map_update_add,
    hz (Function.update (Function.update w y (w x)) x (w x)) (by simp [Function.update_apply, hxy, hxy.symm]),
    hz (Function.update w x (w y)) (by simp [Function.update_apply, hxy, hxy.symm]), Function.update_eq_self,
    ← Equiv.comp_swap_eq_update x y w] at e0
  linear_combination e0

theorem block_swap_eq_of_block_eq (B : Blocks Λ V R b) {x y : Fin b} (h : B.bl x = B.bl y) (z : Fin b) :
    B.bl (Equiv.swap x y z) = B.bl z := by
  rcases eq_or_ne z x with rfl | hx
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne z y with rfl | hy
  · rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem phi_perm (B : Blocks Λ V R b) (τ : Equiv.Perm (Fin b)) (hτ : ∀ j, B.bl (τ j) = B.bl j)
    (w : Fin b → V) : B.φ (w ∘ τ) = (Equiv.Perm.sign τ : ℤ) • B.φ w := by
  suffices H : ∀ k (τ : Equiv.Perm (Fin b)), τ.support.card = k → (∀ j, B.bl (τ j) = B.bl j) →
      ∀ w : Fin b → V, B.φ (w ∘ τ) = (Equiv.Perm.sign τ : ℤ) • B.φ w from H _ τ rfl hτ w
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ h hτ w
  by_cases h1 : τ = 1
  · subst h1; simp
  obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
    by_contra hc; push Not at hc; exact h1 (Equiv.ext hc)
  set τ' := Equiv.swap x (τ x) * τ with hτ'
  have hbx : B.bl x = B.bl (τ x) := (hτ x).symm
  have hτ'b : ∀ j, B.bl (τ' j) = B.bl j := fun j => by
    simp only [hτ', Equiv.Perm.coe_mul, Function.comp_apply]; rw [block_swap_eq_of_block_eq B hbx, hτ]
  have hlt : τ'.support.card < k := h ▸ Equiv.Perm.card_support_swap_mul hx
  have heq : τ = Equiv.swap x (τ x) * τ' := (Equiv.swap_mul_self_mul x (τ x) τ).symm
  have hw : w ∘ τ = (w ∘ Equiv.swap x (τ x)) ∘ τ' := by
    funext j; simp [hτ']
  have hs : Equiv.Perm.sign τ = - Equiv.Perm.sign τ' := by
    conv_lhs => rw [heq]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hx)]; simp
  rw [hw, ih _ hlt τ' rfl hτ'b _, phi_swap B w (Ne.symm hx) hbx, hs]
  simp

theorem card_stab {n σ : ℕ} (d : Fin n → Fin σ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => d ∘ π = d).card = fibFact d := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
  unfold fibFact
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fintype.card_subtype]

def bigPhi (B : Blocks Λ V R b) : ⋀[Λ]^b V →ₗ[Λ] Λ :=
  exteriorPower.alternatingMapLinearEquiv (MultilinearMap.alternatization B.φ)

theorem bigPhi_ιMulti (B : Blocks Λ V R b) (u : Fin b → V) :
    bigPhi B (exteriorPower.ιMulti Λ b u) =
      ∑ τ : Equiv.Perm (Fin b), (Equiv.Perm.sign τ : ℤ) • B.φ (fun i => u (τ i)) := by
  simp [bigPhi, MultilinearMap.alternatization_apply, Units.smul_def]

theorem bigPhi_map (B : Blocks Λ V R b) (r : R) (w : ⋀[Λ]^b V) :
    bigPhi B (extRep B.ρ b r w) = (B.ξ r : Λ) * bigPhi B w := by
  have : (bigPhi B).comp (exteriorPower.map b (B.ρ r)) = (B.ξ r : Λ) • bigPhi B := by
    apply exteriorPower.linearMap_ext
    ext u
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, bigPhi_ιMulti, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [show (fun i => (B.ρ r ∘ u) (τ i)) = fun i => B.ρ r ((fun i => u (τ i)) i) from rfl, B.eqv,
      mul_smul_comm]
  exact LinearMap.congr_fun this w

theorem ev_eig (B : Blocks Λ V R b) (f : ⋀[Λ]^b V →ₗ[Λ] Λ) (r : R) :
    f (extRep B.ρ b r (exteriorPower.ιMulti Λ b B.v₀)) = (B.ξ r : Λ) * f (exteriorPower.ιMulti Λ b B.v₀) := by
  rw [extRep_apply, exteriorPower.map_apply_ιMulti]
  exact B.eig (f.compAlternatingMap (exteriorPower.ιMulti Λ b)) r

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V R : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group R] {b : ℕ}

theorem phi_zero_of (B : Blocks Λ V R b) (u : Fin b → V) (j : Fin b) (i : Fin B.σ) (hi : i ≠ B.bl j)
    (hu : B.s i (u j) = u j) : B.φ u = 0 := by
  rw [← B.proj]
  apply MultilinearMap.map_coord_zero _ j
  show B.s (B.bl j) (u j) = 0
  rw [← hu, ← Module.End.mul_apply, B.orth.ortho (Ne.symm hi), LinearMap.zero_apply]

theorem bigPhi_divMul (B : Blocks Λ V R b) (hu : IsUnit ((fibFact B.bl : ℕ) : Λ)) (v : Fin b → V) :
    bigPhi B (divMul B.σ B.s b v) = B.φ v := by
  have key : ∀ c ∈ Finset.univ.filter (fun c : Fin b → Fin B.σ => Monotone c), ∀ τ : Equiv.Perm (Fin b),
      Ring.inverse ((fibFact c : ℕ) : Λ) * ((Equiv.Perm.sign τ : ℤ) • B.φ (fun i => B.s (c (τ i)) (v (τ i)))) =
      if c = B.bl ∘ τ.symm then Ring.inverse ((fibFact B.bl : ℕ) : Λ) * B.φ v else 0 := by
    intro c hc τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases h : ∀ j, c (τ j) = B.bl j
    · have hcτ : c ∘ τ = B.bl := funext h
      have hc' : c = B.bl := by
        have := Tuple.unique_monotone (f := c) (σ := τ) (τ := 1) (hcτ ▸ B.mono) (by simpa using hc)
        rw [← hcτ, this]; rfl
      subst hc'
      rw [if_pos (by funext j; have := h (τ.symm j); simp at this; simp [this])]
      rw [show (fun i => B.s (B.bl (τ i)) (v (τ i))) = (fun i => B.s (B.bl i) (v i)) ∘ τ from rfl,
        phi_perm B τ h, B.proj, sign_sq_smul]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [if_neg (fun hc' => hj (by rw [hc']; simp)),
        phi_zero_of B _ j (c (τ j)) hj (by show B.s (c (τ j)) (B.s (c (τ j)) (v (τ j))) = B.s (c (τ j)) (v (τ j)); rw [← Module.End.mul_apply, (B.orth.idem _).eq]),
        smul_zero, mul_zero]
  rw [divMul_apply, map_sum]
  simp only [map_smul, bigPhi_ιMulti, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun τ _ => key c hc τ, Finset.sum_comm]
  simp only [Finset.sum_ite_eq']
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter fun τ : Equiv.Perm (Fin b) =>
      B.bl ∘ τ.symm ∈ Finset.univ.filter (fun c : Fin b → Fin B.σ => Monotone c)).card = fibFact B.bl := by
    rw [← card_mono]
    refine Finset.card_nbij' (fun τ => τ.symm) (fun τ => τ.symm) ?_ ?_ ?_ ?_
    · intro τ hτ; simpa using hτ
    · intro τ hτ; simpa using hτ
    · intro τ _; simp
    · intro τ _; simp
  rw [hcard, ← Nat.cast_smul_eq_nsmul Λ, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

theorem bigPhi_v0 (B : Blocks Λ V R b) :
    bigPhi B (exteriorPower.ιMulti Λ b B.v₀) = ((fibFact B.bl : ℕ) : Λ) := by
  rw [bigPhi_ιMulti]
  have key : ∀ τ : Equiv.Perm (Fin b), (Equiv.Perm.sign τ : ℤ) • B.φ (fun i => B.v₀ (τ i)) =
      if B.bl ∘ τ = B.bl then 1 else 0 := by
    intro τ
    by_cases h : B.bl ∘ τ = B.bl
    · rw [if_pos h, show (fun i => B.v₀ (τ i)) = B.v₀ ∘ τ from rfl,
        phi_perm B τ (fun j => congrFun h j), sign_sq_smul, B.one]
    · rw [if_neg h]
      have : ∃ j, B.bl (τ j) ≠ B.bl j := by
        by_contra hc; push Not at hc; exact h (funext hc)
      obtain ⟨j, hj⟩ := this
      rw [phi_zero_of B _ j (B.bl (τ j)) hj (B.mem (τ j)), smul_zero]
  rw [Finset.sum_congr rfl fun τ _ => key τ, ← Finset.sum_filter, Finset.sum_const, card_stab,
    nsmul_eq_mul, mul_one]

theorem isUnit_fibFact_blocks (B : Blocks Λ V R b) : IsUnit ((fibFact B.bl : ℕ) : Λ) := by
  by_cases h : ∀ t, (Finset.univ.filter fun j => B.bl j = t).card ≤ 4
  · exact fibFact_unit B.six _ h
  push Not at h
  obtain ⟨t, ht⟩ := h
  choose E hE using B.four
  have h0 : B.φ B.v₀ = 0 := vanish B.φ B.bl E (fun v i j hij hb hv => B.alt v i j hij hb hv) B.v₀
    (fun i => by rw [← B.mem i]; exact hE _ ▸ LinearMap.mem_range_self _ _) t ht
  rw [B.one] at h0
  have := subsingleton_of_zero_eq_one h0.symm
  exact isUnit_of_subsingleton _

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ : Type} [CommRing Λ]

theorem contract_map {H N : Type} [Group H] [Group N] (φ : H →* N) {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 1) → H) :
    Fin.contractNth j (· * ·) (fun i => φ (g i)) = fun k => φ (Fin.contractNth j (· * ·) g k) := by
  funext k; simp only [Fin.contractNth]; split_ifs <;> simp [map_mul]

theorem d_pull {H N M : Type} [Group H] [Group N] [AddCommGroup M] [Module Λ M] (φ : H →* N) {n : ℕ}
    (z : (Fin n → N) → M) (g : Fin (n + 1) → H) :
    (inhomogeneousCochains.d (Rep.trivial Λ H M) n).hom (fun h => z (fun i => φ (h i))) g =
      (inhomogeneousCochains.d (Rep.trivial Λ N M) n).hom z (fun i => φ (g i)) := by
  simp only [inhomogeneousCochains.d_hom_apply, contract_map]
  simp

theorem pull {H N M : Type} [Group H] [Group N] [AddCommGroup M] [Module Λ M] (φ : H →* N) (n : ℕ)
    (z : (Fin n → N) → M) :
    (IsCoc (Rep.trivial Λ N M) n z → IsCoc (Rep.trivial Λ H M) n (fun h => z (fun i => φ (h i)))) ∧
    (IsCob (Rep.trivial Λ N M) n z → IsCob (Rep.trivial Λ H M) n (fun h => z (fun i => φ (h i)))) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · unfold IsCoc at hz ⊢
    funext g
    rw [d_pull, hz]; rfl
  · cases n with
    | zero => unfold IsCob at hz ⊢; subst hz; rfl
    | succ n =>
      obtain ⟨w, hw⟩ := hz
      refine ⟨fun h => w (fun i => φ (h i)), ?_⟩
      funext g
      rw [d_pull, hw]

variable {V Γ Q : Type} [AddCommGroup V] [Module Λ V] [Group Γ] [Group Q] {b : ℕ}

theorem hp_ker (π : Γ →* Q) {n : ℕ} (γ : Fin n → π.ker) (k : ℕ) :
    π (headProd (fun i => (γ i).1) k) = 1 := by
  rw [hp_map]
  have : (fun i => π (γ i).1) = fun _ => (1 : Q) := funext fun i => (γ i).2
  rw [this]; unfold headProd; simp

def omegaCocycle (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V) (n : ℕ) (γ : Fin n → Γ) : ⋀[Λ]^n V :=
  divMul B.σ B.s n (fun j => B.ρ (π (headProd γ j)) (x (γ j)))

theorem omegaCocycle_ker (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V) {n : ℕ} (γ : Fin n → π.ker) :
    omegaCocycle B π x n (fun i => (γ i).1) = divMul B.σ B.s n (fun j => x (γ j).1) := by
  unfold omegaCocycle; congr 1; funext j; rw [hp_ker, map_one]; rfl

theorem isCoc_comp_omegaCocycle_ker (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V) (hx : ∀ g h, x (g * h) = x g + B.ρ (π g) (x h))
    {M : Type} [AddCommGroup M] [Module Λ M] {n : ℕ} (f : ⋀[Λ]^n V →ₗ[Λ] M) :
    IsCoc (Rep.trivial Λ π.ker M) n (fun γ => f (omegaCocycle B π x n (fun i => (γ i).1))) := by
  have hx' : ∀ g h : π.ker, x (g * h).1 = x g.1 + Representation.trivial Λ π.ker V g (x h.1) := by
    intro g h
    rw [Subgroup.coe_mul, hx, (MonoidHom.mem_ker.1 g.2), map_one]; rfl
  have := isCocycle_multilinear_translates (Rep.trivial Λ π.ker M) (Representation.trivial Λ π.ker V) (fun g => x g.1) hx'
    (f.compMultilinearMap (divMul B.σ B.s n)) (fun g v => by simp)
  convert this using 1
  funext γ
  rw [omegaCocycle_ker]; simp

theorem alt_ker (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V) {M : Type} [AddCommGroup M] [Module Λ M]
    {n r : ℕ} (f : ⋀[Λ]^n V →ₗ[Λ] M) (e : Multiplicative (Fin r → ℤ) ≃* π.ker) (v : Fin n → Fin r → ℤ) :
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      f (omegaCocycle B π x n (fun i => (e (Multiplicative.ofAdd (v (σ i)))).1)) =
      f (exteriorPower.ιMulti Λ n (fun j => x (e (Multiplicative.ofAdd (v j))).1)) := by
  simp only [omegaCocycle_ker B π x (fun i => e (Multiplicative.ofAdd (v _)))]
  simp only [← map_zsmul, ← map_sum]
  exact congrArg f (sum_sign_smul_divMul_eq_iotaMulti B.s B.orth B.four B.six (fun j => x (e (Multiplicative.ofAdd (v j))).1))

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]

theorem int_vec {r : ℕ} (a : Fin r → ℤ) : a = ∑ i, a i • Pi.single i (1 : ℤ) := by
  ext m; simp [Finset.sum_apply, Pi.single_apply]

section psi
variable {M : Type} [AddCommGroup M] [Module Λ M] {n r : ℕ} (Bs : Module.Basis (Fin r) Λ V)
  (ψ : (Fin r → ℤ) [⋀^Fin n]→ₗ[ℤ] M)

def psiMul : MultilinearMap Λ (fun _ : Fin n => V) M :=
  ∑ w : Fin n → Fin r, ((MultilinearMap.mkPiAlgebra Λ (Fin n) Λ).compLinearMap
    (fun j => Bs.coord (w j))).smulRight (ψ (fun j => Pi.single (w j) 1))

theorem psiMul_apply (u : Fin n → V) :
    psiMul Bs ψ u = ∑ w : Fin n → Fin r, (∏ k, Bs.coord (w k) (u k)) • ψ (fun j => Pi.single (w j) 1) := by
  simp [psiMul]

theorem psiMul_alt (h2 : IsUnit (2 : Λ)) (u : Fin n → V) (i j : Fin n) (hu : u i = u j) (hij : i ≠ j) :
    psiMul Bs ψ u = 0 := by
  rw [psiMul_apply]
  set t : (Fin n → Fin r) → M := fun w => (∏ k, Bs.coord (w k) (u k)) • ψ (fun j => Pi.single (w j) 1) with ht
  have hu' : ∀ k, u (Equiv.swap i j k) = u k := by
    intro k
    rcases eq_or_ne k i with rfl | h1
    · simp [hu]
    rcases eq_or_ne k j with rfl | h3
    · simp [hu]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h3]
  have key : ∀ w : Fin n → Fin r, t (w ∘ Equiv.swap i j) = - t w := by
    intro w
    simp only [ht, Function.comp_apply]
    have e1 : (∏ k, Bs.coord (w (Equiv.swap i j k)) (u k)) = ∏ k, Bs.coord (w k) (u k) := by
      rw [← Equiv.prod_comp (Equiv.swap i j) (fun k => Bs.coord (w k) (u k))]
      exact Finset.prod_congr rfl fun k _ => by rw [hu']
    have e2 : ψ (fun k => Pi.single (w (Equiv.swap i j k)) (1 : ℤ)) = - ψ (fun k => Pi.single (w k) 1) :=
      ψ.map_swap (fun k => Pi.single (w k) 1) hij
    rw [e1, e2, smul_neg]
  have hS : ∑ w, t w = - ∑ w, t w := by
    rw [← Finset.sum_neg_distrib]
    rw [Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (Fin r))) (fun w => t w)
      (fun w => - t w) (fun w => ?_)]
    rw [← key]
    congr 1; funext k; simp [Equiv.arrowCongr_apply]
  have h2S : (2 : Λ) • ∑ w, t w = 0 := by
    rw [two_smul]; nth_rewrite 2 [hS]; rw [add_neg_cancel]
  exact (h2.smul_left_cancel).1 (h2S.trans (smul_zero _).symm)

def psiAlt (h2 : IsUnit (2 : Λ)) : V [⋀^Fin n]→ₗ[Λ] M :=
  { psiMul Bs ψ with map_eq_zero_of_eq' := fun u i j hu hij => psiMul_alt Bs ψ h2 u i j hu hij }

theorem psiAlt_apply (h2 : IsUnit (2 : Λ)) (u : Fin n → V) : psiAlt Bs ψ h2 u = psiMul Bs ψ u := rfl

theorem psiMul_lat (v : Fin n → Fin r → ℤ) :
    psiMul Bs ψ (fun j => ∑ i, ((v j i : ℤ) : Λ) • Bs i) = ψ v := by
  rw [psiMul_apply]
  have hc : ∀ (m : Fin r) (a : Fin r → ℤ), Bs.coord m (∑ i, ((a i : ℤ) : Λ) • Bs i) = (a m : Λ) := by
    intro m a
    simp [map_sum, Finsupp.single_apply]
  simp only [hc]
  conv_rhs => rw [show v = fun k => ∑ i, v k i • Pi.single i (1 : ℤ) from funext fun k => int_vec (v k)]
  rw [show ψ (fun k => ∑ i, v k i • Pi.single i (1 : ℤ)) =
      ∑ w : Fin n → Fin r, ψ (fun k => v k (w k) • Pi.single (w k) (1 : ℤ)) from
    ψ.toMultilinearMap.map_sum (fun k i => v k i • Pi.single i (1 : ℤ))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show ψ (fun k => v k (w k) • Pi.single (w k) (1 : ℤ)) =
      (∏ k, v k (w k)) • ψ (fun k => Pi.single (w k) (1 : ℤ)) from
    ψ.toMultilinearMap.map_smul_univ _ _]
  rw [← Int.cast_prod, Int.cast_smul_eq_zsmul]

end psi

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V Γ Q : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group Γ] [Group Q] {b : ℕ}

theorem lat_sum (ρ : Representation Λ Q V) (π : Γ →* Q) (x : Γ → V) (hx : ∀ g h, x (g * h) = x g + ρ (π g) (x h))
    {r : ℕ} (e : Multiplicative (Fin r → ℤ) ≃* π.ker) (Bs : Module.Basis (Fin r) Λ V)
    (hB : ∀ i, Bs i = x (e (Multiplicative.ofAdd (Pi.single i 1)))) (a : Fin r → ℤ) :
    x (e (Multiplicative.ofAdd a)).1 = ∑ i, ((a i : ℤ) : Λ) • Bs i := by
  have x1 : x 1 = 0 := by simpa using hx 1 1
  let Lh : (Fin r → ℤ) →+ V :=
    { toFun := fun a => x (e (Multiplicative.ofAdd a)).1
      map_zero' := by simp [x1]
      map_add' := fun a c => by
        rw [ofAdd_add, map_mul, Subgroup.coe_mul, hx, MonoidHom.mem_ker.1 (e _).2, map_one]; rfl }
  have : Lh a = ∑ i, a i • Lh (Pi.single i 1) := by
    conv_lhs => rw [int_vec a]
    rw [map_sum]; simp only [map_zsmul]
  show Lh a = _
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, hB]; rfl

variable (h1 : FreeAbelianAlternatingCohomology) (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V)
  (hx : ∀ g h, x (g * h) = x g + B.ρ (π g) (x h)) (hL : IsLatticeSubgroup Λ π.ker x)
include h1 hx hL

theorem lerayA {M : Type} [AddCommGroup M] [Module Λ M] (n : ℕ) (f : ⋀[Λ]^n V →ₗ[Λ] M)
    (hf : IsCob (Rep.trivial Λ π.ker M) n (fun γ => f (omegaCocycle B π x n (fun i => (γ i).1)))) : f = 0 := by
  obtain ⟨r, e, Bs, hB⟩ := hL
  have hc := (pull (Λ := Λ) e.toMonoidHom n _).1 (isCoc_comp_omegaCocycle_ker B π x hx f)
  have hb := (pull (Λ := Λ) e.toMonoidHom n _).2 hf
  obtain ⟨-, hiff⟩ := h1 Λ M r n _ hc
  have hz := hiff.1 hb
  have key : ∀ w : Fin n → Fin r, f (exteriorPower.ιMulti Λ n (fun j => Bs (w j))) = 0 := by
    intro w
    have := hz (fun j => Pi.single (w j) 1)
    simp only [MulEquiv.coe_toMonoidHom] at this
    have h := alt_ker B π x f e (fun j => Pi.single (w j) 1)
    rw [h] at this
    simpa only [← hB] using this
  apply exteriorPower.linearMap_ext
  exact Bs.ext_alternating fun w _ => by simpa using key w

theorem lerayB {M : Type} [AddCommGroup M] [Module Λ M] (n : ℕ) (z : (Fin n → π.ker) → M)
    (hz : IsCoc (Rep.trivial Λ π.ker M) n z) : ∃ f : ⋀[Λ]^n V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) n (z - fun γ => f (omegaCocycle B π x n (fun i => (γ i).1))) := by
  obtain ⟨r, e, Bs, hB⟩ := hL
  have h2 : IsUnit (2 : Λ) := isUnit_of_mul_isUnit_left (show IsUnit ((2 : Λ) * 3) by norm_num; exact B.six)
  have hc := (pull (Λ := Λ) e.toMonoidHom n z).1 hz
  obtain ⟨⟨ψ, hψ⟩, -⟩ := h1 Λ M r n _ hc
  refine ⟨exteriorPower.alternatingMapLinearEquiv (psiAlt Bs ψ h2), ?_⟩
  have hD : IsCoc (Rep.trivial Λ π.ker M) n
      (z - fun γ => exteriorPower.alternatingMapLinearEquiv (psiAlt Bs ψ h2) (omegaCocycle B π x n (fun i => (γ i).1))) := by
    have h3 := isCoc_comp_omegaCocycle_ker B π x hx (exteriorPower.alternatingMapLinearEquiv (psiAlt Bs ψ h2))
    unfold IsCoc at hz h3 ⊢
    rw [map_sub, hz, h3, sub_zero]
  have hc2 := (pull (Λ := Λ) e.toMonoidHom n _).1 hD
  obtain ⟨-, hiff⟩ := h1 Λ M r n _ hc2
  have hb := hiff.2 (fun v => by
    simp only [MulEquiv.coe_toMonoidHom, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [alt_ker B π x _ e, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, psiAlt_apply]
    have hv := hψ v
    simp only [MulEquiv.coe_toMonoidHom] at hv
    rw [← hv]
    simp only [lat_sum B.ρ π x hx e Bs hB, psiMul_lat, sub_self])
  have := (pull (Λ := Λ) e.symm.toMonoidHom n _).2 hb
  convert this using 1
  funext γ; simp

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArithmeticGroupCohomology.InitialProductCocycle

variable {Λ V Q : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group Q] {b : ℕ}

theorem chRep_apply (ψ : Q →* Λˣ) (g : Q) (a : Λ) : (chRep ψ).ρ g a = (ψ g : Λ) * a := rfl

theorem xi_inv (B : Blocks Λ V Q b) (g : Q) : (B.ξ g⁻¹ : Λ) * B.ξ g = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

theorem linHom_phi (B : Blocks Λ V Q b) (χ : Q →* Λˣ) (g : Q) (c : Λ) (w : ⋀[Λ]^b V) :
    (Representation.linHom (extRep B.ρ b) (chRep (χ * B.ξ)).ρ g (c • bigPhi B)) w =
      (χ g : Λ) * c * bigPhi B w := by
  show ((χ * B.ξ) g : Λ) * (c * bigPhi B (extRep B.ρ b g⁻¹ w)) = _
  rw [bigPhi_map, MonoidHom.mul_apply, Units.val_mul]
  linear_combination (χ g * c * bigPhi B w) * xi_inv B g

theorem linHom_ev (B : Blocks Λ V Q b) (χ : Q →* Λˣ) (g : Q) (F : ⋀[Λ]^b V →ₗ[Λ] Λ) :
    (Representation.linHom (extRep B.ρ b) (chRep (χ * B.ξ)).ρ g F) (exteriorPower.ιMulti Λ b B.v₀) =
      (χ g : Λ) * F (exteriorPower.ιMulti Λ b B.v₀) := by
  show ((χ * B.ξ) g : Λ) * F (extRep B.ρ b g⁻¹ (exteriorPower.ιMulti Λ b B.v₀)) = _
  rw [ev_eig, MonoidHom.mul_apply, Units.val_mul]
  linear_combination (χ g * F (exteriorPower.ιMulti Λ b B.v₀)) * xi_inv B g

theorem d_map {G : Type} [Group G] (A A' : Rep.{0} Λ G) (L : A.V →ₗ[Λ] A'.V)
    (hL : ∀ g a, L (A.ρ g a) = A'.ρ g (L a)) {n : ℕ} (f : (Fin n → G) → A.V) (g : Fin (n + 1) → G) :
    L ((inhomogeneousCochains.d A n).hom f g) = (inhomogeneousCochains.d A' n).hom (fun h => L (f h)) g := by
  simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul, hL]

abbrev homRep (B : Blocks Λ V Q b) (χ : Q →* Λˣ) : Rep.{0} Λ Q :=
  Rep.of (Representation.linHom (extRep B.ρ b) (chRep (χ * B.ξ)).ρ)

def smulBlockForm (B : Blocks Λ V Q b) (χ : Q →* Λˣ) : (chRep χ).V →ₗ[Λ] (homRep B χ).V where
  toFun c := (show Λ from c) • (bigPhi B : ⋀[Λ]^b V →ₗ[Λ] Λ)
  map_add' a c := add_smul (show Λ from a) (show Λ from c) (bigPhi B)
  map_smul' a c := mul_smul a (show Λ from c) (bigPhi B)

theorem smulBlockForm_equivariant (B : Blocks Λ V Q b) (χ : Q →* Λˣ) (g : Q) (c : (chRep χ).V) :
    smulBlockForm B χ ((chRep χ).ρ g c) = (homRep B χ).ρ g (smulBlockForm B χ c) := by
  apply LinearMap.ext; intro w
  exact (linHom_phi B χ g c w).symm

def evalL (B : Blocks Λ V Q b) (χ : Q →* Λˣ) : (homRep B χ).V →ₗ[Λ] (chRep χ).V where
  toFun F := F (exteriorPower.ιMulti Λ b B.v₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalL_equivariant (B : Blocks Λ V Q b) (χ : Q →* Λˣ) (g : Q) (F : (homRep B χ).V) :
    evalL B χ ((homRep B χ).ρ g F) = (chRep χ).ρ g (evalL B χ F) :=
  linHom_ev B χ g F

theorem isCoc_homRep_phiL (B : Blocks Λ V Q b) (χ : Q →* Λˣ) {q : ℕ} (z : (Fin q → Q) → Λ)
    (hz : IsCoc (chRep χ) q z) : IsCoc (homRep B χ) q (fun h => smulBlockForm B χ (z h)) := by
  unfold IsCoc at hz ⊢
  funext g
  rw [← d_map _ _ (smulBlockForm B χ) (smulBlockForm_equivariant B χ) z g, congrFun hz g]
  exact map_zero _

theorem cob_back (B : Blocks Λ V Q b) (χ : Q →* Λˣ) {q : ℕ} (z : (Fin q → Q) → Λ)
    (h : IsCob (homRep B χ) q (fun g => smulBlockForm B χ (z g))) : IsCob (chRep χ) q z := by
  have hu : IsUnit (bigPhi B (exteriorPower.ιMulti Λ b B.v₀)) := by rw [bigPhi_v0]; exact isUnit_fibFact_blocks B
  set u := bigPhi B (exteriorPower.ιMulti Λ b B.v₀) with hu_def
  have hev : ∀ c : Λ, evalL B χ (smulBlockForm B χ c) = c * u := fun c => rfl
  cases q with
  | zero =>
    unfold IsCob at h ⊢
    funext g
    have h3 : evalL B χ (smulBlockForm B χ (z g)) = 0 := by
      rw [show smulBlockForm B χ (z g) = 0 from congrFun h g]; exact map_zero _
    rw [hev] at h3
    exact (hu.mul_left_eq_zero).1 h3
  | succ n =>
    obtain ⟨G, hG⟩ := h
    let L' : (homRep B χ).V →ₗ[Λ] (chRep χ).V := Ring.inverse u • evalL B χ
    have hL' : ∀ g F, L' ((homRep B χ).ρ g F) = (chRep χ).ρ g (L' F) := by
      intro g F
      show Ring.inverse u • evalL B χ ((homRep B χ).ρ g F) = (chRep χ).ρ g (Ring.inverse u • evalL B χ F)
      rw [evalL_equivariant, map_smul]
    refine ⟨fun h => L' (G h), ?_⟩
    funext g
    rw [← d_map _ _ L' hL' G g, congrFun hG g]
    show Ring.inverse u * (z g * u) = z g
    rw [mul_comm, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem cob_res {Γ : Type} [Group Γ] (π : Γ →* Q) (ψ : Q →* Λˣ) (n : ℕ) (f : (Fin n → Γ) → Λ)
    (h : IsCob (chRep (ψ.comp π)) n f) : IsCob (Rep.res π (chRep ψ)) n f := by
  cases n with
  | zero => exact h
  | succ n => obtain ⟨g, hg⟩ := h; exact ⟨g, hg⟩

end ArithmeticGroupCohomology.InitialProductCocycle
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem grpInj (h1 : FreeAbelianAlternatingCohomology) (h2 : LerayH) : GrpInj := by
  intro Λ V Γ Q _ _ _ _ _ b q B π x χ z hπ hx hL hz cupProductCompat
  obtain ⟨r, e, Bs, hB⟩ := id hL
  have : Module.Free Λ V := Module.Free.of_basis Bs
  have hu := InitialProductCocycle.isUnit_fibFact_blocks B
  apply InitialProductCocycle.cob_back B χ z
  refine h2 Λ Γ Q π (fun n => Rep.of (InitialProductCocycle.extRep B.ρ n)) (fun n => InitialProductCocycle.omegaCocycle B π x n) hπ
    (fun n => inferInstance) (fun n => ?_)
    (fun M _ _ n => ⟨InitialProductCocycle.lerayA h1 B π x hx hL n, InitialProductCocycle.lerayB h1 B π x hx hL n⟩)
    (chRep (χ * B.ξ)) b q (fun g => InitialProductCocycle.smulBlockForm B χ (z g)) (InitialProductCocycle.isCoc_homRep_phiL B χ z hz) ?_
  · exact InitialProductCocycle.isCocycle_multilinear_translates (Rep.res π (Rep.of (InitialProductCocycle.extRep B.ρ n))) (B.ρ.comp π) x hx
      (InitialProductCocycle.divMul B.σ B.s n) (fun g v => InitialProductCocycle.divMul_eqv B n (π g) v)
  · apply InitialProductCocycle.cob_res π (χ * B.ξ)
    have E : ∀ f f' : (Fin (b + q) → Γ) → (chRep ((χ * B.ξ).comp π)).V, f = f' →
        IsCob (chRep ((χ * B.ξ).comp π)) (b + q) f' → IsCob (chRep ((χ * B.ξ).comp π)) (b + q) f :=
      fun f f' h hh => h ▸ hh
    refine E _ _ (funext fun γ => ?_) cupProductCompat
    have e1 := InitialProductCocycle.linHom_phi B χ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i)))
      (InitialProductCocycle.omegaCocycle B π x b fun j => γ (Fin.castAdd q j))
    refine e1.trans ?_
    have hφ : (fun j : Fin b => B.ρ (π (headProd (fun i : Fin b => γ (Fin.castAdd q i)) (j : ℕ)))
        (x (γ (Fin.castAdd q j)))) =
        fun j : Fin b => B.ρ (π (headProd γ (j : ℕ))) (x (γ (Fin.castAdd q j))) :=
      funext fun j => by rw [InitialProductCocycle.hp_castAdd γ j j.2.le]
    unfold InitialProductCocycle.omegaCocycle
    rw [InitialProductCocycle.bigPhi_divMul B hu, hφ]
    exact mul_comm (G := Λ) _ _

end ArithmeticGroupCohomology

end
end
