import Gln.GaussianModel.AllRanks.Families.PolytopeSlices
import Gln.GaussianModel.AllRanks.Toric.McMullenValuation

noncomputable section

namespace Grand

open Finset Toric

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {D D' Δ : Val E → ℝ}

namespace Chow

theorem chernCharacter_eq_sum {n : ℕ} (z : of D ^ n = 0) : ch D = ∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • of D ^ k :=
  finsum_eq_sum_of_support_subset _ fun k h => by_contra fun c => h (by simp [pow_eq_zero_of_le (by simpa using c) z])

theorem chernCharacter_congr (h : of D = of D') : ch D = ch D' := by rw [ch, h, ch]

@[simp] theorem chernCharacter_zero : ch (0 : Val E → ℝ) = 1 := by simp [chernCharacter_eq_sum (n := 1) (D := (0 : Val E → ℝ)) (by simp)]

theorem chernCharacter_add (a : IsToric D) (b : IsToric D') : ch (D + D') = ch D * ch D' := by
  let _ : Module ℚ (Chow E) := .compHom _ (Rat.castHom ℝ)
  have e (D : Val E → ℝ) : ch D = IsNilpotent.exp (of D) := (isNilpotent D).elim fun n z => by
    rw [chernCharacter_eq_sum z, IsNilpotent.exp_eq_sum z]
    exact sum_congr rfl fun k _ => inv_natCast_smul_eq ..
  rw [e, e, e, of_add a b, IsNilpotent.exp_add_of_commute (.all ..) (isNilpotent _) (isNilpotent _)]

theorem chernCharacter_sum {ι : Type*} {s : Finset ι} {D : ι → Val E → ℝ} (a : ∀ i, IsToric (D i)) : ch (∑ i ∈ s, D i) = ∏ i ∈ s, ch (D i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [sum_cons, prod_cons, chernCharacter_add (a i) (.sum fun i _ => a i), ih]

theorem chernChar_neg_mul (a : IsToric D) : ch (-D) * ch D = 1 := by simp [← chernCharacter_add a.neg a]

theorem dvd_chernCharacter_sub (D D' : Val E → ℝ) : of D - of D' ∣ ch D - ch D' := by
  obtain ⟨m, a⟩ := isNilpotent D
  obtain ⟨n, b⟩ := isNilpotent D'
  rw [chernCharacter_eq_sum (pow_eq_zero_of_le (le_max_left m n) a), chernCharacter_eq_sum (pow_eq_zero_of_le (le_max_right m n) b), ← sum_sub_distrib]
  exact dvd_sum fun k _ => by rw [← smul_sub, Algebra.smul_def]; exact (sub_dvd_pow_sub_pow ..).mul_left _

theorem chernChar_sup_add_inf (a : IsToric D) (b : IsToric D') : ch (D ⊔ D') + ch (D ⊓ D') = ch D + ch D' := by
  have z := mul_dvd_mul (dvd_chernCharacter_sub D (D ⊓ D')) (dvd_chernCharacter_sub D' (D ⊓ D'))
  rw [← of_sub a (a.inf b), ← of_sub b (a.inf b), of_mul_of_eq_zero fun G => by simp [sub_eq_zero, le_total], zero_dvd_iff] at z
  have e : ch (D ⊓ D') * ch (D ⊔ D') = ch D * ch D' := by rw [← chernCharacter_add (a.inf b) (a.sup b), inf_add_sup, chernCharacter_add a b]
  linear_combination ch (-(D ⊓ D')) * (e + z) - (ch (D ⊔ D') + ch (D ⊓ D') - ch D - ch D') * chernChar_neg_mul (a.inf b)

theorem map_chernCharacter (f : E →+ E') (a : IsToric D) : map f (ch D) = ch fun G : Val E' => D (G.comp f) := (isNilpotent D).elim fun n z => by
  rw [chernCharacter_eq_sum z, chernCharacter_eq_sum (n := n) (by rw [← map_of f a, ← map_pow, z, map_zero])]
  simp [map_of f a]

theorem chernCharacter_seg (φ : E) : ch (seg φ) = 1 + fibre φ := (chernCharacter_eq_sum (of_posPart_sq φ)).trans (by simp [sum_range_succ, fibre])

theorem chernCharacter_ext {χ χ' : Chow E →ₗ[ℝ] ℝ} (a : IsToric Δ) (h : ∀ P, IsPolytope P → χ (ch (Δ + P)) = χ' (ch (Δ + P))) : χ = χ' := by
  let I (z : Chow E) := ∀ P, IsPolytope P → (χ - χ') (z * ch P) = 0
  have step {z Q} (q : IsPolytope Q) (i : I z) : I (of Q * z) := fun P p => by
    obtain ⟨n, e⟩ := isNilpotent Q
    have : ∑ k ∈ range (n + 2), Polynomial.monomial k ((k.factorial : ℝ)⁻¹ * (χ - χ') (of Q ^ k * z * ch P)) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective fun t : ℕ => by
        have := i _ ((q.natCast_smul t).add p)
        rw [chernCharacter_add (q.natCast_smul t).toric p.toric, chernCharacter_eq_sum (n := n + 2) (by simp [of_natCast_smul q.toric, smul_pow, pow_add, e])] at this
        refine Eq.trans ?_ this
        simp only [Polynomial.eval_finsetSum, sum_mul, mul_sum, map_sum, of_natCast_smul q.toric, smul_pow, smul_mul_assoc, mul_smul_comm, map_smul,
          Polynomial.eval_monomial, smul_eq_mul]
        exact sum_congr rfl fun k _ => by ring_nf
    simpa [Polynomial.coeff_monomial] using congrArg (Polynomial.coeff · 1) this
  have all (z : Chow E) : I (z * ch Δ) := by
    induction z using induction with
    | add x y a b => exact fun P p => by rw [add_mul, add_mul, map_add, a P p, b P p, add_zero]
    | prod c k Q q =>
      have := prod_induction (s := univ) (fun i => of (Q i)) (fun x => ∀ z, I z → I (x * z)) (fun x y a b z i => mul_assoc x y z ▸ a _ (b z i))
        (by simp) (fun i _ _ => step (q i)) (ch Δ) fun P p => by simp [← chernCharacter_add a p.toric, h P p]
      exact fun P p => by rw [smul_mul_assoc, smul_mul_assoc, map_smul, this P p, smul_zero]
  exact LinearMap.ext fun z => by simpa [mul_assoc, chernChar_neg_mul a, sub_eq_zero] using all (z * ch (-Δ)) 0 .zero

end Chow

namespace ParametrisedFamilies

open Chow

variable [Module ℚ E] {σ : Type} [Fintype σ] (χ : Chow E →ₗ[ℝ] ℝ) {Λ : Val (E × (σ → ℤ)) → ℝ}

theorem torusChi_chernCharacter (p : IsPolytope Λ) : torusChi (σ → ℤ) χ (ch Λ) = ∑ᶠ m ∈ shadow Λ, χ (ch (slice Λ m)) := by
  refine Classical.epsilon_spec (p := fun χ' : Chow (E × (σ → ℤ)) →ₗ[ℝ] ℝ => ∀ Λ, IsPolytope Λ → χ' (ch Λ) = ∑ᶠ m ∈ shadow Λ, χ (ch (slice Λ m)))
    ?_ Λ p
  let f (Λ : Val (E × (σ → ℤ)) → ℝ) := onSlice 0 (fun P => χ (ch P)) Λ
  have fin (Λ) : (f Λ).HasFiniteSupport := (finite_shadow Λ).subset fun m h => by_contra fun n => h (onSlice_of_notMem n)
  have cut {P Q} (p : IsPolytope P) (q : IsPolytope Q) (r : IsPolytope (P ⊓ Q)) : ∑ᶠ m, f (P ⊔ Q) m + ∑ᶠ m, f (P ⊓ Q) m = ∑ᶠ m, f P m + ∑ᶠ m, f Q m := by
    rw [← finsum_add_distrib (fin _) (fin _), ← finsum_add_distrib (fin _) (fin _)]
    exact finsum_congr (onSlice_rel (fun a b s i : ℝ => s + i = a + b) (by simp [add_comm])
      (fun _ _ p q _ => by rw [← map_add, chernChar_sup_add_inf p.toric q.toric, map_add]) p q r)
  have v : IsValuation fun Λ => ∑ᶠ m, f Λ m := by
    refine ⟨fun {P} u p => (finsum_comp_equiv (Equiv.addRight u.2)).symm.trans (finsum_congr fun m => ?_), fun {Δ P Q} d p q => ?_⟩
    · change onSlice _ _ (fun G => P G + G u) (m + u.2) = onSlice _ _ P m
      by_cases h : m ∈ shadow P <;> simp only [onSlice, mem_shadow_add_unit, h, ite_true, ite_false]
      rw [(slice_add_unit p u h).2, chernCharacter_congr (of_add_unit (isPolytope_slice p h).toric _)]
    · have e : (Δ + P ⊔ Q + P) ⊓ (Δ + P ⊔ Q + Q) = Δ + P + Q := by rw [← add_inf, add_assoc, add_comm (P ⊔ Q), inf_add_sup, add_assoc]
      simpa only [e, ← add_sup] using cut ((d.add (p.sup q)).add p) ((d.add (p.sup q)).add q) (e ▸ (d.add p).add q)
  refine v.exists_euler.imp fun χ' h Λ p => (isNilpotent Λ).elim fun n z => ?_
  classical
  simpa [chernCharacter_eq_sum z, f, onSlice, finsum_eq_if, div_eq_inv_mul] using (h Λ p n z).symm

variable [DecidableEq σ]

def cube (u : σ → E) (a b : σ → ℤ) (G : Val (E × (σ → ℤ))) : ℝ := ∑ j, max (G (a j • (-u j, Pi.single j 1))) (G (b j • (-u j, Pi.single j 1)))

omit [Module ℚ E] in
@[fun_prop] theorem isPolytope_cube (u : σ → E) (a b : σ → ℤ) : IsPolytope (cube u a b) :=
  .fun_sum fun _ _ => (isPolytope_unit _).max (isPolytope_unit _)

theorem val_eq_sum (w : Val (σ → ℤ)) (m : σ → ℤ) : w m = ∑ j, m j * w (Pi.single j 1) := by
  simp only [← zsmul_eq_mul, ← map_zsmul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]

omit [Module ℚ E] in
theorem cube_coprod (u : σ → E) (a b : σ → ℤ) (G : Val E) (w : Val (σ → ℤ)) :
    cube u a b (G.coprod w) = ∑ j, max (a j * (w (Pi.single j 1) - G (u j))) (b j * (w (Pi.single j 1) - G (u j))) := by
  simp only [cube, map_zsmul]; simp [neg_add_eq_sub]

theorem slice_cube (d : IsPolytope D) (u : σ → E) {a b m : σ → ℤ} (h : m ∈ Icc a b) :
    m ∈ shadow (left _ D + cube u a b) ∧ slice (left _ D + cube u a b) m = fun G => D G - G (∑ j, m j • u j) := by
  refine slice_eq (by fun_prop) (fun G w => ?_) fun G => ⟨G.comp (Fintype.linearCombination ℤ u).toAddMonoidHom, ?_⟩
  · rw [Pi.add_apply, left_coprod, cube_coprod, val_eq_sum, sub_add_eq_add_sub, add_sub_assoc, map_sum, ← sum_sub_distrib]
    gcongr with j
    rw [map_zsmul, zsmul_eq_mul, ← mul_sub]
    rcases le_total 0 (w (Pi.single j 1) - G (u j)) with c | c
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (Int.cast_le.2 ((mem_Icc.1 h).2 j)) c)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (Int.cast_le.2 ((mem_Icc.1 h).1 j)) c)
  · simp [cube_coprod]; simp [Fintype.linearCombination_apply]

theorem shadow_cube (d : IsPolytope D) (u : σ → E) {a b : σ → ℤ} (l : a ≤ b) : shadow (left _ D + cube u a b) = Icc a b := by
  refine Set.ext fun m => ⟨fun h => ?_, fun h => (slice_cube d u h).1⟩
  let w (j : σ) : Val (σ → ℤ) := (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom _ j)
  have key (j) (c : ℝ) : c * m j ≤ max (a j * c) (b j * c) := by
    have := h (c • w j)
    rw [Pi.add_apply, left_coprod, cube_coprod, Fintype.sum_eq_single j fun i n => by simp [w, n.symm]] at this
    simpa [w, d.toric.map_zero] using this
  exact mem_Icc.2 ⟨fun j => by have := key j (-1); simp at this; grind [l j], fun j => by have := key j 1; simp at this; grind [l j]⟩

theorem torusChi_cube (d : IsPolytope D) (u : σ → E) {a b : σ → ℤ} (l : a ≤ b) : torusChi _ χ (ch (left _ D + cube u a b)) = #(Icc a b) * χ (ch D) := by
  rw [torusChi_chernCharacter χ (by fun_prop), shadow_cube d u l, finsum_mem_coe_finset,
    sum_congr rfl fun m h => by rw [(slice_cube d u h).2, chernCharacter_congr (of_sub_unit d.toric _)], sum_const, nsmul_eq_mul]

theorem torusChi_fibre (u : σ → E) (z : Chow E) :
    torusChi (σ → ℤ) χ ((∏ j, fibre ((-u j, Pi.single j 1) : E × (σ → ℤ))) * Chow.map (.inl E (σ → ℤ)) z) = χ z := by
  let τ (j : σ) : E × (σ → ℤ) := (-u j, Pi.single j 1)
  suffices torusChi (σ → ℤ) χ ∘ₗ .mulLeft ℝ (∏ j, fibre (τ j)) ∘ₗ (Chow.map (.inl E (σ → ℤ))).toLinearMap = χ from by
    simpa using LinearMap.congr_fun this z
  refine chernCharacter_ext .zero fun P p => ?_
  have key (T : Finset σ) : torusChi (σ → ℤ) χ ((∏ j ∈ T, ch (seg (τ j))) * ch (left _ P)) = 2 ^ #T * χ (ch P) := by
    let b (j : σ) : ℤ := if j ∈ T then 1 else 0
    have e : ∑ j ∈ T, seg (τ j) = cube u 0 b := funext fun G => by
      rw [Finset.sum_apply, ← sum_ite_mem_eq T, cube]
      exact sum_congr rfl fun j _ => by simp only [map_zsmul, seg, b]; split_ifs <;> simp [max_comm, τ]
    rw [← chernCharacter_sum fun _ => isToric_seg _, e, mul_comm, ← chernCharacter_add (isToric_left p.toric) (isPolytope_cube ..).toric,
      torusChi_cube χ p u fun j => by dsimp [b]; split_ifs <;> simp, Pi.card_Icc, Nat.cast_prod, ← prod_const, ← prod_ite_mem_eq T]
    exact congrArg (· * _) (prod_congr rfl fun j _ => by dsimp [b]; split_ifs <;> simp)
  have one := prod_sub (fun _ : σ => (2 : ℝ)) 1 univ
  rw [zero_add, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_chernCharacter _ p.toric, LinearMap.mulLeft_apply,
    prod_congr rfl fun j _ => eq_sub_of_add_eq' (chernCharacter_seg (τ j)).symm, prod_sub, sum_mul, map_sum]
  refine Eq.trans ?_ ((congrArg (· * χ (ch P)) one.symm).trans (by norm_num))
  refine .trans (sum_congr rfl fun T _ => ?_) (sum_mul ..).symm
  unfold left at key
  rcases (#T).even_or_odd with e | e <;> simp [e.neg_one_pow, key]

end ParametrisedFamilies

end Grand
