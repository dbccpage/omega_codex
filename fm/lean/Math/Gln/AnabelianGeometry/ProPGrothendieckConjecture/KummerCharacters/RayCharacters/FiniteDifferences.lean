import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Module Finset
theorem pow_dvd_sub_one_pow_sub_prod {A : Type} [CommRing A] (p k c : ℕ) (x α β : A) (a : (p : A) ∣ α - 1) (b : (p : A) ∣ β - 1) :
    (p : A) ^ k ∣ (x - 1) ^ (p ^ k * (p ^ k * c)) - ∏ i ∈ range (p ^ k * (p ^ k * c)), (x - α * β ^ i) := by
  have q {r u v : A} : r ∣ u - v ↔ Ideal.Quotient.mk (Ideal.span {r}) u = Ideal.Quotient.mk _ v := by rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have s {u v : A} (h : (p : A) ∣ u - v) := q.1 ((pow_dvd_pow _ k.le_succ).trans (dvd_sub_pow_of_dvd_sub h k))
  have h1 := s (u := (x - 1) ^ p ^ k) (v := ∏ i ∈ range (p ^ k), (x - α * β ^ i)) (q.2 (by simp [map_prod, q.1 a, q.1 b]))
  have h2 := s b
  rw [q, pow_mul, pow_mul, map_pow, h1, map_pow, ← pow_mul]
  simp only [map_prod, map_sub, map_mul, map_pow, map_one, one_pow] at h2 ⊢
  induction p ^ k * c with
  | zero => simp
  | succ M i => simp only [pow_succ, mul_add, mul_one, prod_range_add, i, pow_add, pow_mul, h2, one_pow, one_mul]
variable {p : ℕ} [Fact p.Prime]
theorem padicInt_exists_isPrimitiveRoot_sub_one : ∃ ζ : ℤ_[p]ˣ, IsPrimitiveRoot ζ (p - 1) := by
  obtain ⟨g, e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at e
  exact ⟨_, (e ▸ IsPrimitiveRoot.orderOf g).map_of_injective (f := Units.map ((WittVector.equiv p).toMonoidHom.comp (WittVector.teichmuller p)))
    (Units.map_injective ((WittVector.equiv p).injective.comp fun _ _ h => congrArg (WittVector.coeff · 0) h))⟩
variable (p) in
def unitPowerSeqAlgebra : Subalgebra ℤ_[p] (ℕ → ℤ_[p]) := Algebra.adjoin _ (Set.range fun (v : ℤ_[p]ˣ) t => (v : ℤ_[p]) ^ t)
theorem exists_unitPowerSeqAlgebra_sub_one_pow_eq (k c m : ℕ) (u : ℤ_[p]ˣ) (h : (p : ℤ_[p]) ∣ u - 1) : ∃ μ ∈ unitPowerSeqAlgebra p, ∀ t, m ≤ t → t < m + (p - 1) * (p ^ k * (p ^ k * c)) →
    ((u : ℤ_[p]) ^ t - 1) ^ (p ^ k * (p ^ k * c)) = p ^ k * μ t := by
  obtain ⟨ζ, z⟩ := padicInt_exists_isPrimitiveRoot_sub_one (p := p)
  have g (v : ℤ_[p]ˣ) : (fun t => (v : ℤ_[p]) ^ t) ∈ unitPowerSeqAlgebra p := Algebra.subset_adjoin ⟨v, rfl⟩
  have d (e : ℕ) : (p : unitPowerSeqAlgebra p) ∣ algebraMap ℤ_[p] _ (u ^ e) - 1 := by simpa using map_dvd (algebraMap ℤ_[p] (unitPowerSeqAlgebra p)) (h.trans (sub_one_dvd_pow_sub_one _ e))
  choose D e using fun r => pow_dvd_sub_one_pow_sub_prod p k c (⟨_, g u⟩ : unitPowerSeqAlgebra p) _ _ (d (m + r)) (d (p - 1))
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨w, o⟩ : ∃ w : ℤ_[p], w * ((p - 1 : ℕ) : ℤ_[p]) = 1 := IsUnit.exists_left_inv (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_self_sub_right p1.le).2 (by simp))))
  refine ⟨w • ∑ r ∈ range (p - 1), (∑ q ∈ range (p - 1), (((ζ⁻¹ ^ (m + r) : ℤ_[p]ˣ) : ℤ_[p]) • fun t => (ζ : ℤ_[p]) ^ t) ^ q) * (D r).1,
    Subalgebra.smul_mem _ (sum_mem fun r _ => mul_mem (sum_mem fun q _ => pow_mem (Subalgebra.smul_mem _ (g ζ) _) q) (D r).2) _, fun t a b => ?_⟩
  obtain ⟨t, rfl⟩ := exists_add_of_le a
  have l := Nat.mod_lt t (show 0 < p - 1 by omega)
  have v (r) : ((ζ⁻¹ ^ (m + r) : ℤ_[p]ˣ) : ℤ_[p]) * ζ ^ (m + t) = ((ζ ^ (t % (p - 1)) / ζ ^ r : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, z.eq_orderOf, pow_mod_orderOf, inv_pow, inv_mul_eq_div, pow_add, pow_add, mul_div_mul_left_eq_div]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, v]
  rw [sum_eq_single_of_mem (t % (p - 1)) (mem_range.2 l) fun r s n => mul_eq_zero_of_left ((mul_eq_zero.1 ((geom_sum_mul _ _).trans (by
    rw [← Units.val_pow_eq_pow_val, div_pow, pow_right_comm, pow_right_comm ζ r, z.pow_eq_one]; simp))).resolve_right fun e =>
      n (z.pow_inj l (mem_range.1 s) (div_eq_one.1 (Units.val_eq_one.1 (sub_eq_zero.1 e)))).symm) _]
  have := congrArg ((Pi.evalAlgHom ℤ_[p] _ (m + t)).comp (unitPowerSeqAlgebra p).val) (e (t % (p - 1)))
  rw [map_sub, map_prod, prod_eq_zero (i := t / (p - 1)) (mem_range.2 (Nat.div_lt_of_lt_mul (by omega))) (by simp [← pow_mul, ← pow_add, add_assoc, Nat.mod_add_div])] at this
  simp only [div_self', Units.val_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_assoc w, o, one_mul]
  simpa using this
theorem exists_integral_functions_dual_to_points {X : Type} (d : ℕ) : ∀ W : Submodule ℚ_[p] (X → ℚ_[p]), (∀ f ∈ W, ∃ C, ∀ x, ‖f x‖ ≤ C) → d ≤ Module.rank ℚ_[p] W →
    ∃ (φ : Fin d → X → ℤ_[p]) (x : Fin d → X), ∀ i, (fun y => (φ i y : ℚ_[p])) ∈ W ∧ ∀ j, φ i (x j) = if i = j then 1 else 0 := by
  induction d with
  | zero => exact fun _ _ _ => ⟨nofun, nofun, nofun⟩
  | succ d i =>
    intro W b r
    obtain ⟨⟨f, m⟩, n⟩ := rank_pos_iff_exists_ne_zero.1 (lt_of_lt_of_le (by simp) r)
    obtain ⟨C, c⟩ := b f m
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    obtain ⟨e, o⟩ := pow_unbounded_of_one_lt C p1
    obtain ⟨z, ⟨x, a⟩, g⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ x, ‖f x‖ = (p : ℝ) ^ z) ⟨e, fun z ⟨x, a⟩ => (zpow_le_zpow_iff_right₀ p1).1 (by rw [← a, zpow_natCast]; exact (c x).trans o.le)⟩
      (let ⟨x, a⟩ := Function.ne_iff.1 (mt Subtype.ext n); ⟨_, x, Padic.norm_eq_zpow_neg_valuation a⟩)
    have x0 : 0 < ‖f x‖ := a ▸ zpow_pos (by positivity) _
    let F (y) : ℤ_[p] := ⟨(f x)⁻¹ * f y, by
      rw [norm_mul, norm_inv, inv_mul_le_one₀ x0]
      by_cases s : f y = 0
      · simp [s]
      · rw [a, Padic.norm_eq_zpow_neg_valuation s]; exact zpow_le_zpow_right₀ p1.le (g _ ⟨y, Padic.norm_eq_zpow_neg_valuation s⟩)⟩
    let l : W →ₗ[ℚ_[p]] ℚ_[p] := .proj x ∘ₗ W.subtype
    obtain ⟨φ, y, h⟩ := i (l.ker.map W.subtype) (fun f m => b f (Submodule.map_subtype_le _ _ m)) (by
      rw [rank_map_eq W.injective_subtype]
      have := r.trans (l.rank_range_add_rank_ker.ge.trans (add_le_add_left ((Submodule.rank_le _).trans_eq (rank_self _)) _))
      rwa [Nat.cast_succ, add_comm 1, Cardinal.add_one_le_add_one_iff] at this)
    have s (j) : φ j x = 0 := let ⟨_, u, v⟩ := (h j).1; Subtype.ext ((congrFun v x).symm.trans u)
    refine ⟨Fin.cons (F - ∑ j, F (y j) • φ j) φ, Fin.cons x y, Fin.cases ⟨?_, Fin.cases ?_ fun j => ?_⟩ fun j => ⟨Submodule.map_subtype_le _ _ (h j).1, Fin.cases (by simp [s]) fun t => by simp [(h j).2]⟩⟩
    · convert sub_mem (W.smul_mem (f x)⁻¹ m) (sum_mem fun j (_ : j ∈ univ) => W.smul_mem (F (y j)) (Submodule.map_subtype_le _ _ (h j).1)) using 1
      funext t
      simp only [Fin.cons_zero, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sub, PadicInt.coe_sum, PadicInt.coe_mul]; rfl
    · simpa [s] using (show F x = 1 from Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 x0)))
    · simp [(h _).2, (Fin.succ_ne_zero j).symm]
theorem continuous_toZModPow₃ (k : ℕ) : Continuous (PadicInt.toZModPow k : ℤ_[p] → _) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  have : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos this (-k))) fun y m => ?_
  rwa [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at m
section
variable {H R S : Type} [Group H] [CommRing R] [CommRing S]
theorem translation_difference_pow_comp (φ : R →+* S) (y : H) (N : ℕ) (f : H → R) : ((rt S y - 1) ^ N) (φ ∘ f) = φ ∘ ((rt R y - 1) ^ N) f := by
  induction N with
  | zero => rfl
  | succ N i => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, i]; exact funext fun x => (map_sub φ _ _).symm
theorem translation_difference_pow_eq_zero_of_polynomial (y : R → H) (a : ∀ t, y (t + 1) = y t * y 1) (b : y 0 = 1) (N : ℕ) (f : H → R) (c : ∀ x, ∃ P : Polynomial R, P.natDegree < N ∧ ∀ t, f (x * y t) = P.eval t) :
    ((rt R (y 1) - 1) ^ N) f = 0 := funext fun x => by
  have k (N : ℕ) : (fun t => ((rt R (y 1) - 1) ^ N) f (x * y t)) = (fwdDiff 1)^[N] fun t => f (x * y t) := by
    induction N with
    | zero => rfl
    | succ N i => rw [Function.iterate_succ_apply', ← i, pow_succ']; exact funext fun t => by simp only [fwdDiff, a, ← mul_assoc]; rfl
  obtain ⟨P, d, e⟩ := c x
  simpa [b, e, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt d] using congrFun (k N) 0
end
end ProPGrothendieck.KummerCharacters₂.E
