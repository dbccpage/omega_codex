import Gln.GaussianModel.AllRanks.SmallDirections.BumpFunctions

noncomputable section

namespace Grand.Scalar

open Finset NumberField

variable {n k J : ℕ} (m : ℕ) (X : ℝ) {F E E' : Type} [Field F] [NumberField F] (H : IntegralBasisVectors n k F)

section
variable [CommRing E] [CommRing E'] (ι : F →+* E) (x : Fin k → E)

def bumpForm (i : Fin k) (b : E) : E := ∏ u ∈ walks n m X, (b + H.form ι x (bump X H i u))

theorem map_bumpForm (f : E →+* E') (i b) : f (bumpForm m X H ι x i b) = bumpForm m X H (f.comp ι) (f ∘ x) i (f b) := by simp [bumpForm, H.map_form]

end

theorem norm_le_one_of_integral [NormedField E] [IsUltrametricDist E] {y : E} (h : IsIntegral ℤ y) : ‖y‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := E))).isIntegral_iff_v_le_one.1 h.tower_top

theorem exists_fixed [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (ι : F →+* E) {a : Fin k → E} {π : E} (h : ∀ i, ‖a i‖ ≤ 1) (l : ‖π‖ < 1) (q : ℕ) :
    ∃ x : Fin k → E, (∀ i, ‖x i‖ ≤ 1) ∧ ∀ i, x i = a i + π * bumpForm m X H ι x i 0 ^ q := by
  have add {x y : E} {c} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
  have mul {x y : E} {c} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ c) : ‖x * y‖ ≤ c := by grw [norm_mul, a, b, one_mul]
  have near {x y : Fin k → E} (p : ∀ i, ‖x i‖ ≤ 1) (p' : ∀ i, ‖y i‖ ≤ 1) (i) :
      ‖bumpForm m X H ι x i 0 ^ q‖ ≤ 1 ∧ ‖bumpForm m X H ι y i 0 ^ q‖ ≤ 1 ∧ ‖bumpForm m X H ι x i 0 ^ q - bumpForm m X H ι y i 0 ^ q‖ ≤ dist x y := by
    let R : Subring (E × E) := {
      carrier := {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ ‖z.1 - z.2‖ ≤ dist x y}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp [neg_add_eq_sub, norm_sub_rev]
      add_mem' := fun a b => ⟨add a.1 b.1, add a.2.1 b.2.1, by convert add a.2.2 b.2.2 using 2; dsimp; ring⟩
      mul_mem' := fun a b => ⟨mul a.1 b.1, mul a.2.1 b.2.1, by convert add (mul a.1 b.2.2) (mul b.2.1 a.2.2) using 2; dsimp; ring⟩ }
    have int (t j) := norm_le_one_of_integral (map_isIntegral_int ι (H.integral t j))
    have : bumpForm m X H (ι.prod ι) (fun j => (x j, y j)) i 0 ^ q ∈ R := pow_mem (prod_mem fun u _ => add_mem (zero_mem R)
      (R.sum_mem fun j _ => mul_mem ⟨int .., int .., by simp⟩ ⟨p j, p' j, by simpa only [dist_eq_norm (x j)] using dist_le_pi_dist x y j⟩)) q
    simpa [R, bumpForm, H.form_apply, Prod.fst_prod, Prod.snd_prod, Prod.fst_sum, Prod.snd_sum] using this
  have maps : Set.MapsTo (fun x i => a i + π * bumpForm m X H ι x i 0 ^ q) {x | ∀ i, ‖x i‖ ≤ 1} {x | ∀ i, ‖x i‖ ≤ 1} :=
    fun x p i => add (h i) (mul l.le (near p p i).1)
  obtain ⟨x, p, e, -⟩ := ContractingWith.exists_fixedPoint' (K := ‖π‖₊) (x := a)
    (isClosed_le (f := fun (x : Fin k → E) i => ‖x i‖) (g := 1) (by fun_prop) continuous_const).isComplete maps
    ⟨l, .of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun i => by
      change dist (_ + _) (_ + _) ≤ _
      grw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, (near x.2 y.2 i).2.2]; rfl⟩ h (edist_ne_top _ _)
  exact ⟨x, p, fun i => (congrFun e i).symm⟩

variable {m X H} [Field E] [CharZero E] [Field E'] [CharZero E'] {ι : F →+* E}

theorem isIntegral_of_fixed (o : 1 ≤ X) {x a : Fin k → E} {π : ℚ} {q : ℕ} (z : π ≠ 0) (two : 1 < q) (h : ∀ i, IsIntegral ℚ (a i))
    (e : ∀ i, x i = a i + π * bumpForm m X H ι x i 0 ^ q) (i) : IsIntegral ℚ (x i) := by
  by_contra out
  have : IsIntegrallyClosedIn (integralClosure ℚ E).toSubring E := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℚ E) E)
  obtain ⟨V, le, out⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℚ E).toSubring) out
  have int {y} (h : IsIntegral ℚ y) := (V.valuation_le_one_iff y).2 (le h)
  have alg (y) : V.valuation (ι y) ≤ 1 := int ((Algebra.IsIntegral.isIntegral y).map ι.toRatAlgHom)
  have unit {d : ℚ} (h : d ≠ 0) : V.valuation d = 1 := le_antisymm (by simpa using alg d) ((inv_le_one₀ (by simpa [zero_lt_iff])).1 (by simpa using alg d⁻¹))
  obtain ⟨j, -, top⟩ := univ.exists_max_image (V.valuation <| x ·) ⟨i, mem_univ i⟩
  have big := (not_le.1 ((V.valuation_le_one_iff _).not.2 out)).trans_le (top i (mem_univ i))
  let Λ : AddSubgroup E := ⟨⟨⟨{y | V.valuation y < V.valuation (x j)}, V.valuation.map_add_lt⟩, by simpa using one_pos.trans big⟩, by simp⟩
  have : Spanning m X H (Λ.comap (H.form ι x)) := .mk (fun i j t => lt_of_le_of_lt (a := V.valuation _) (by
      rw [H.form_op, map_mul]; exact mul_le_of_le_one_left' (alg _))) fun i => by
    by_contra! far
    replace far (u) (a : u ∈ walks n m X) : V.valuation (x j) ≤ V.valuation (0 + H.form ι x (bump X H i u)) := by rw [zero_add]; exact not_lt.1 (far u a)
    obtain ⟨u, w⟩ := walks_nonempty (n := n) (m := m) o
    have := V.valuation.map_sub_le (top i (mem_univ i)) ((int (h i)).trans big.le)
    rw [e i, add_sub_cancel_left, map_mul, unit z, one_mul, map_pow, bumpForm, map_prod] at this
    exact (lt_self_pow₀ big two).not_ge ((pow_le_pow_left' ((far u w).trans (single_le_prod (fun u a => big.le.trans (far u a)) w)) q).trans this)
  have l := (Λ.comap (H.form ι x)).nsmul_index_mem (H.vec j)
  rw [AddSubgroup.mem_comap, map_nsmul] at l
  have nat {d : ℕ} (h : d ≠ 0) : V.valuation d = 1 := by simpa using unit (Nat.cast_ne_zero.2 h)
  exact ne_of_lt (show V.valuation _ < _ from l) (by simp [nat (this.index_mul_le o).1, H.form_vec, nat H.den_ne])

open Polynomial IntermediateField in
variable (H ι) in
theorem exists_offsets [IsAlgClosed E] [Algebra.IsIntegral ℚ E] (o : 1 ≤ X) (x : Fin k → E) (i) (J) : ∃ b : Fin J → E,
    (∀ j, IsOfFinOrder (bumpForm m X H ι x i (b j))) ∧ ∀ (c : Fin J → F) (t : Fin k → F), ∑ j, ι (c j) * b j = ∑ i, ι (t i) * x i → c = 0 := by
  induction J with
  | zero => exact ⟨0, by simp, fun _ _ _ => Subsingleton.elim ..⟩
  | succ J h =>
    obtain ⟨b, tor, indep⟩ := h
    obtain ⟨K, _, mι, mx, mb⟩ : ∃ K : IntermediateField ℚ E, FiniteDimensional ℚ K ∧ (∀ y, ι y ∈ K) ∧ (∀ i, x i ∈ K) ∧ ∀ j, b j ∈ K := by
      let K := adjoin ℚ (Set.range x ∪ Set.range b)
      have : FiniteDimensional ℚ K := finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
      have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange := ι.toRatAlgHom.toLinearMap.finiteDimensional_range
      exact ⟨ι.toRatAlgHom.fieldRange ⊔ K, finiteDimensional_sup .., fun y => le_sup_left (b := K) ⟨y, rfl⟩,
        fun i => le_sup_right (b := K) (subset_adjoin _ _ (by simp)), fun i => le_sup_right (b := K) (subset_adjoin _ _ (by simp))⟩
    obtain ⟨q, big, prime⟩ := Nat.exists_infinite_primes (Module.finrank ℚ K + 2)
    have : NeZero q := ⟨prime.ne_zero⟩
    obtain ⟨ζ, prim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E q
    obtain ⟨y, e⟩ := IsAlgClosed.eval_surjective (p := ∏ u ∈ walks n m X, (.X + C (H.form ι x (bump X H i u))))
      (by rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simpa using (walks_nonempty o).ne_empty) ζ
    replace e : bumpForm m X H ι x i y = ζ := by simpa [eval_prod, bumpForm] using e
    refine ⟨Fin.cons y b, Fin.forall_fin_succ.2 ⟨by simpa [e] using prim.isOfFinOrder prime.ne_zero, by simpa⟩, fun c t h => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    suffices z : c 0 = 0 from funext (Fin.forall_fin_succ.2 ⟨z, congrFun (indep (c ·.succ) t (by simpa [z] using h))⟩)
    by_contra z
    have my : y ∈ K := by
      rw [eq_inv_mul_iff_mul_eq₀ (by simpa) |>.2 (eq_sub_of_add_eq h)]
      exact mul_mem (inv_mem (mι _)) (sub_mem (sum_mem fun i _ => mul_mem (mι _) (mx i)) (sum_mem fun j _ => mul_mem (mι _) (mb j)))
    have := minpoly.natDegree_le (A := ℚ) (⟨ζ, e ▸ prod_mem fun u _ => add_mem my (by rw [H.form_apply]; exact sum_mem fun i _ => mul_mem (mι _) (mx i))⟩ : K)
    erw [IntermediateField.minpoly_eq, ← cyclotomic_eq_minpoly_rat prim prime.pos, natDegree_cyclotomic, Nat.totient_prime prime] at this
    exact absurd (big.trans (Nat.le_add_of_sub_le this)) (by simp)

variable (m X H) in
structure Solves [NeZero k] (a : Fin k → 𝓞 F) (N p M q : ℕ) (ι : F →+* E) (ϱ : E) (x : Fin k → E) (b : Fin J → E) : Prop where
  root : ϱ ^ ((k + 1) * (Module.finrank ℚ F).factorial) = p
  eq (i) : N * x i = ι (a i) + p ^ M * ϱ ^ (i.1 + 1) + p ^ (M + 1) * bumpForm m X H ι x i 0 ^ q
  torsion (j) : IsOfFinOrder (bumpForm m X H ι x 0 (b j))
  indep (c : Fin J → F) (t : Fin k → F) : ∑ j, ι (c j) * b j = ∑ i, ι (t i) * x i → c = 0

omit [CharZero E] [CharZero E'] in
theorem solves_map [NeZero k] (f : E →+* E') {a N p M q ϱ x} {b : Fin J → E} :
    Solves m X H a N p M q (f.comp ι) (f ϱ) (f ∘ x) (f ∘ b) ↔ Solves m X H a N p M q ι ϱ x b := by
  have t (j) : IsOfFinOrder (bumpForm m X H (f.comp ι) (f ∘ x) 0 (f (b j))) ↔ IsOfFinOrder (bumpForm m X H ι x 0 (b j)) := by
    rw [← map_bumpForm]; exact f.injective.isOfFinOrder_iff (f := f.toMonoidHom)
  exact ⟨fun h => ⟨f.injective (by simpa using h.root), fun i => f.injective (by simpa [map_bumpForm] using h.eq i), fun j => (t j).1 (h.torsion j),
    fun c t e => h.indep c t (by simpa using congrArg f e)⟩, fun h => ⟨by simpa using congrArg f h.root, fun i => by simpa [map_bumpForm] using congrArg f (h.eq i),
    fun j => (t j).2 (h.torsion j), fun c t e => h.indep c t (f.injective (by simpa using e))⟩⟩

variable (m H ι) in
theorem exists_solves [NeZero k] (o : 1 ≤ X) (a : Fin k → 𝓞 F) {N p : ℕ} (unit : ¬p ∣ N) (M J : ℕ) [Fact p.Prime] {q : ℕ} (two : 1 < q) [IsAlgClosed E]
    [Algebra.IsIntegral ℚ E] (f : E →+* ℂ_[p]) : ∃ (ϱ : E) (x : Fin k → E) (b : Fin J → E), Solves m X H a N p M q ι ϱ x b ∧ ∀ i, ‖f (x i)‖ ≤ 1 := by
  have pos : 0 < (k + 1) * (Module.finrank ℚ F).factorial := by positivity
  obtain ⟨ϱ, root⟩ := IsAlgClosed.exists_pow_nat_eq (p : E) pos
  have lt : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have one : ‖(N : ℂ_[p])‖ = 1 := by
    rwa [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]
  have z : N ≠ 0 := fun e => unit (e ▸ dvd_zero p)
  have le : ‖f ϱ‖ ≤ 1 := le_of_pow_le_pow_left₀ pos.ne' zero_le_one (by rw [← norm_pow, ← map_pow, root]; simpa using lt.le)
  obtain ⟨y, small, e⟩ := exists_fixed m X H (f.comp ι) (a := fun i => f ((ι (a i) + p ^ M * ϱ ^ (i.1 + 1)) / N)) (π := (p ^ (M + 1) / N : ℚ)) (fun i => by
    rw [map_div₀, map_natCast, norm_div, one, div_one, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (norm_le_one_of_integral (map_isIntegral_int (f.comp ι) (a i).isIntegral_coe)) (by simp; grw [lt, le]; simp)))
    (by simpa [one] using pow_lt_one₀ (norm_nonneg _) lt M.succ_ne_zero) q
  have mem (i) : y i ∈ f.range := by
    have := isIntegral_of_fixed o (by simp [z, NeZero.ne p]) two (fun i => (Algebra.IsIntegral.isIntegral _).map f.toRatAlgHom) e i
    exact (IsAlgClosed.splits ((minpoly ℚ (y i)).map (algebraMap ℚ E))).mem_range_of_isRoot (by simpa using minpoly.ne_zero this)
      (by rw [Polynomial.map_map, Subsingleton.elim (f.comp _) (algebraMap ℚ _)]; simp)
  choose x h using mem
  obtain rfl : f ∘ x = y := funext h
  obtain ⟨b, tor, indep⟩ := exists_offsets (m := m) H ι o x 0 J
  refine ⟨ϱ, x, b, ⟨root, fun i => f.injective ?_, tor, indep⟩, small⟩
  rw [map_mul, show f (x i) = _ from e i]; simp [map_bumpForm]; field

end Grand.Scalar
