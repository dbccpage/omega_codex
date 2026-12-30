import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
section
variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] {q : ℕ} (hq : 2 ≤ q) (φ : V →+ V) (hφ : ∀ (c : K) v, φ (c • v) = c ^ q • φ v)
include hq in
private theorem as_root (a : K) : ∃ y : K, y ^ q - y = a := by
  have hd : (X ^ q - (X + C a) : K[X]).degree = q := by
    rw [degree_sub_eq_left_of_degree_lt] <;> simp [degree_X_add_C]; omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ q - (X + C a) : K[X]) (by rw [hd]; simp; omega)
  exact ⟨y, by simp [IsRoot] at hy; linear_combination hy⟩
include hq in
private theorem add_root (r : ℕ) (a : ℕ → K) (h0 : a 0 ≠ 0) (h1 : a (r + 1) ≠ 0) : ∃ b : K, b ≠ 0 ∧ ∑ i ∈ Finset.range (r + 2), a i * b ^ q ^ i = 0 := by
  have hp : ∀ i, 1 ≤ q ^ i := fun i => Nat.pow_pos (by omega)
  have hi : ∀ i j, q ^ i - 1 = q ^ j - 1 ↔ i = j := fun i j => ⟨fun h => Nat.pow_right_injective hq (by have := hp i; have := hp j; show q ^ i = q ^ j; omega), fun h => h ▸ rfl⟩
  let P : K[X] := ∑ i ∈ Finset.range (r + 2), monomial (q ^ i - 1) (a i)
  have c : ∀ j < r + 2, P.coeff (q ^ j - 1) = a j := fun j hj => by simp [P, coeff_monomial, hi, hj]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P fun h => by
    have := c (r + 1) (by omega)
    rw [eq_C_of_degree_eq_zero h, coeff_C, if_neg (by simpa using (hi (r + 1) 0).not)] at this
    exact h1 this.symm
  refine ⟨b, fun e => h0 ?_, ?_⟩
  · rw [← c 0 (by omega), pow_zero, Nat.sub_self, coeff_zero_eq_eval_zero]; subst e; exact hb
  · have := congrArg (· * b) hb
    simp only [P, eval_finsetSum, eval_monomial, zero_mul, Finset.sum_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (hp _)] at this
    exact this
include hq hφ in
private theorem rel (W : Submodule K V) (hW : ∀ v, φ v ∈ W → v ∈ W) (r : ℕ) : ∀ (a : ℕ → K) (v : V), v ∉ W → a r ≠ 0 →
    ∑ i ∈ Finset.range (r + 1), a i • φ^[i] v ∈ W → ∃ x, x ∉ W ∧ φ x - x ∈ W := by
  have it : ∀ i (c : K) v, φ^[i] (c • v) = c ^ q ^ i • φ^[i] v := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro c v; rw [Function.iterate_succ_apply, hφ, ih, ← pow_mul, ← pow_succ']; rfl
  induction r with
  | zero => intro a v hv ha h; exact (hv (by simpa [W.smul_mem_iff ha] using h)).elim
  | succ r ih =>
    intro a v hv ha h
    by_cases h0 : a 0 = 0
    · exact ih (fun i => a (i + 1)) (φ v) (fun h => hv (hW v h)) ha (by simpa [Finset.sum_range_succ' _ (r + 1), h0] using h)
    obtain ⟨b, hb, e⟩ := add_root hq r a h0 ha
    obtain ⟨w, rfl⟩ : ∃ w, v = b • w := ⟨b⁻¹ • v, by simp [hb]⟩
    by_cases hw : φ w - w ∈ W
    · exact ⟨w, fun h => hv (W.smul_mem _ h), hw⟩
    refine ih (fun i => -∑ j ∈ Finset.range (i + 1), a j * b ^ q ^ j) _ hw ?_ ?_
    · rw [Finset.sum_range_succ] at e
      rw [neg_eq_of_add_eq_zero_right e]
      exact mul_ne_zero ha (pow_ne_zero _ hb)
    · have : ∀ n, ∑ i ∈ Finset.range (n + 1), a i • φ^[i] (b • w) = (∑ j ∈ Finset.range (n + 1), a j * b ^ q ^ j) • φ^[n] w +
          ∑ i ∈ Finset.range n, (-∑ j ∈ Finset.range (i + 1), a j * b ^ q ^ j) • φ^[i] (φ w - w) := fun n => by
        induction n with
        | zero => simp [mul_smul]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun i => (-∑ j ∈ Finset.range (i + 1), a j * b ^ q ^ j) • φ^[i] (φ w - w)),
            it, iterate_map_sub, Function.iterate_succ_apply]
          module
      rwa [this, e, zero_smul, zero_add] at h
include hq hφ in
private theorem span_top [FiniteDimensional K V] (hi : Function.Injective φ) : Submodule.span K {x | φ x = x} = ⊤ := by
  set W := Submodule.span K {x | φ x = x}
  have h1 : ∀ v ∈ W, ∀ c : K, (∃ y ∈ W, φ y = c • v) ∧ ∃ y ∈ W, φ y - y = c • v := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      intro c
      obtain ⟨y, rfl⟩ := as_root hq c
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ q - y) (by omega : 0 < q)
      have hx' : φ x = x := hx
      exact ⟨⟨z • x, W.smul_mem _ (Submodule.subset_span hx), by rw [hφ, hx', hz]⟩, y • x, W.smul_mem _ (Submodule.subset_span hx), by rw [hφ, hx', sub_smul]⟩
    | zero => exact fun c => ⟨⟨0, W.zero_mem, by simp⟩, 0, W.zero_mem, by simp⟩
    | add x y _ _ a b =>
      intro c
      obtain ⟨⟨s, s1, s2⟩, t, t1, t2⟩ := a c
      obtain ⟨⟨s', s1', s2'⟩, t', t1', t2'⟩ := b c
      exact ⟨⟨_, add_mem s1 s1', by rw [map_add, s2, s2', smul_add]⟩, _, add_mem t1 t1', by rw [map_add, smul_add, ← t2, ← t2']; abel⟩
    | smul d x _ a => intro c; simpa [smul_smul] using a (c * d)
  rw [eq_top_iff]
  intro v _
  by_contra hv
  have hl : ¬ LinearIndependent K fun i : ℕ => φ^[i] v := fun h => (Module.Finite.not_linearIndependent_of_infinite _) h
  rw [linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨a, ha, h0⟩ := hl
  have hs := Finsupp.support_nonempty_iff.2 h0
  obtain ⟨x, x1, x2⟩ := rel hq φ hφ W (fun v h => by
    obtain ⟨y, y1, y2⟩ := (h1 _ h 1).1
    rw [one_smul] at y2
    exact hi y2 ▸ y1) (a.support.max' hs) a v hv (Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)) (by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := Finset.range (a.support.max' hs + 1))
      (fun i hi => Finset.mem_range_succ_iff.2 (Finset.le_max' _ _ hi)) _ (by simp)] at ha
    rw [ha]; exact W.zero_mem)
  obtain ⟨y, y1, y2⟩ := (h1 _ x2 1).2
  have : x - y ∈ W := Submodule.subset_span (show φ (x - y) = x - y by rw [map_sub]; linear_combination (norm := module) -y2)
  exact x1 (by simpa using add_mem this y1)
end
private theorem fld (p f m : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (hq : 2 ≤ p ^ f) (u : Matrix (Fin m) (Fin m) K) (hu : IsUnit u) :
    ∃ x : Matrix (Fin m) (Fin m) K, x.det ≠ 0 ∧ x = u * x.map (· ^ p ^ f) := by
  let φ : (Fin m → K) →+ (Fin m → K) := ⟨⟨fun v => u.mulVec fun i => v i ^ p ^ f, by
    simp only [Pi.zero_apply, zero_pow (show p ^ f ≠ 0 by omega)]; exact Matrix.mulVec_zero u⟩, fun a b => by
    dsimp only
    rw [← Matrix.mulVec_add]; congr 1; ext i; exact add_pow_char_pow (a i) (b i) p f⟩
  have h := span_top hq φ (fun (c : K) v => by
    show u.mulVec _ = _ • u.mulVec _
    rw [← Matrix.mulVec_smul]; congr 1; ext i; exact mul_pow ..) ((injective_iff_map_eq_zero φ).2 fun v hv => by
    ext i
    exact pow_eq_zero_iff (by omega) |>.1 (congrFun ((Matrix.mulVec_injective_iff_isUnit.2 hu) (hv.trans (Matrix.mulVec_zero u).symm)) i))
  let b := Module.Basis.ofSpan h.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Fin m)))
  have hb : ∀ j, φ (b' j) = b' j := fun j => Module.Basis.ofSpan_subset h.ge ⟨_, (b.reindex_apply _ j).symm⟩
  refine ⟨(Pi.basisFun K (Fin m)).toMatrix b', ((Pi.basisFun K (Fin m)).isUnit_det b').ne_zero, ?_⟩
  ext i j
  exact (congrFun (hb j) i).symm
theorem lang_holds : Lang := by
  intro p f m R _ _ _ hp hf hR
  have := Fact.mk hp
  have hq : 2 ≤ p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  let K := AlgebraicClosure (FractionRing R)
  have hi : Function.Injective (algebraMap R K) := (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have : CharP K p := charP_of_injective_algebraMap hi p
  have key : ∀ x : K, (∀ V : ValuationSubring K, (∀ a, algebraMap R K a ∈ V) → x ∈ V) → ∃ y, algebraMap R K y = x := fun x hx => by
    have : x ∈ (integralClosure (Subring.closure ((algebraMap R K).range : Set K)) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => hx V.1 fun a => V.2 ⟨a, rfl⟩
    rw [Subring.closure_eq] at this
    obtain ⟨P, hP, h⟩ := this
    obtain ⟨Q, rfl, -, hQ⟩ := lifts_and_degree_eq_and_monic (f := (algebraMap R K).rangeRestrict)
      ((mem_lifts _).2 (map_surjective _ (algebraMap R K).rangeRestrict_surjective P)) hP
    rw [eval₂_map] at h
    obtain ⟨s, hs⟩ := splits_iff_exists_multiset.1 (hR Q hQ)
    rw [hs, hQ.leadingCoeff, C_1, one_mul, ← coe_eval₂RingHom, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h
    obtain ⟨a, -, h⟩ := h
    exact ⟨a, by simp [sub_eq_zero] at h; exact h.symm⟩
  refine ⟨fun u => ?_, fun a => ?_⟩
  · obtain ⟨x, x0, hx⟩ := fld p f m K hq _ (u.isUnit.map (algebraMap R K).mapMatrix)
    have hx' : x.map (· ^ p ^ f) = (algebraMap R K).mapMatrix u⁻¹.val * x := by
      conv_rhs => rw [hx, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    choose y hy using fun i j => key (x i j) fun V hV => by
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => V.valuation (x k j)) ⟨i, Finset.mem_univ _⟩
      rw [← V.valuation_le_one_iff]
      refine (hk i (Finset.mem_univ _)).trans (not_lt.1 fun h => (lt_self_pow₀ h hq).not_ge ?_)
      rw [← map_pow, show x k j ^ p ^ f = _ from congrFun (congrFun hx' k) j, Matrix.mul_apply]
      refine Valuation.map_sum_le _ fun l hl => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV _))).trans (hk l hl)
    obtain rfl : x = (algebraMap R K).mapMatrix (Matrix.of y) := by ext i j; exact (hy i j).symm
    have e : Matrix.of y = u.val * (Matrix.of y).map (· ^ p ^ f) := by
      ext i j
      apply hi
      have := congrFun (congrFun hx i) j
      simpa [Matrix.mul_apply] using this
    have d := congrArg Matrix.det e
    rw [Matrix.det_mul, show (Matrix.of y).map (· ^ p ^ f) = (iterateFrobenius R p f).mapMatrix (Matrix.of y) from rfl, ← RingHom.map_det, iterateFrobenius_def] at d
    rw [← RingHom.map_det] at x0
    have d0 : (Matrix.of y).det ≠ 0 := fun h => x0 (by rw [h, map_zero])
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
    have : IsUnit (Matrix.of y) := (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one (u.val.det * (Matrix.of y).det ^ k)
      (mul_left_cancel₀ d0 (by rw [hk] at d; linear_combination -d)))
    exact ⟨this.unit, e⟩
  · obtain ⟨x, hx⟩ := as_root hq (algebraMap R K a)
    obtain ⟨y, rfl⟩ := key x fun V hV => by
      rw [← V.valuation_le_one_iff]
      refine not_lt.1 fun h => (lt_self_pow₀ h hq).not_ge ?_
      rw [← map_pow, eq_add_of_sub_eq hx]
      exact Valuation.map_add_le _ (((V.valuation_le_one_iff _).2 (hV _)).trans h.le) le_rfl
    exact ⟨y, hi (by simpa using hx)⟩
end PadicSections.G.FunctionFieldLanglands.DworkTheory
