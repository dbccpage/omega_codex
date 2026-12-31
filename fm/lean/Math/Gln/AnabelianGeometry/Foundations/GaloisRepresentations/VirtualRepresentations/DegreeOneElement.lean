import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Conjugation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DegreeOneElement
open HE AutomorphismDegreeMod ResiduePowerAction InertiaFrobeniusResidue DegreeCharacterDensity
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
omit [Fact C.p.Prime] in
theorem gc1 (h : IsAdmissibleCurveCoordinates C ka S) (g : GK K) : g ∈ ConstantExtensionFixingSubgroup C 1 := mem_gc.2 fun x hx => by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [mul_one, ← h.2.1, Nat.card_eq_fintype_card] at hx
  have ne := FiniteField.X_pow_card_sub_X_ne_zero ka (Fintype.one_lt_card (α := ka))
  have sp : (X ^ Fintype.card ka - X : ka[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq ka Fintype.one_lt_card]; rfl
  obtain ⟨y, rfl⟩ := sp.mem_range_of_isRoot (i := (algebraMap K (Cl K)).comp (algebraMap ka K)) ne (x := x) (by simp [hx])
  exact g.commutes _
theorem pt (h : IsAdmissibleCurveCoordinates C ka S) {g : GK K} {w : ValuationSubring (Cl K)} {D : ℕ} (hD : Fr C.p g w D) (hw : w ≠ ⊤) (hS : below w ∉ S) :
    ∃ n z, D = C.f * n ∧ 1 ≤ n ∧ z ∈ RationalChartPoints C S n ∧ ValuationLiesOverPoint C w z := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  obtain ⟨k, rfl⟩ := (fr_mem h le_rfl hD).1 (gc1 h g)
  rw [mul_one] at hD ⊢
  have h2 : ∀ i, w.valuation (algebraMap K (Cl K) (C.t i) ^ C.p ^ (C.f * k) - algebraMap K _ (C.t i)) < 1 := fun i => by
    have := hD.2.2 (algebraMap K _ (C.t i)) ((h.2.2.2.2.2.1 _ hS).1 i)
    rwa [AlgEquiv.commutes, Valuation.map_sub_swap] at this
  choose z z1 z2 using fun i => FamCut.exists_const_congr_of_pow_sub_self_lt_one (p := C.p) w hD.1 (h2 i)
  have ho : ValuationLiesOverPoint C w z := ⟨hw, fun i => ⟨z1 i, z2 i⟩⟩
  refine ⟨k, z, rfl, Nat.pos_of_mul_pos_left hD.1, ⟨⟨w, ho, hS⟩, fun i => ?_⟩, ho⟩
  obtain ⟨M, hM, hz⟩ := z1 i
  refine sub_eq_zero.1 (eq_of_val_lt C.p hM (by rw [sub_pow_char_pow, pow_right_comm, hz]) w ?_)
  set t := algebraMap K (Cl K) (C.t i)
  rw [show z i ^ C.p ^ (C.f * k) - z i = (t - z i) - (t - z i) ^ C.p ^ (C.f * k) + (t ^ C.p ^ (C.f * k) - t) by rw [sub_pow_char_pow]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (z2 i) (by rw [map_pow]; exact pow_lt_one₀ zero_le (z2 i) (pow_ne_zero _ h.1.ne_zero))) (h2 i)
omit [Fact C.p.Prime] in
theorem valuationOverPoint_act (σ : GK K) {s : ValuationSubring (Cl K)} {z : ClosureCoordinateTuple C} (h : ValuationLiesOverPoint C s z) : ValuationLiesOverPoint C (act σ s) fun i => σ (z i) :=
  ⟨FrobeniusConjugation₂.act_ne_top σ s h.1, fun i => ⟨(h.2 i).1.imp fun n a => ⟨a.1, by rw [← map_pow, a.2]⟩, by
    rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂]; simpa [AlgEquiv.aut_inv] using (h.2 i).2⟩⟩
omit [Fact C.p.Prime] in
theorem galois_apply_mem_XQ (σ : GK K) {n : ℕ} {z : ClosureCoordinateTuple C} (h : z ∈ RationalChartPoints C S n) : (fun i => σ (z i)) ∈ RationalChartPoints C S n := by
  obtain ⟨⟨s, a, b⟩, c⟩ := h
  exact ⟨⟨_, valuationOverPoint_act σ a, by rwa [FrobeniusConjugation₂.below_act]⟩, fun i => by rw [Fx, ← map_pow, c i]⟩
theorem act_pow (h : IsAdmissibleCurveCoordinates C ka S) (σ : GK K) {n : ℕ} (hn : 1 ≤ n) : ∃ b < n, ∀ x : Cl K, x ^ C.p ^ (C.f * n) = x → σ x = x ^ C.p ^ (C.f * b) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have han := Nat.mul_pos hf hn
  have := (autDegreeMod_eq_ofAdd C.p hf σ _ fun x hx => apply_eq_pow_autDegreeMod C.p han σ (by simpa using pow_iter C.p hx n 0)).symm.trans
      (autDegreeMod_eq_ofAdd C.p hf σ 0 (by simpa using mem_gc.1 (gc1 h σ)))
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ((Multiplicative.ofAdd.injective this).trans Nat.cast_zero)
  have : NeZero (C.f * n) := ⟨han.ne'⟩
  exact ⟨k, lt_of_mul_lt_mul_left (hk ▸ ZMod.val_lt _) (Nat.zero_le C.f), fun x hx => by rw [← hk]; exact apply_eq_pow_autDegreeMod C.p han σ hx⟩
theorem frob (h : IsAdmissibleCurveCoordinates C ka S) : ∃ g : GK K, ∀ k, ∀ x ∈ kSet (K := K) C.p, (g ^ k) x = x ^ C.p ^ (C.f * k) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := h.2.2.1
  obtain ⟨g, hg⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet C.p h.1 ka K h.2.2.2.1
  refine ⟨g, fun k x ⟨M, hM, hx⟩ => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hg x ⟨M, hM, by rw [h.2.1, ← pow_mul, mul_comm]; simpa using pow_iter C.p hx C.f 0⟩, h.2.1, ← pow_mul, ← pow_add]
    congr 2; ring
theorem inv_act (h : IsAdmissibleCurveCoordinates C ka S) {α : Type} {n : ℕ} (hn : 1 ≤ n) (A : ClosureCoordinateTuple C → α) (hA : ∀ z ∈ RationalChartPoints C S n, A (th C 1 z) = A z) (σ : GK K) {z : ClosureCoordinateTuple C} (hz : z ∈ RationalChartPoints C S n) :
    A (fun i => σ (z i)) = A z := by
  obtain ⟨b, -, hb⟩ := act_pow h σ hn
  obtain ⟨g, hg⟩ := frob h
  simp only [hb _ (hz.2 _)]
  clear hb
  induction b with
  | zero => simp
  | succ b ih =>
    have := galois_apply_mem_XQ (g ^ b) hz
    simp only [hg b _ (hz.1.choose_spec.1.2 _).1] at this
    rw [← ih, ← hA _ this]
    congr 1; funext i; simp only [th, ← pow_mul, ← pow_add, mul_add]
theorem gc_pow (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) (g : GK K) : g ^ e ∈ ConstantExtensionFixingSubgroup C e := mem_gc.2 fun x hx => by
  obtain ⟨i1, i2, hf⟩ := chr h
  obtain ⟨b, -, hb⟩ := act_pow h g he
  have : ∀ k, (g ^ k) x = x ^ C.p ^ (C.f * k * b) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hb x hx, ← pow_mul, ← pow_add]; congr 2; ring
  rw [this]; simpa using pow_iter C.p hx b 0
theorem Iz_subset_Gc (h : IsAdmissibleCurveCoordinates C ka S) (S' : ValuationSubringSet K) {e : ℕ} (he : 1 ≤ e) : ProductFormulaTraceTheory.InertiaOff₂ S' ⊆ ConstantExtensionFixingSubgroup C e := fun g ⟨s, _, hg⟩ => mem_gc.2 fun x hx => by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  exact inertAt_fixes_constants h.1 hg ⟨_, Nat.mul_pos hf he, hx⟩
theorem conj_mem_inertia_set (S : ValuationSubringSet K) : ∀ g ∈ ProductFormulaTraceTheory.InertiaOff₂ S, ∀ x, x * g * x⁻¹ ∈ ProductFormulaTraceTheory.InertiaOff₂ S := fun _ ⟨s, a, b⟩ x =>
  ⟨act x s, ⟨FrobeniusConjugation₂.act_ne_top x s a.1, by rw [FrobeniusConjugation₂.below_act]; exact a.2⟩, ValuationActionConjugation.inert_conj x b⟩
theorem fr_pow {p D k : ℕ} {g : GK K} {s : ValuationSubring (Cl K)} (h : Fr p g s D) (hk : k ≠ 0) : Fr p (g ^ k) s (D * k) :=
  ⟨Nat.mul_pos h.1 (by omega), by rw [pow_mul]; exact acts_pow h.2 k⟩
theorem mem_XQ_mul_of_mem (h : IsAdmissibleCurveCoordinates C ka S) {S' : ValuationSubringSet K} {n : ℕ} {z : ClosureCoordinateTuple C} (hz : z ∈ RationalChartPoints C S' n) (i : ℕ) : z ∈ RationalChartPoints C S' (n * i) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  exact ⟨hz.1, fun u => by simpa [Fx, mul_assoc] using pow_iter C.p (hz.2 u) i 0⟩
theorem tv (h : IsAdmissibleCurveCoordinates C ka S) {c : ℕ} (hc : 1 ≤ c) : ∃ g : GK K, (∀ k, ∀ x ∈ kSet (K := K) C.p, (g ^ k) x = x ^ C.p ^ (C.f * k)) ∧
    ∀ x, ∃! b : Fin c, g ^ (b : ℕ) * x ∈ ConstantExtensionFixingSubgroup C c := by
  obtain ⟨i1, i2, hf⟩ := chr h
  obtain ⟨g, hg⟩ := frob h
  have ha := Nat.mul_pos hf hc
  refine ⟨g, hg, fun x => existsUnique_of_exists_of_unique ?_ fun a b u v => ?_⟩
  · obtain ⟨b, h1, hb⟩ := act_pow h x⁻¹ hc
    refine ⟨⟨b, h1⟩, mem_gc.2 fun y hy => ?_⟩
    have : x y ^ C.p ^ (C.f * c) = x y := by rw [← map_pow, hy]
    rw [AlgEquiv.mul_apply, hg _ _ ⟨_, ha, this⟩, ← hb _ this]; simp [AlgEquiv.aut_inv]
  · have d : ∀ b : ℕ, g ^ b * x ∈ ConstantExtensionFixingSubgroup C c → Multiplicative.ofAdd ((C.f * b : ℕ) : ZMod _) * autDegreeMod C.p ha x = Multiplicative.ofAdd ((0 : ℕ) : ZMod _) := fun b u => by
      rw [← autDegreeMod_eq_ofAdd C.p ha _ _ fun y hy => hg b y ⟨_, ha, hy⟩, ← map_mul, autDegreeMod_eq_ofAdd C.p ha _ 0 (by simpa using mem_gc.1 u)]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).1 (Multiplicative.ofAdd.injective (mul_right_cancel ((d a u).trans (d b v).symm)))
    exact Fin.ext ((this.mul_left_cancel' (by omega)).eq_of_lt_of_lt a.2 b.2)
end PadicSections.G.FunctionFieldLanglands.DegreeOneElement
