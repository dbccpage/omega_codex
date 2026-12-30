import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open IntermediateField Polynomial
section
variable {k L I : Type} [Field k] [Field L] [Algebra k L] {v : I → Valuation L (WithZero (Multiplicative ℤ))}
theorem exists_finsupp_valuation_eq_exp {a : L} (z : a ≠ 0) (h : {x | v x a ≠ 1}.Finite) : ∃ D : I →₀ ℤ, ∀ x, v x a = exp (D x) :=
  ⟨.ofSupportFinite (fun x => log (v x a)) (h.subset fun x u e => u (by simp [e])), fun x => (exp_log (by simpa)).symm⟩
theorem Eu_comm₂ {U V : Submodule k L} {e} : IsIndexOfSubspacePair U V e ↔ IsIndexOfSubspacePair V U e := by rw [IsIndexOfSubspacePair, IsIndexOfSubspacePair, inf_comm, sup_comm]
theorem eulerCharacteristic_eq_of_map_linearEquiv {U V : Submodule k L} {e e'} (f : L ≃ₗ[k] L) (h : IsIndexOfSubspacePair U V e) (h' : IsIndexOfSubspacePair (U.map f.toLinearMap) (V.map f.toLinearMap) e') : e = e' := by
  rw [h.2.2, h'.2.2, ← Submodule.map_inf _ f.injective, ← Submodule.map_sup, f.finrank_map_eq, (Quotient.equiv _ _ f rfl).finrank_eq]
variable (c1 : ∀ x (c : k), v x (algebraMap k L c) ≤ 1)
include c1
theorem mem_Ld_iff_valuation_le_exp (D : I →₀ ℤ) (a) : a ∈ RiemannRochSpace₂ k v D ↔ ∀ x, v x a ≤ exp (D x) := ⟨fun h x => span_induction (fun _ h => h x) (by simp) (fun _ _ _ _ => (v x).map_add_le)
    (fun t a _ h => by rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (c1 x t)).trans h) h, fun h => subset_span h⟩
theorem riemannRochSpace_map_mulLeft {a : L} (z : a ≠ 0) {D : I →₀ ℤ} (h : ∀ x, v x a = exp (D x)) : (RiemannRochSpace₂ k v 0).map ((Units.mk0 a z).mulLeftLinearEquiv k L).toLinearMap = RiemannRochSpace₂ k v D := by
  ext y
  obtain ⟨y, rfl⟩ := mul_left_surjective₀ z y
  simp [mem_Ld_iff_valuation_le_exp c1, z, h]
theorem eulerCharacteristic_riemannRochSpace_add (eu : SubspaceExtensionStatement) (c2 : ∀ x a, v x a ≤ 1 → ∃ c : k, v x (a - algebraMap k L c) < 1) (c3 : ∀ (D : I →₀ ℤ) x, ∃ a, v x a = exp (D x) ∧ ∀ y, v y a ≤ exp (D y))
    (V : Submodule k L) (E : I →₀ ℤ) : ∀ D e, IsIndexOfSubspacePair (RiemannRochSpace₂ k v D) V e ↔ IsIndexOfSubspacePair (RiemannRochSpace₂ k v (D + E)) V (e + E.degree) := by
  classical
  have st : ∀ x D e, IsIndexOfSubspacePair (RiemannRochSpace₂ k v D) V e ↔ IsIndexOfSubspacePair (RiemannRochSpace₂ k v (D + .single x 1)) V (e + 1) := fun x D e => by
    obtain ⟨a, h, m⟩ := c3 (D + .single x 1) x
    replace m := (mem_Ld_iff_valuation_le_exp c1 _ a).2 m
    refine eu k L _ _ V a e (fun u => by simpa [h, ← exp_zero, -exp_add] using (mem_Ld_iff_valuation_le_exp c1 _ a).1 u x) (le_antisymm (fun b n => ?_)
      (sup_le (span_mono fun b n y => (n y).trans (exp_le_exp.2 (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one y)))) ((span_singleton_le_iff_mem _ _).2 m)))
    have z : a ≠ 0 := by rintro rfl; exact exp_ne_zero (h.symm.trans (map_zero _))
    obtain ⟨t, u⟩ := c2 x (b / a) (by rw [map_div₀, h]; exact div_le_one_of_le₀ ((mem_Ld_iff_valuation_le_exp c1 _ b).1 n x) zero_le)
    refine mem_sup.2 ⟨b - t • a, (mem_Ld_iff_valuation_le_exp c1 _ _).2 fun y => ?_, _, mem_span_singleton.2 ⟨t, rfl⟩, sub_add_cancel _ _⟩
    by_cases c : y = x
    · rw [c, show b - t • a = (b / a - algebraMap k L t) * a by rw [Algebra.smul_def]; field_simp, map_mul, h]
      generalize v x _ = w at u
      by_cases w0 : w = 0
      · simp [w0]
      rw [← exp_log w0, ← exp_zero, exp_lt_exp] at u
      rw [← exp_log w0, ← exp_add, exp_le_exp, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · simpa [c] using (mem_Ld_iff_valuation_le_exp c1 _ _).1 (sub_mem n (smul_mem _ t m)) y
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E F a b => exact fun D e => by rw [a, b, map_add, add_assoc, add_assoc]
  | single x n =>
    rw [Finsupp.degree_single]
    induction n using Int.induction_on with
    | zero => simp
    | succ n a => exact fun D e => by rw [a, st x, Finsupp.single_add, add_assoc, add_assoc]
    | pred n a => exact fun D e => by rw [a, st x _ (e + (_ - 1)), add_assoc, add_assoc, ← Finsupp.single_add, sub_add_cancel]
end
theorem riemannInequality_of_subspaceExtensionStatement (eu : SubspaceExtensionStatement) : RiemannInequality₂ := by
  intro k L _ _ _ _ fg td
  classical
  have := fg_top_iff.1 fg
  obtain ⟨s, s1, s2⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by simpa [td] using s1.cardinalMk_eq_trdeg)
  have ht : Transcendental k t := s1.1.transcendental ⟨t, by simp⟩
  have ht' : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have ti : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k _)))
  rw [Finset.coe_singleton] at s2
  obtain ⟨I, v, m, b, a1, a2, a3, a4, a5, ⟨P, -⟩, a7⟩ := chartOfFinitePlaces_holds k L t ht (finiteDimensional_adjoin_of_trdeg_eq_one fg td ht) s2
  have := chartOfFinitePlaces_holds k L t⁻¹ ht' (finiteDimensional_adjoin_of_trdeg_eq_one fg td ht') (ti ▸ s2)
  obtain ⟨I', v', m', b', b1, b2, b3, b4, b5, ⟨Q, hQ⟩, b7⟩ := this
  let J := {y // v' y t⁻¹ < 1}
  let u : J → _ := fun y => v' y.1
  have : Finite J := ((b5 _ (inv_ne_zero t0)).subset fun y h => ne_of_lt h).to_subtype
  have c1 : ∀ x (c : k), v x (algebraMap k L c) ≤ 1 := fun x c => a3 x _ (algebraMap_mem _ c)
  have c2 : ∀ x (c : k), v' x (algebraMap k L c) ≤ 1 := fun x c => b3 x _ (algebraMap_mem _ c)
  have c3 : ∀ x (c : k), u x (algebraMap k L c) ≤ 1 := fun x => c2 _
  have u1 : ∀ y, 1 < u y t := fun y => (inv_lt_one₀ (by simpa [zero_lt_iff])).1 (map_inv₀ (u y) t ▸ y.2)
  have u2 : ∀ y {f : k[X]}, f ≠ 0 → u y (aeval t f) = u y t ^ f.natDegree := fun y f h =>
    have := Valuation.IsTrivialOn.of_le_one _ (c3 y); valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (u1 y) h
  have bd : ∀ {A : Type} [Finite A] (a : A → L), ∃ n, ∀ y i, u y (a i) ≤ u y t ^ n := fun a => by
    choose n hn using fun z : J × _ => exists_pow_mul_le_exp (y := u z.1 (a z.2)) z.1.2 0
    obtain ⟨N, hN⟩ := Finite.exists_le n
    refine ⟨N, fun y i => le_trans ?_ (pow_le_pow_right' (u1 y).le (hN (y, i)))⟩
    have := hn (y, i)
    rwa [map_inv₀, inv_pow, exp_zero, inv_mul_le_one₀ (pow_pos (zero_lt_one.trans (u1 y)) _)] at this
  have po : ∀ (f : k[X]) i, aeval t f * b i ∈ RiemannRochSpace₂ k v 0 := fun f i => (mem_Ld_iff_valuation_le_exp c1 _ _).2 fun x => by
    rw [map_mul]
    exact mul_le_one' (a3 x _ (aeval_mem_adjoin_singleton k t)) ((a2 _).2 (fun j => by by_cases e : i = j <;> simp [e]) x)
  obtain ⟨n, hn⟩ := bd b
  obtain ⟨D₀, d0⟩ := exists_finsupp_valuation_eq_exp (v := u) (pow_ne_zero n t0) (Set.toFinite _)
  have e0 : IsIndexOfSubspacePair (RiemannRochSpace₂ k v 0) (RiemannRochSpace₂ k u D₀) _ := ⟨by
    obtain ⟨N, hN⟩ := bd fun z : Fin m' × Fin m => (b.repr (b' z.1) z.2).1
    have : Module.Finite k (span k (Set.range fun z : Fin (n + N + 1) × Fin m => t ^ z.1.1 * b z.2)) := .span_of_finite _ (Set.finite_range _)
    refine finiteDimensional_of_le (S₂ := span k (Set.range fun z : Fin (n + N + 1) × Fin m => t ^ z.1.1 * b z.2)) fun a ⟨h1, h2⟩ => ?_
    replace h1 := (mem_Ld_iff_valuation_le_exp c1 _ a).1 h1
    have h3 := (b2 (t⁻¹ ^ n * a)).1 fun y => by
      rw [map_mul]
      rcases (b3 y _ (Algebra.self_mem_adjoin_singleton k _)).eq_or_lt with e | e
      · rw [map_pow, e, one_pow, one_mul]
        by_contra c
        obtain ⟨x, hx⟩ := a4 (v' y).valuationSubring (fun h => c (h.ge trivial)) (c2 y) (inv_eq_one.1 ((map_inv₀ _ _).symm.trans e)).le
        exact c (hx.ge (h1 x))
      · rw [inv_pow, map_inv₀]
        exact inv_mul_le_one_of_le₀ (((mem_Ld_iff_valuation_le_exp c3 _ a).1 h2 ⟨y, e⟩).trans_eq (d0 _).symm) zero_le
    rw [← b.sum_repr a]
    refine sum_mem fun i _ => ?_
    obtain ⟨f, hf⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le ((a2 a).1 h1 i)
    have hf : aeval t f = _ := hf
    have dg : f.natDegree < n + N + 1 := by
      by_cases z : f = 0
      · simp [z]
      rw [Nat.lt_succ_iff, ← pow_le_pow_iff_right₀ (u1 ⟨Q, hQ⟩), ← u2 _ z, hf, show a = AdjoinSimple.gen k t ^ n • ∑ j, (⟨_, ti.le (b'.repr (t⁻¹ ^ n * a) j).2⟩ : k⟮t⟯) • b' j by
        erw [b'.sum_repr]; simp [IntermediateField.smul_def, t0], pow_add]
      simp only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, AdjoinSimple.coe_gen, map_mul, map_pow,
        AddSubmonoidClass.coe_finsetSum]
      exact mul_le_mul_right (Valuation.map_sum_le _ fun j _ => by rw [map_mul]; exact (mul_le_of_le_one_left' (b3 Q _ (h3 j))).trans (hN _ (j, i))) _
    rw [IntermediateField.smul_def, ← hf, aeval_eq_sum_range' dg, Finset.sum_smul]
    exact sum_mem fun e h => smul_assoc (f.coeff e) (t ^ e) (b i) ▸ smul_mem _ _ (subset_span ⟨(⟨e, Finset.mem_range.1 h⟩, i), rfl⟩), by
    rw [show RiemannRochSpace₂ k v 0 ⊔ RiemannRochSpace₂ k u D₀ = ⊤ from eq_top_iff.2 fun a _ => b.sum_repr a ▸ sum_mem fun i _ => by
      obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff k _).1 (b.repr a i).2
      rw [IntermediateField.smul_def, e]
      by_cases z : s = 0
      · simp [z]
      have z' : aeval t s ≠ 0 := fun e => z (transcendental_iff.1 ht s e)
      rw [← EuclideanDomain.div_add_mod r s, map_add, map_mul, add_div, mul_div_cancel_left₀ _ z', add_smul]
      refine add_mem_sup (po _ i) ((mem_Ld_iff_valuation_le_exp c3 _ _).2 fun y => ?_)
      rw [smul_eq_mul, map_mul, ← d0, map_pow, map_div₀]
      refine (mul_le_of_le_one_left' (div_le_one_of_le₀ ?_ zero_le)).trans (hn y i)
      by_cases w : r % s = 0
      · simp [w]
      rw [u2 y w, u2 y z]
      exact pow_le_pow_right' (u1 y).le (natDegree_le_natDegree (degree_mod_lt r z).le)]
    infer_instance, rfl⟩
  generalize (_ - _ : ℤ) = e at e0
  have e1 : ∀ D E, IsIndexOfSubspacePair (RiemannRochSpace₂ k v D) (RiemannRochSpace₂ k u E) (e + D.degree + (E - D₀).degree) := fun D E => by
    simpa only [zero_add, add_sub_cancel] using Eu_comm₂.1 ((eulerCharacteristic_riemannRochSpace_add c3 eu (fun y => b1 _) (fun D x => (b7 (D.embDomain (.subtype _)) x.1).imp fun a h =>
      ⟨h.1.trans (congrArg _ (Finsupp.embDomain_apply_self _ D x)), fun y => (h.2 y.1).trans_eq (congrArg _ (Finsupp.embDomain_apply_self _ D y))⟩) _ (E - D₀) _ _).1
        (Eu_comm₂.1 ((eulerCharacteristic_riemannRochSpace_add c1 eu a1 a7 _ D _ _).1 e0)))
  have dg : ∀ (D : I →₀ ℤ) (E : J →₀ ℤ), (D.sumElim E).degree = D.degree + E.degree := fun D E => Finsupp.sum_sumElim D E fun _ n => n
  refine ⟨I ⊕ J, Sum.elim v u, ⟨.inl P⟩, Sum.forall.2 ⟨c1, c3⟩, Sum.forall.2 ⟨a1, fun y => b1 _⟩, fun O h1 h2 => ?_, fun a z => ?_, D₀.degree - e, fun D => ?_⟩
  · by_cases c : t ∈ O
    · exact (a4 O h1 h2 c).elim fun x h => ⟨.inl x, h⟩
    · obtain ⟨y, rfl⟩ := b4 O h1 h2 ((O.mem_or_inv_mem t).resolve_left c)
      exact ⟨.inr ⟨y, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 c)⟩, rfl⟩
  · obtain ⟨D, d⟩ := exists_finsupp_valuation_eq_exp z (a5 a z)
    obtain ⟨E, d'⟩ := exists_finsupp_valuation_eq_exp (v := u) z (Set.toFinite _)
    have := eulerCharacteristic_eq_of_map_linearEquiv _ (e1 0 0) (by rw [riemannRochSpace_map_mulLeft c1 z d, riemannRochSpace_map_mulLeft c3 z d']; exact e1 D E)
    exact ⟨D.sumElim E, Sum.forall.2 ⟨d, d'⟩, by simp only [dg, map_sub, map_zero] at this ⊢; omega⟩
  · obtain ⟨⟨D, E⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective D
    have := (e1 D E).2.2
    change (D.sumElim E).degree - _ ≤ (finrank k (RiemannRochSpace₂ k _ (D.sumElim E)) : ℤ)
    rw [dg, show RiemannRochSpace₂ k (Sum.elim v u) (D.sumElim E) = RiemannRochSpace₂ k v D ⊓ RiemannRochSpace₂ k u E from Submodule.ext fun a => by
      rw [Submodule.mem_inf, mem_Ld_iff_valuation_le_exp c1, mem_Ld_iff_valuation_le_exp c3, mem_Ld_iff_valuation_le_exp (Sum.forall.2 ⟨c1, c3⟩)]; exact Sum.forall]
    rw [map_sub] at this; omega
end ProPGrothendieck.MarkedExtensions₂
