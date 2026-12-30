import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TensorProduct
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CyclicInduction
open HE HR
open InductionInGroup BrauerInductionTensorProduct
variable {G : Type} [Group G] (l : ℕ) [Fact l.Prime]
theorem root (q : ℕ) (hq : q.Prime) : ∃ z : (PadicAlgClosureIntegers₅ l)ˣ, orderOf z = q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgClosure₃ l) q
  have hi : IsIntegral ℤ_[l] z := IsIntegral.of_pow hq.pos (by rw [hz.pow_eq_one]; exact isIntegral_one)
  have h2 : IsPrimitiveRoot (⟨z, hi⟩ : PadicAlgClosureIntegers₅ l) q := IsPrimitiveRoot.of_map_of_injective (f := (PadicAlgClosureIntegers₅ l).val) hz Subtype.val_injective
  exact ⟨_, (h2.isUnit_unit hq.ne_zero).eq_orderOf.symm⟩
theorem ps0 {Q : Type} [Group Q] [Finite Q] [Group.IsNilpotent Q] (U : Subgroup Q) (hU : U ≠ ⊤) :
    ∃ φ : Q →* (PadicAlgClosureIntegers₅ l)ˣ, U ≤ φ.ker ∧ φ.ker.index.Prime := by
  obtain ⟨M, hM, hl⟩ := (eq_top_or_exists_le_coatom U).resolve_left hU
  have := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hM
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (n := Nat.card (Q ⧸ M)) (fun h => hM.1 (Subgroup.index_eq_one.1 h))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
  have h1 : Subgroup.zpowers x = ⊤ := by
    have : (Subgroup.zpowers x).comap (QuotientGroup.mk' M) = ⊤ := by
      refine hM.2 _ (lt_of_le_of_ne (QuotientGroup.le_comap_mk' _ _) fun h => ?_)
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M x
      have : y ∈ M := by rw [h]; exact Subgroup.mem_zpowers _
      rw [show QuotientGroup.mk' M y = 1 from (QuotientGroup.eq_one_iff _).2 this, orderOf_one] at hx
      exact hq.one_lt.ne hx
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective M) this
  have h2 : Nat.card (Q ⧸ M) = q := by rw [← hx, ← Nat.card_zpowers, h1, Subgroup.card_top]
  obtain ⟨z, hz⟩ := root l q hq
  let e := mulEquivOfPrimeCardEq h2 ((Nat.card_zpowers z).trans hz)
  have : (((Subgroup.zpowers z).subtype.comp e.toMonoidHom).comp (QuotientGroup.mk' M)).ker = M := by
    ext a; simp [MonoidHom.mem_ker]
  exact ⟨_, this.symm ▸ hl, by rw [this, Subgroup.index, h2]; exact hq⟩
theorem cyc {O : Type} [CommRing O] [IsDomain O] {z : O} {q : ℕ} (hq : 0 < q) (h : IsPrimitiveRoot z q) :
    1 - X ^ q = ∏ i ∈ Finset.range q, (1 - C (z ^ i) * X : O[X]) := by
  have h' : IsPrimitiveRoot (C z) q := h.map_of_injective C_injective
  have := congrArg (eval 1) (X_pow_sub_C_eq_prod h' hq (α := (X : O[X])) rfl)
  simpa [eval_prod] using this
theorem ig_ker_eq_prod_of_index_prime (φ : G →* (PadicAlgClosureIntegers₅ l)ˣ) (hq : φ.ker.index.Prime) (g : G) :
    ig φ.ker (fun _ => (1 - C 1 * X : (PadicAlgClosureIntegers₅ l)[X])) g = ∏ i ∈ Finset.range φ.ker.index, (1 - C ((φ g : PadicAlgClosureIntegers₅ l) ^ i) * X) := by
  have : φ.ker.FiniteIndex := ⟨hq.ne_zero⟩
  obtain ⟨ι, _, y, m, h1, -, h2, h3⟩ := exists_inducedFactor_eq_prod_expand φ.ker g
  have hm : ∀ i, m i = orderOf (φ g) := fun i => by
    have : ∀ k, m i ∣ k ↔ orderOf (φ g) ∣ k := fun k => by
      rw [h1.2.2, MonoidHom.mem_ker, orderOf_dvd_iff_pow_eq_one, map_mul, map_mul, mul_right_comm, ← map_mul,
        inv_mul_cancel, map_one, one_mul, map_pow]
    exact Nat.dvd_antisymm ((this _).2 dvd_rfl) ((this _).1 dvd_rfl)
  rw [h3]
  simp only [hm, Finset.sum_const, Finset.prod_const, smul_eq_mul, map_sub, map_one, one_mul, expand_X] at h2 ⊢
  rcases (Nat.dvd_prime hq).1 (Dvd.intro_left _ h2) with h | h
  · rw [h, mul_one] at h2
    rw [h, h2, orderOf_eq_one_iff.1 h]; simp
  · rw [h] at h2
    rw [h, (mul_eq_right₀ hq.ne_zero).1 h2, pow_one]
    exact cyc hq.pos (IsPrimitiveRoot.coe_units_iff.2 (h ▸ IsPrimitiveRoot.orderOf _))
theorem ps {N H' H : Subgroup G} [N.FiniteIndex] (h1 : N ≤ H') (h2 : H' ≤ H) (h3 : H' ≠ H) (hn : IsNilpotentSubquotient N H) :
    ∃ (M : Subgroup G) (μ : G → PadicAlgClosureIntegers₅ l), H' ≤ M ∧ M ≤ H ∧ (M.relIndex H).Prime ∧ IsMultiplicativeOn₄ H (o1 μ) ∧ (∀ g ∈ H, μ g ^ M.relIndex H = 1) ∧
    (∀ g ∈ N, μ g = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] d d' (f : MatrixValuedFunction G R d) (W : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H f → IsMultiplicativeOn₄ H W → ∀ g : H,
      ik M H (k2 f W) g = ∏ i ∈ Finset.range (M.relIndex H), k2 (sc (fun g => algebraMap _ R ((μ ^ i) g)) f) W g := by
  obtain ⟨_, _⟩ := hn.out
  let π := QuotientGroup.mk' (N.subgroupOf H)
  have hs := QuotientGroup.mk'_surjective (N.subgroupOf H)
  obtain ⟨ψ, hU, hq⟩ := ps0 l ((H'.subgroupOf H).map π) (fun h => h3 (le_antisymm h2 (by
    rw [← Subgroup.subgroupOf_eq_top, ← Subgroup.comap_map_eq_self (f := π) (H := H'.subgroupOf H), h, Subgroup.comap_top]
    rw [QuotientGroup.ker_mk']; exact Subgroup.subgroupOf_mono _ h1)))
  rw [← Subgroup.index_comap_of_surjective _ hs, MonoidHom.comap_ker] at hq
  rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker] at hU
  generalize ψ.comp π = φ at hq hU
  have e : (φ.ker.map H.subtype).subgroupOf H = φ.ker := Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  let μ : G → PadicAlgClosureIntegers₅ l := fun g => if h : g ∈ H then φ ⟨g, h⟩ else 0
  have hμ : ∀ g : H, μ g = φ g := fun g => dif_pos g.2
  have hl : H' ≤ φ.ker.map H.subtype := fun g h => ⟨⟨g, h2 h⟩, hU h, rfl⟩
  refine ⟨φ.ker.map H.subtype, μ, hl, Subgroup.map_subtype_le _, ?_⟩
  rw [Subgroup.relIndex, e]
  refine ⟨hq, isMultiplicativeOn_rankOne_iff.2 ⟨(hμ 1).trans (by simp), fun a ha b hb => ?_⟩, fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [hμ ⟨a, ha⟩, hμ ⟨b, hb⟩, ← Units.val_mul, ← map_mul]; exact hμ (⟨a, ha⟩ * ⟨b, hb⟩)
  · rw [hμ ⟨g, h⟩, ← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.1 (Subgroup.pow_index_mem _ _), Units.val_one]
  · rw [hμ ⟨g, h2 (h1 h)⟩, MonoidHom.mem_ker.1 (hU (x := ⟨g, h2 (h1 h)⟩) (h1 h)), Units.val_one]
  intro R _ _ d d' f W hf hW g
  have := Subgroup.finiteIndex_of_le (h1.trans hl)
  have h4 := det_kronecker_inducedFactor (φ.ker.map H.subtype) hf hW (fun _ => (1 : PadicAlgClosureIntegers₅ l)) g
  have h5 : sc (fun _ : G => algebraMap (PadicAlgClosureIntegers₅ l) R 1) f = f := by funext x; simp [sc]
  rw [h5, ik_eq_ig_subgroupOf, e] at h4
  simp only [k1_o1] at h4
  rw [← h4, ig_ker_eq_prod_of_index_prime l φ hq, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← th_lin, ← hμ]; rfl

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CyclicInduction
