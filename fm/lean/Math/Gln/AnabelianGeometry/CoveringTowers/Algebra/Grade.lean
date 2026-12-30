import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularFamily

set_option autoImplicit false

universe u v

namespace MainClauses.AnabelianReciprocity.Tower

open RingTheory.Sequence CategoryTheory Abelian

variable {R : Type u} [CommRing R] {ι : Type v} {x : ι → R} {I : Ideal R}

theorem IsRegularFamily.option (hx : IsRegularFamily R x) {z : R}
    (hz : ∀ (s : Finset ι) (r : R), z * r ∈ Ideal.span (x '' s) → r ∈ Ideal.span (x '' s)) :
    IsRegularFamily R fun o : Option ι => o.elim z x := by
  rw [isRegularFamily_self_iff] at hx ⊢
  intro t o ho r
  by_cases ht : none ∈ t
  · have : (fun o : Option ι => o.elim z x) '' t = insert z (x '' t.eraseNone) := by
      ext; simp [Option.exists, ht, eq_comm]
    obtain _ | i := o
    · exact (ho ht).elim
    simp only [this, Ideal.mem_span_insert, Option.elim_some]
    rintro ⟨a, j, hj, e⟩
    classical
    have ha := hz (insert i t.eraseNone) a
    simp only [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at ha
    obtain ⟨b, j', hj', rfl⟩ := ha ⟨r, -j, neg_mem hj, by linear_combination -e⟩
    refine ⟨b, r - b * z, hx _ i (by simpa using ho) _ ?_, by ring⟩
    convert add_mem hj (Ideal.mul_mem_left _ z hj') using 1
    linear_combination e
  · have : (fun o : Option ι => o.elim z x) '' t = x '' t.eraseNone := by
      ext; simp [Option.exists, ht]
    rw [this]
    obtain _ | i := o
    exacts [hz _ r, hx _ i (by simpa using ho) r]

namespace Grade

theorem range_comp_val {α : Type*} (x : ι → α) (s : Finset ι) :
    Set.range (x ∘ (Subtype.val : s → ι)) = x '' s := by
  ext; simp

theorem ofList_map_toList [Fintype ι] (x : ι → R) :
    Ideal.ofList (Finset.univ.toList.map x) = Ideal.span (Set.range x) := by
  simp [Ideal.ofList, Set.range]

variable [IsNoetherianRing R]

theorem exists_nonZeroDivisor [Finite ι] (J : ι → Ideal R)
    (h : ∀ i r, (∀ a ∈ I, a * r ∈ J i) → r ∈ J i) : ∃ z ∈ I, ∀ i r, z * r ∈ J i → r ∈ J i := by
  classical
  have : Subsingleton (R ⧸ I →ₗ[R] ∀ i, R ⧸ J i) := by
    refine subsingleton_of_forall_eq 0 fun f => LinearMap.ext fun m => funext fun i => ?_
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (f m i)
    refine hr.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (h i r fun a ha => ?_))
    rw [← smul_eq_mul, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hr,
      ← Pi.smul_apply, ← map_smul, Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge ha),
      map_zero, Pi.zero_apply]
  obtain ⟨z, hz, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 this
  exact ⟨z, Ideal.annihilator_quotient.le hz, fun i r => mem_of_isSMulRegular_quotient_of_smul_mem
    (hreg.of_injective (LinearMap.single R (fun i => R ⧸ J i) i)
      (Pi.single_injective (M := fun i => R ⧸ J i) i))⟩

theorem exists_isSMulRegular_of_ext (N M : ModuleCat.{u} R) [Module.Finite R N] [Module.Finite R M]
    {l : List R} (hl : IsWeaklyRegular M l) (h : ∀ i ≤ l.length, Subsingleton (Ext N M i)) :
    ∃ a ∈ Module.annihilator R N, IsSMulRegular (M ⧸ Ideal.ofList l • (⊤ : Submodule R M)) a := by
  induction l generalizing M with
  | nil =>
    have := h 0 le_rfl
    obtain ⟨a, ha, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.1
      ((Ext.addEquiv₀ (X := N) (Y := M)).trans ModuleCat.homAddEquiv).symm.subsingleton
    exact ⟨a, ha, ((Submodule.quotEquivOfEqBot _ (by simp)).isSMulRegular_congr a).2 hreg⟩
  | cons b l ih =>
    rw [isWeaklyRegular_cons_iff] at hl
    obtain ⟨a, ha, hreg⟩ := ih (.of R (QuotSMulTop b M)) hl.2 fun i hi => by
      have h₁ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (h i (hi.trans l.length.le_succ))
      have h₂ := AddCommGrpCat.isZero_of_iff_subsingleton.2 (h (i + 1) (Nat.succ_le_succ hi))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        (Ext.covariant_sequence_exact₃' N hl.1.smulShortComplex_shortExact i (i + 1) rfl)
        (h₁.eq_zero_of_src _) (h₂.eq_zero_of_tgt _)
    exact ⟨a, ha,
      ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M b l).isSMulRegular_congr a).2 hreg⟩

variable [Fintype ι]

theorem mem_span_of_mul_mem {n : ℕ} {y : Fin n → R} (hx : IsRegularFamily R x)
    (hy : IsRegularFamily R y) (hI : ∀ k, y k ∈ I) (hn : Fintype.card ι < n) {r : R}
    (hr : ∀ a ∈ I, a * r ∈ Ideal.span (Set.range x)) : r ∈ Ideal.span (Set.range x) := by
  obtain rfl | hlt := eq_top_or_lt_top I
  · simpa using hr 1 trivial
  have hreg : IsRegular R (Finset.univ.toList.map y) := by
    refine ⟨hy.isWeaklyRegular (Finset.nodup_toList _), ?_⟩
    rw [ofList_map_toList, smul_eq_mul, Ideal.mul_top]
    exact ((Ideal.span_le.2 (Set.range_subset_iff.2 hI)).trans_lt hlt).ne'
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular I (.of R (R ⧸ I))
    (by rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]) (.of R R)
    (by simpa using hlt) _ (by simpa using hI) hreg
  obtain ⟨a, ha, h⟩ := exists_isSMulRegular_of_ext (.of R (R ⧸ I)) (.of R R)
    (hx.isWeaklyRegular Finset.univ.nodup_toList) fun i hi => hext i (by simp at hi ⊢; omega)
  have := mem_of_isSMulRegular_quotient_of_smul_mem h (x := r)
  simp only [ofList_map_toList, smul_eq_mul, Ideal.mul_top] at this
  exact this (hr a (Ideal.annihilator_quotient.le ha))

theorem exists_extension (hx : IsRegularFamily R x) (n : ℕ)
    (h : ∀ (κ : Type v) [Fintype κ] (y : κ → R), IsRegularFamily R y →
      Fintype.card κ < Fintype.card ι + n →
      ∀ r, (∀ a ∈ I, a * r ∈ Ideal.span (Set.range y)) → r ∈ Ideal.span (Set.range y)) :
    ∃ y : Fin n → R, (∀ i, y i ∈ I) ∧ IsRegularFamily R (Sum.elim x y) := by
  induction n with
  | zero =>
    refine ⟨0, finZeroElim, ?_⟩
    convert hx.comp (Equiv.sumEmpty ι (Fin 0)).injective using 1
    ext (i | i)
    exacts [rfl, i.elim0]
  | succ n ih =>
    obtain ⟨y, hI, hy⟩ := ih fun κ _ y hy hκ => h κ y hy (by omega)
    obtain ⟨z, hz, hreg⟩ := exists_nonZeroDivisor (I := I)
      (fun s : Finset (ι ⊕ Fin n) => Ideal.span (Sum.elim x y '' s)) fun s => by
        rw [← range_comp_val]
        exact h s _ (hy.comp Subtype.val_injective)
          (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
    let f : ι ⊕ Fin (n + 1) → Option (ι ⊕ Fin n) :=
      Sum.elim (fun i => some (.inl i)) (Fin.cases none fun i => some (.inr i))
    have hf : Function.LeftInverse (fun o => o.elim (.inr 0) (Sum.map id Fin.succ)) f :=
      Sum.rec (fun _ => rfl) (Fin.cases rfl fun _ => rfl)
    refine ⟨Fin.cases z y, Fin.cases hz hI, ?_⟩
    convert (hy.option hreg).comp hf.injective using 1
    exact funext (Sum.rec (fun _ => rfl) (Fin.cases rfl fun _ => rfl))

end Grade

end MainClauses.AnabelianReciprocity.Tower
