import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IndexAndDegree
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)}
variable (H : PlacesAboveFinite X T) {g g' : ExtendedMatrixFamily X k}
include H

theorem exists_approx_at_place_small_elsewhere {V} (hV : ¬ liesOverSet X T V) (D : B.HDiv X.kb X.L) (hD : ∀ W, ¬ liesOverSet X T W → 0 ≤ D W) (o : X.L) (ho : o ∈ V.1) : ∃ b ∈ RegularFunctionsOff X T,
    (∀ t, B.IsUnif V t → V.1.valuation (o - b) ≤ V.1.valuation t ^ D V) ∧
    ∀ W, ¬ liesOverSet X T W → W ≠ V → ∀ t, B.IsUnif W t → W.1.valuation b ≤ W.1.valuation t ^ D W := by
  have := H.fin
  obtain ⟨V₀, h0⟩ := H.ex
  obtain ⟨b, hb⟩ := adelic_strong_approximation H.F V₀ D (fun W => if W = V then o else 0)
    ((Set.finite_singleton V).subset fun W hW => by by_contra e; exact hW (by rw [if_neg (show W ≠ V from e)]; exact zero_mem _))
  have h1 := fun W (hW : ¬ liesOverSet X T W) => hb W (by rintro rfl; exact hW h0)
  refine ⟨b, mem_ar_iff_not_oT.2 fun W hW => ?_, by simpa using h1 V hV, fun W hW e => by simpa [e] using h1 W hW⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F W
  have h2 := (W.1.valuation_le_one_iff _).1 ((h1 W hW t ht).trans (by simpa using FunctionFieldLFunctionRoots.valuation_zpow_anti_of_isUnif ht (hD W hW)))
  by_cases e : W = V
  · subst e; simpa using sub_mem ho h2
  · simpa [e] using h2

theorem infinite_affineRing : Infinite (RegularFunctionsOff X T) := by
  by_cases h : ∃ V, ¬ liesOverSet X T V
  · obtain ⟨V, hV⟩ := h
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
    obtain ⟨b, hb, h1, -⟩ := exists_approx_at_place_small_elsewhere H hV (Finsupp.single V 2) (fun W _ => Finsupp.single_nonneg.2 (by norm_num) W) t (PadicSections.H.LNormB_mem V ht)
    have h2 : V.1.valuation b = V.1.valuation t := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap]
      exact (h1 t ht).trans_lt (by simpa using FunctionFieldLFunctionRoots.valuation_zpow_strictAnti_of_isUnif ht (show (1 : ℤ) < 2 by norm_num))
    refine Infinite.of_injective (fun n : ℕ => (⟨b, hb⟩ : RegularFunctionsOff X T) ^ n) fun m n e => ?_
    have := congrArg (fun y : RegularFunctionsOff X T => V.1.valuation y.1) e
    simp only [SubmonoidClass.coe_pow, map_pow, h2] at this
    rw [← zpow_natCast, ← zpow_natCast, PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff ht] at this
    exact_mod_cast this
  · obtain ⟨x, hx, -⟩ := H.F.2.1
    exact Infinite.of_injective (fun p : X.kb[X] => (⟨aeval x p, mem_ar_iff_not_oT.2 fun V hV => (h ⟨V, hV⟩).elim⟩ : RegularFunctionsOff X T))
      fun p q e => transcendental_iff_injective.1 hx (congrArg Subtype.val e)

theorem exists_finset_smul_mem_of_ix_eq (n : ℕ) (hn : n ≠ 0) : ∃ S : Finset X.Lˣ, ∀ M' M : AffineRingSubmodule X T k, ix X T M' M = n → ∃ a ∈ S, (a : X.L) ∈ RegularFunctionsOff X T ∧ ∀ v ∈ M, (a : X.L) • v ∈ M' := by
  have := infinite_affineRing H
  let e := Infinite.natEmbedding (RegularFunctionsOff X T)
  refine ⟨(Finset.univ.image fun p : Fin (n ^ n + 1) × Fin (n ^ n + 1) => (e p.1 - e p.2 : X.L)).preimage Units.val Units.val_injective.injOn, fun M' M h => ?_⟩
  let Q := M ⧸ M'.submoduleOf M
  have hQ : Nat.card Q = n := h
  have : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ hn)
  have := Fintype.ofFinite Q
  obtain ⟨i, j, hij, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (i : Fin (n ^ n + 1)) (q : Q) => e i • q)
    (by rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hQ]; omega)
  have h0 : (e i - e j : X.L) ≠ 0 := fun c => hij (Fin.ext (e.injective (Subtype.ext (sub_eq_zero.1 c))))
  refine ⟨Units.mk0 _ h0, Finset.mem_preimage.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩), (e i - e j).2, fun v hv => ?_⟩
  have h3 := sub_eq_zero.2 (congrFun h2 (Submodule.Quotient.mk ⟨v, hv⟩))
  rw [← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h3
  exact h3

theorem exists_eq_familyModule_of_smul_mem (hg : IsAdelicFamily g) {M : AffineRingSubmodule X T k} (hM : M ≤ FamilyModule T g) {a : X.Lˣ} (ha : (a : X.L) ∈ RegularFunctionsOff X T) (h : ∀ v ∈ FamilyModule T g, (a : X.L) • v ∈ M) :
    ∃ g', IsAdelicFamily g' ∧ (∀ V, liesOverSet X T V → g' V = g V) ∧ M = FamilyModule T g' := by
  have := H.fin
  obtain ⟨D, hD⟩ := (FunctionFieldLFunctionRoots.base_holds _ _ H.F).2.2.2.2.1 _ a.ne_zero
  have ha' := mem_ar_iff_not_oT.1 ha
  have key : ∀ V, ¬ liesOverSet X T V → ∀ m ∈ M, ∀ o ∈ V.1, ∃ m' ∈ M, o • m - m' ∈ ColumnLattice V (sc k a * g V) ∧
      ∀ W, ¬ liesOverSet X T W → W ≠ V → m' ∈ ColumnLattice W (sc k a * g W) := fun V hV m hm o ho => by
    obtain ⟨b, hb, h1, h2⟩ := exists_approx_at_place_small_elsewhere H hV D (fun W hW => by
      obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F W
      rw [← PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht, ← hD W t ht, zpow_zero, W.1.valuation_le_one_iff]; exact ha' W hW) o ho
    refine ⟨b • m, M.smul_mem ⟨b, hb⟩ hm, ?_, fun W hW e => ?_⟩
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
      rw [← sub_smul]; exact smul_mem_columnLattice_sc_mul_of_valuation_le (hD V t ht ▸ h1 t ht) (hM hm V hV)
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F W
      exact smul_mem_columnLattice_sc_mul_of_valuation_le (hD W t ht ▸ h2 W hW e t ht) (hM hm W hW)
  have k2 : ∀ V, ∃ c : G X k, (liesOverSet X T V ∨ D V = 0 → c = g V) ∧ (¬ liesOverSet X T V → ∀ w, w ∈ ColumnLattice V c ↔
      ∃ m ∈ M, w - m ∈ ColumnLattice V (sc k a * g V) ∧ ∀ W, ¬ liesOverSet X T W → W ≠ V → m ∈ ColumnLattice W (sc k a * g W)) := fun V => by
    by_cases hV : liesOverSet X T V
    · exact ⟨g V, fun _ => rfl, fun c => (c hV).elim⟩
    let N : Submodule V.1 (Fin k → X.L) :=
      { carrier := {w | ∃ m ∈ M, w - m ∈ ColumnLattice V (sc k a * g V) ∧ ∀ W, ¬ liesOverSet X T W → W ≠ V → m ∈ ColumnLattice W (sc k a * g W)}
        add_mem' := fun ⟨m, h1, h2, h3⟩ ⟨m', h1', h2', h3'⟩ => ⟨m + m', add_mem h1 h1', by rw [add_sub_add_comm]; exact add_mem h2 h2',
          fun W hW e => add_mem (h3 W hW e) (h3' W hW e)⟩
        zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
        smul_mem' := fun o w ⟨m, h1, h2, _⟩ => by
          obtain ⟨m', h4, h5, h6⟩ := key V hV m h1 o o.2
          refine ⟨m', h4, ?_, h6⟩
          have := add_mem (Submodule.smul_mem _ o h2) h5
          rw [smul_sub] at this
          exact (sub_add_sub_cancel (o • w) (o • m) m') ▸ this }
    have n1 : N ≤ ColumnLattice V (g V) := fun w ⟨m, h1, h2, _⟩ => by simpa using add_mem (columnLattice_scalar_mul_le (ha' V hV) h2) (hM h1 V hV)
    have n2 : ColumnLattice V (sc k a * g V) ≤ N := fun w hw => ⟨0, zero_mem _, by simpa using hw, by simp⟩
    by_cases h0 : D V = 0
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
      exact ⟨g V, fun _ => rfl, fun _ w => ⟨fun hw => n2 (columnLattice_le_sc_mul_of_valuation_eq_one (by rw [hD V t ht, h0, zpow_zero]) hw), fun hw => n1 hw⟩⟩
    have := PadicSections.H.place_isDiscreteValuationRing₂ H.F V
    obtain ⟨c, hc⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top H.F N (columnLattice_fg.of_le n1) (eq_top_iff.2 (span_columnLattice_eq_top.ge.trans (Submodule.span_mono n2)))
    exact ⟨c, fun e => (e.elim hV h0).elim, fun _ w => hc ▸ Iff.rfl⟩
  choose c h1 h2 using k2
  refine ⟨c, (hg.union D.support.finite_toSet).subset fun V hV => ?_, fun V hV => h1 V (Or.inl hV), le_antisymm (fun m hm V hV => ?_) fun v hv => ?_⟩
  · by_cases h0 : D V = 0
    · exact Or.inl (by rw [Set.mem_ofPred_eq, ← h1 V (Or.inr h0)]; exact hV)
    · exact Or.inr (by simpa using h0)
  · simpa using (h2 V hV _).2 (key V hV m hm 1 (one_mem _))
  choose! m m1 m2 m3 using fun V hV => (h2 V hV v).1 (hv V hV)
  let S := D.support.filter fun V => ¬ liesOverSet X T V
  have hS : ∀ V ∈ S, ¬ liesOverSet X T V := fun V hV => (Finset.mem_filter.1 hV).2
  have := h ((a : X.L)⁻¹ • (v - ∑ V ∈ S, m V)) fun W hW => by
    rw [← smul_mem_columnLattice_sc_mul_iff (a := a), smul_inv_smul₀ a.ne_zero]
    by_cases e : W ∈ S
    · rw [← Finset.add_sum_erase _ _ e, ← sub_sub]
      exact sub_mem (m2 W hW) (sum_mem fun V hV => m3 V (hS V (Finset.mem_of_mem_erase hV)) W hW (Finset.ne_of_mem_erase hV).symm)
    · have h0 : D W = 0 := by simpa [S, hW] using e
      obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F W
      exact sub_mem (columnLattice_le_sc_mul_of_valuation_eq_one (by rw [hD W t ht, h0, zpow_zero]) (h1 W (Or.inr h0) ▸ hv W hW))
        (sum_mem fun V hV => m3 V (hS V hV) W hW (by rintro rfl; exact e hV))
  rw [smul_inv_smul₀ a.ne_zero] at this
  simpa using add_mem this (sum_mem fun V hV => m1 V (hS V hV) : ∑ V ∈ S, m V ∈ M)

theorem exists_eq_familyModule_of_index_ne_zero (hg : IsAdelicFamily g) {M : AffineRingSubmodule X T k} (hM : M ≤ FamilyModule T g) (h : ix X T M (FamilyModule T g) ≠ 0) :
    ∃ g', IsAdelicFamily g' ∧ (∀ V, liesOverSet X T V → g' V = g V) ∧ M = FamilyModule T g' := by
  obtain ⟨S, hS⟩ := exists_finset_smul_mem_of_ix_eq (k := k) H _ h
  obtain ⟨a, -, h1, h2⟩ := hS _ _ rfl
  exact exists_eq_familyModule_of_smul_mem H hg hM h1 h2

theorem isAdelicFamily_ite (hg : IsAdelicFamily g) (u : ExtendedMatrixFamily X k) : IsAdelicFamily fun V => if liesOverSet X T V then u V else g V :=
  (H.ft.union hg).subset fun V hV => by
    by_cases c : liesOverSet X T V
    · exact Or.inl c
    · exact Or.inr (by simpa [c] using hV)

theorem finite_submodules_of_index (hg : IsAdelicFamily g) {n : ℕ} (hn : n ≠ 0) : {M | M ≤ FamilyModule T g ∧ ix X T M (FamilyModule T g) = n}.Finite := by
  have := H.fin
  obtain ⟨S, hS⟩ := exists_finset_smul_mem_of_ix_eq (k := k) H _ hn
  refine (S.finite_toSet.biUnion (t := fun a : X.Lˣ => {M | (a : X.L) ∈ RegularFunctionsOff X T ∧ M ≤ FamilyModule T g ∧ ∀ v ∈ FamilyModule T g, (a : X.L) • v ∈ M}) fun a _ => ?_).subset
    fun M hM => by obtain ⟨a, h0, h1, h2⟩ := hS _ _ hM.2; exact Set.mem_biUnion h0 ⟨h1, hM.1, h2⟩
  by_cases ha : (a : X.L) ∈ RegularFunctionsOff X T
  swap
  · simp [ha]
  have hu := isAdelicFamily_ite H (B2.adelic_mul (isAdelicFamily_const H.F (sc k a)) hg) g
  set u : ExtendedMatrixFamily X k := fun V => if liesOverSet X T V then g V else (cst (sc k a) * g : ExtendedMatrixFamily X k) V with hu'
  have h1 : ∀ V, ¬ liesOverSet X T V → u V = sc k a * g V := fun V hV => if_neg hV
  obtain ⟨d, hd⟩ := exists_isDeg H.F (B2.adelic_mul (isAdelicFamily_inv₂ hg) hu)
  have h2 := (ix_familyModule_eq_card_pow_deg H hg hu (fun V hV => (if_pos hV).symm) (fun v hv V hV => columnLattice_scalar_mul_le (mem_ar_iff_not_oT.1 ha V hV) (h1 V hV ▸ hv V hV)) hd).2
  let N := (FamilyModule T u).submoduleOf (FamilyModule T g)
  have : Finite (FamilyModule T g ⧸ N) := Nat.finite_of_card_ne_zero (h2.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
  refine (Set.finite_range fun Y : Submodule (RegularFunctionsOff X T) (FamilyModule T g ⧸ N) => (Y.comap N.mkQ).map (FamilyModule T g).subtype).subset fun M hM => ?_
  refine ⟨(M.submoduleOf _).map N.mkQ, ?_⟩
  simp only [Submodule.comap_map_mkQ]
  rw [sup_eq_right.2, Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.2 hM.2.1]
  intro v hv
  have := hM.2.2 ((a : X.L)⁻¹ • v.1) fun V hV => by
    rw [← smul_mem_columnLattice_sc_mul_iff (a := a), smul_inv_smul₀ a.ne_zero, ← h1 V hV]; exact hv V hV
  rwa [smul_inv_smul₀ a.ne_zero] at this

theorem isModuleOfFamily_standardModule (s : Kˣ) : IsModuleOfFamily X T s (fun V => if liesOverSet X T V then io X (sc k s) else 1) (M0 X T k) := by
  refine ⟨isAdelicFamily_ite H (g := 1) (B2.ad_of_forall_mem_Kx fun _ => one_mem _) _, fun V hV => if_pos hV, fun v => ?_⟩
  simp only [mem_standardModule_iff, mem_ar_iff_not_oT]
  exact ⟨fun h V hV i => by simpa [hV] using h i V hV, fun h i V hV => by simpa [hV] using h V hV i⟩

omit H in
theorem adelesAndModules_of_constantExtension : E0 → AdelicFamilyFactOverPlaceSet := by
  intro h ka K _ _ _ X _ _ _ k hX _ T s hT
  have H := placesAboveFinite_of_nonempty h hX hT
  refine ⟨fun g hg e => ⟨_, mo_iff_ad_and_eq_familyModule.2 ⟨hg, e, rfl⟩, fun M hM => (mo_iff_ad_and_eq_familyModule.1 hM).2.2⟩, fun M h1 h2 => ?_, isModuleOfFamily_standardModule H s, fun g g' M M' h1 h2 => ?_⟩
  · obtain ⟨a, b, c⟩ := mo_iff_ad_and_eq_familyModule.1 (isModuleOfFamily_standardModule (k := k) H s)
    rw [c] at h1 h2
    obtain ⟨g, a', b', c'⟩ := exists_eq_familyModule_of_index_ne_zero H a h1 h2
    exact ⟨g, mo_iff_ad_and_eq_familyModule.2 ⟨a', fun V hV => (b' V hV).trans (b V hV), c'⟩⟩
  obtain ⟨a, b, rfl⟩ := mo_iff_ad_and_eq_familyModule.1 h1
  obtain ⟨a', b', rfl⟩ := mo_iff_ad_and_eq_familyModule.1 h2
  refine ⟨?_, fun d h3 hd => ix_familyModule_eq_card_pow_deg H a a' (fun V hV => (b V hV).trans (b' V hV).symm) h3 hd⟩
  rw [familyModule_le_iff H a a']
  refine ⟨fun h V => ?_, fun h V _ => columnLattice_le_iff_isIntegralAtPlace.2 (h V)⟩
  by_cases hV : liesOverSet X T V
  · exact columnLattice_le_iff_isIntegralAtPlace.1 (by rw [b V hV, b' V hV])
  · exact columnLattice_le_iff_isIntegralAtPlace.1 (h V hV)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
