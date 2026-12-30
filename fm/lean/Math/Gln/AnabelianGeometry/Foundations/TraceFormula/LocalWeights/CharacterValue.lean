import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.RelativeIndex
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}
variable {c I J : NonUnitalMatrixSubalgebra ka K k} {Om : Type} [Field Om]

theorem commute_of_mem_JJ (hc : ∀ a ∈ c, ∀ b ∈ c, Commute a b) {g h : G X k} (hg : g ∈ OnePlusExtendedSubalgebra X c) (hh : h ∈ OnePlusExtendedSubalgebra X c) : Commute g h := by
  induction hg using Subgroup.closure_induction with
  | one => exact Commute.one_left _
  | mul a b _ _ ha hb => exact ha.mul_left hb
  | inv a _ ha => exact ha.inv_left
  | mem g hg =>
    induction hh using Subgroup.closure_induction with
    | one => exact Commute.one_right _
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
    | mem h hh =>
      replace hg : g.val - 1 ∈ ConstantExtensionSpan X c := hg
      replace hh : h.val - 1 ∈ ConstantExtensionSpan X c := hh
      have := lie_commutator_mem_of_mem_constantExtensionSpan (X := X) (W := ⊥) (k := k) (S := c) (T := c) (fun a ha b hb => by rw [(hc a ha b hb).eq, sub_self, map_zero]; exact zero_mem _) hg hh
      refine Units.ext (sub_eq_zero.1 ?_)
      rw [← (Submodule.mem_bot _).1 this, Units.val_mul, Units.val_mul]; noncomm_ring

theorem exists_one_add_mem_JJ_norm_eq_io (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) (hle : c ≤ J) (hc : ∀ a ∈ c, ∀ b ∈ c, Commute a b) {y} (hy : y ∈ ConstantExtensionSpan X c) :
    ∃ g ∈ OnePlusExtendedSubalgebra X c, g.val = 1 + y ∧ ∃ γ ∈ OnePlusExtendedSubalgebra (one ka K) J, TwistedNorm₃ X g = io X γ := by
  obtain ⟨g, e⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan H hJ.2.1 (constantExtensionSpan_mono hle hy)
  have hg : g ∈ OnePlusExtendedSubalgebra X c := mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (e ▸ hy)
  have hn : TwistedNorm₃ X g ∈ OnePlusExtendedSubalgebra X c := nm_mem_of_stable (fun _ h => tg_mem_JJ H.ok h) hg _
  obtain ⟨γ, hγ⟩ := exists_io_eq_of_tg_fixed H (g := TwistedNorm₃ X g) (mul_left_cancel (a := g) (by
    rw [(commute_of_mem_JJ hc hg hn).eq, TwistedNorm₃, (mul_map_nm_eq_and_nm_map_comm _ g).1, iterate_tg_degree_eq_self H]))
  exact ⟨g, hg, by rw [← e, add_sub_cancel], γ, mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ (hγ ▸ onePlusExtendedSubalgebra_mono hle hn), hγ.symm⟩

theorem sum_twist_sub_one_eq_matrixGaloisTrace (g : G X k) : ∑ a ∈ Finset.range X.n, (((tg X)^[a] g).val - 1) = MatrixGaloisTrace X (g.val - 1) := by
  refine Finset.sum_congr rfl fun a ha => ?_
  clear ha
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tg_val_sub_one, ih]

theorem sub_one_sub_matrixGaloisTrace_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) {S : Set (Matrix (Fin k) (Fin k) K)} (hS : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ S)
    {g : G X k} (hg : g ∈ OnePlusExtendedSubalgebra X I) : (TwistedNorm₃ X g).val - 1 - MatrixGaloisTrace X (g.val - 1) ∈ ConstantExtensionSpan X S := by
  rw [← sum_twist_sub_one_eq_matrixGaloisTrace, TwistedNorm₃]
  induction X.n with
  | zero => simp [nm]
  | succ n ih =>
    rw [nm_succ_eq_mul_iterate, mul_sub_one_eq_add_add_mul, Finset.sum_range_succ]
    convert add_mem ih (mul_mem_constantExtensionSpan_of_mul_mem hS (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI (nm_mem_of_stable (fun _ h => tg_mem_JJ H.ok h) hg n))
      (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI (iterate_mem_of_stable (fun _ h => tg_mem_JJ H.ok h) hg n))) using 1
    abel

theorem character_one_add_sum_eq_prod {Θ : GL (Fin k) K → Om} (h : Chr x N I J Θ) (hI : Nil x I) {A : Type} (s : Finset A) (g : A → GL (Fin k) K)
    (hg : ∀ u, (g u).val - 1 ∈ I) : ∀ w : GL (Fin k) K, w.val = 1 + ∑ u ∈ s, ((g u).val - 1) → Θ w = ∏ u ∈ s, Θ (g u) := by
  induction s using Finset.induction_on with
  | empty =>
    intro w e
    rw [show w = 1 from Units.ext (by simpa using e), Finset.prod_empty]
    exact h.1 _ ⟨one_mem _, fun t _ i j => by simp⟩
  | insert i s hi ih =>
    intro w e
    have hs : ∑ u ∈ s, ((g u).val - 1) ∈ I := sum_mem fun u _ => hg u
    obtain ⟨v, hv⟩ := exists_unit_eq_one_add_of_nil hI hs
    rw [Finset.prod_insert hi, ← ih v hv]
    refine h.2.2 _ (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (hg i)) _ (mem_onePlusExtendedSubalgebra_of_eq_one_add hv hs) _ ?_
    rw [e, hv, Finset.sum_insert hi]; abel

theorem commute_of_mem_nonUnital_adjoin_singleton (y : Matrix (Fin k) (Fin k) K) : ∀ a ∈ NonUnitalAlgebra.adjoin ka {y}, ∀ b ∈ NonUnitalAlgebra.adjoin ka {y}, Commute a b :=
  fun _ ha _ hb => NonUnitalAlgebra.commute_of_mem_adjoin_singleton_of_commute hb (NonUnitalAlgebra.commute_of_mem_adjoin_self ha).symm

variable {r r' : ℕ} {b : Fin r → Matrix (Fin k) (Fin k) K} {b' : Fin r' → Matrix (Fin k) (Fin k) K}
theorem exists_character_value_eq_prod (Om : Type) [Field Om] (H : LocalExtensionProperties X x t) (D : CoordinatedLocalData x t N c I J b b') {δ : G X k} {z : Fin r ⊕ Fin r' → X.kb}
    (hz : δ.val - ElementOfCoordinates X b b' z ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation (t ^ N)))) :
    ∃ g ∈ OnePlusExtendedSubalgebra X c, ∃ κ ∈ OnePlusExtendedSubalgebra X I, ∃ γ ∈ OnePlusExtendedSubalgebra (one ka K) J, ∃ γ' ∈ OnePlusExtendedSubalgebra (one ka K) J, δ = g * κ ∧ g.val = 1 + ExtendedConstantCombination X b (fun u => z (.inl u)) ∧ TwistedNorm₃ X g = io X γ ∧
      (io X γ').val - 1 = ∑ a ∈ Finset.range X.n, (((tg X)^[a] κ).val - 1) ∧ ∃ (h : Fin r' → G X k) (η : Fin r' → GL (Fin k) K),
      (∀ u, (h u).val = 1 + z (.inr u) • MatrixBaseChangeHom X (b' u) ∧ TwistedNorm₃ X (h u) = io X (η u)) ∧
      ∀ Θ : GL (Fin k) K → Om, Chr x N I J Θ → Θ γ' = ∏ u, Θ (η u) := by
  obtain ⟨hc, hi⟩ := extendedConstantCombination_le D
  obtain ⟨S, s1, s2, -, s4, s5⟩ := exists_subspace_forall_character_eq_one Om H.un D.hI D.hJ.2.1 hi D.mulMemIdeal
  obtain ⟨g, hg, e, γ, hγ, en⟩ := exists_one_add_mem_JJ_norm_eq_io H D.hJ hc D.commuteOfMem (extendedConstantCombination_mem_constantExtensionSpan (X := X) (A := (c : Set (Matrix (Fin k) (Fin k) K))) (b := b) D.hb.1 fun u => z (.inl u))
  have hle : ∀ u, NonUnitalAlgebra.adjoin ka {b' u} ≤ I := fun u => NonUnitalAlgebra.adjoin_le (Set.singleton_subset_iff.2 (D.hb'.1 u))
  choose h hh eh η _ eη using fun u => exists_one_add_mem_JJ_norm_eq_io H D.hI (hle u) (commute_of_mem_nonUnital_adjoin_singleton (b' u))
    (Submodule.smul_mem _ (z (.inr u)) (matrixBaseChangeHom_mem_constantExtensionSpan (X := X) (y := b' u) (NonUnitalAlgebra.subset_adjoin ka rfl)))
  have h1 : ∀ u, (η u).val - 1 - Algebra.trace ka X.kb (z (.inr u)) • b' u ∈ S := fun u => by
    have := sub_one_sub_matrixGaloisTrace_mem_constantExtensionSpan (S := (S : Set (Matrix (Fin k) (Fin k) K))) H D.hI s2 (onePlusExtendedSubalgebra_mono (hle u) (hh u))
    rw [eη, eh, add_sub_cancel_left, matrixGaloisTrace_smul_baseChange H.ok, io_val_sub_one, ← map_sub] at this
    exact mem_of_matrixBaseChangeHom_mem_constantExtensionSpan H.ok this
  have h2 : ∀ u, (η u).val - 1 ∈ I := fun u => by
    simpa using add_mem (s1 _ (h1 u)) (I.smul_mem (Algebra.trace ka X.kb (z (.inr u))) (D.hb'.1 u))
  have h3 : (g⁻¹ * δ).val - 1 - ExtendedConstantCombination X b' (fun u => z (.inr u)) ∈ ConstantExtensionSpan X S := by
    convert constantExtensionSpan_mono (boundedValuationMatrices_subset_of_cong (S := (S : Set (Matrix (Fin k) (Fin k) K))) H.un D.hI.1 s4) (extendedConstantCombination_lm (mul_mem_boundedValuationMatrices_of_nil D.hJ.2.1 _)
      (sub_one_mem_constantExtensionSpan_of_mem_JJ H D.hJ (inv_mem (onePlusExtendedSubalgebra_mono hc hg))) hz) using 1
    rw [ElementOfCoordinates, ← e, mul_sub, Units.inv_mul_cancel_left, sub_sub, Units.val_mul]
  have h4 : (g⁻¹ * δ).val - 1 ∈ ConstantExtensionSpan X I := by
    simpa using add_mem (constantExtensionSpan_mono (X := X) (S := (S : Set (Matrix (Fin k) (Fin k) K))) (T := (I : Set (Matrix (Fin k) (Fin k) K))) s1 h3) (extendedConstantCombination_mem_constantExtensionSpan (X := X) (A := (I : Set (Matrix (Fin k) (Fin k) K))) (b := b') D.hb'.1 fun u => z (.inr u))
  obtain ⟨s, hs, es⟩ := exists_matrixGaloisTrace_smul_eq H.ok h3 1
  have h5 := sub_mem hs (sum_mem fun u (_ : u ∈ Finset.univ) => h1 u)
  have h6 : ∑ u, ((η u).val - 1) ∈ I := sum_mem fun u _ => h2 u
  obtain ⟨v, hv⟩ := exists_unit_eq_one_add_of_nil D.hI.2.1 (s1 _ h5)
  obtain ⟨w, hw⟩ := exists_unit_eq_one_add_of_nil D.hI.2.1 h6
  obtain ⟨γ', hγ'⟩ := exists_unit_eq_one_add_of_nil D.hI.2.1 (add_mem (s1 _ h5) h6)
  refine ⟨g, hg, g⁻¹ * δ, mem_onePlusExtendedSubalgebra_of_sub_one_mem_span h4, γ, hγ, γ', mem_onePlusExtendedSubalgebra_of_eq_one_add hγ' (hi (add_mem (s1 _ h5) h6)), by simp, e, en, ?_, h, η,
    fun u => ⟨eh u, eη u⟩, fun Θ hΘ => ?_⟩
  · rw [sum_twist_sub_one_eq_matrixGaloisTrace, ← sub_add_cancel ((g⁻¹ * δ).val - 1) (ExtendedConstantCombination X b' fun u => z (.inr u)), matrixGaloisTrace_add, matrixGaloisTrace_extendedConstantCombination H.ok,
      ← one_smul X.kb (_ - ExtendedConstantCombination X b' _), es, ← map_add, io_val_sub_one, hγ', Finset.sum_sub_distrib (fun u => (η u).val - 1)]
    congr 1; abel
  · rw [hΘ.2.2 v (mem_onePlusExtendedSubalgebra_of_eq_one_add hv (s1 _ h5)) w (mem_onePlusExtendedSubalgebra_of_eq_one_add hw h6) γ' (by rw [hγ', hv, hw]; abel), s5 Θ hΘ v (by simpa [hv] using h5),
      one_mul, character_one_add_sum_eq_prod hΘ D.hI.2.1 _ η h2 w hw]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
