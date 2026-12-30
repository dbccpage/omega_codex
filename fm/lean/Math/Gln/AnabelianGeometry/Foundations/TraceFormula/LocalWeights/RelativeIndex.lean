import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.QuotientBasis
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}
variable {c I J : NonUnitalMatrixSubalgebra ka K k}

structure CoordinatedLocalData (x : P ka K) (t : K) (N : ℤ) (c I J : NonUnitalMatrixSubalgebra ka K k) {r r' : ℕ} (b : Fin r → Matrix (Fin k) (Fin k) K)
    (b' : Fin r' → Matrix (Fin k) (Fin k) K) : Prop where
  hI : IsNilpotentLevelSubalgebra x N I
  hJ : IsNilpotentLevelSubalgebra x N J
  sup : J.toSubmodule = c.toSubmodule ⊔ I.toSubmodule
  commuteOfMem : ∀ a ∈ c, ∀ b ∈ c, Commute a b
  mulMemIdeal : ∀ a ∈ J, ∀ b ∈ I, a * b ∈ I ∧ b * a ∈ I
  hb : IsBasisModulo c.toSubmodule I.toSubmodule b
  hb' : IsBasisModulo I.toSubmodule (BoundedValuationMatrices k x (x.1.valuation (t ^ N))) b'

theorem extendedConstantCombination_M (H : LocalExtensionProperties X x t) {s : K} (hs : s ≠ 0) {y} : y ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation s)) ↔
    ∀ V, liesOverPlace₄ X x V → y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L s)) :=
  ⟨fun h _ hV => constantExtensionSpan_le_boundedValuationMatrices hV s h, mem_constantExtensionSpan_boundedValuationMatrices H.sp hs⟩

theorem extendedConstantCombination_lm {S : Set (Matrix (Fin k) (Fin k) K)} (hS : ∀ a ∈ J, ∀ b ∈ S, a * b ∈ S) {g z} (hg : g - 1 ∈ ConstantExtensionSpan X J)
    (hz : z ∈ ConstantExtensionSpan X S) : g * z ∈ ConstantExtensionSpan X S := by
  have := add_mem (mul_mem_constantExtensionSpan_of_mul_mem hS hg hz) hz
  rwa [sub_mul, one_mul, sub_add_cancel] at this

theorem mul_mem_boundedValuationMatrices_of_nil (hJ : Nil x J) (s) : ∀ a ∈ J, ∀ b ∈ (BoundedValuationMatrices k x s : Set _), a * b ∈ (BoundedValuationMatrices k x s : Set _) := fun a ha b hb => by
  have := mul_mem_boundedValuationMatrices (y := a) (g := 1) (fun i j => (x.1.valuation_le_one_iff _).2 ((hJ a ha).1 i j)) hb
  rwa [one_mul] at this

theorem boundedValuationMatrices_subset_of_cong (ht : B.IsUnif x t) (hN : 1 ≤ N) {S : Set (Matrix (Fin k) (Fin k) K)} (hS : ∀ h, Cong x N h → h.val - 1 ∈ S) :
    (BoundedValuationMatrices k x (x.1.valuation (t ^ N)) : Set _) ⊆ S := fun s hs => by
  rw [map_zpow₀] at hs
  obtain ⟨g, hg, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht hN hs
  simpa [e] using hS g hg

theorem extendedConstantCombination_kb0 {g : G X k} : g ∈ Kb X x N ↔ ∀ V, liesOverPlace₄ X x V → Cong V N g := by
  refine ⟨fun h V hV => ?_, fun h => Subgroup.subset_closure h⟩
  have h1 : Cong V N (1 : G X k) := ⟨one_mem _, fun t _ i j => by simp⟩
  have hi : ∀ g : G X k, Cong V N g → Cong V N g⁻¹ := fun g hg => by simpa using cong_mul_inv h1 hg
  induction h using Subgroup.closure_induction with
  | mem g hg => exact hg V hV
  | one => exact h1
  | mul a b _ _ ha hb => simpa using cong_mul_inv ha (hi _ hb)
  | inv a _ ha => exact hi _ ha

theorem inv_mul_mem_Kb_iff_sub_mem_span (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g g' : G X k} (hg : g ∈ OnePlusExtendedSubalgebra X J) (hg' : g' ∈ OnePlusExtendedSubalgebra X J) :
    g⁻¹ * g' ∈ Kb X x N ↔ g'.val - g.val ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation (t ^ N))) := by
  have e : (g⁻¹ * g').val - 1 = (g⁻¹).val * (g'.val - g.val) := by rw [mul_sub, Units.inv_mul, Units.val_mul]
  have e' : g'.val - g.val = g.val * ((g⁻¹ * g').val - 1) := by rw [e, Units.mul_inv_cancel_left]
  have h0 := zpow_ne_zero N (ne_zero_of_isUnif₁₂ H.un)
  rw [extendedConstantCombination_kb0]
  refine ⟨fun h => ?_, fun h V hV => (cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ _).2
    ⟨mem_Kx_of_sub_one_mem_constantExtensionSpan H hJ.2.1 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ (mul_mem (inv_mem hg) hg')) hV, ?_⟩⟩
  · rw [e']
    refine extendedConstantCombination_lm (mul_mem_boundedValuationMatrices_of_nil hJ.2.1 _) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hg) ((extendedConstantCombination_M H h0).2 fun V hV => ?_)
    simpa only [map_zpow₀] using ((cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ _).1 (h V hV)).2
  · rw [e]
    simpa only [map_zpow₀] using (extendedConstantCombination_M H h0).1 (extendedConstantCombination_lm (mul_mem_boundedValuationMatrices_of_nil hJ.2.1 _) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ (inv_mem hg)) h) V hV

variable {r r' : ℕ} {b : Fin r → Matrix (Fin k) (Fin k) K} {b' : Fin r' → Matrix (Fin k) (Fin k) K}
def ElementOfCoordinates (X : Ce ka K) (b : Fin r → Matrix (Fin k) (Fin k) K) (b' : Fin r' → Matrix (Fin k) (Fin k) K) (z : Fin r ⊕ Fin r' → X.kb) :
    Matrix (Fin k) (Fin k) X.L := (1 + ExtendedConstantCombination X b fun u => z (.inl u)) * (1 + ExtendedConstantCombination X b' fun u => z (.inr u))

theorem extendedConstantCombination_le (D : CoordinatedLocalData x t N c I J b b') : c ≤ J ∧ I ≤ J :=
  ⟨fun _ h => (le_sup_left.trans D.sup.ge) h, fun _ h => (le_sup_right.trans D.sup.ge) h⟩

theorem extendedConstantCombination_g (D : CoordinatedLocalData x t N c I J b b') (z) : ElementOfCoordinates X b b' z - 1 ∈ ConstantExtensionSpan X J := by
  have h1 := extendedConstantCombination_mem_constantExtensionSpan (A := (J : Set _)) (b := b) (fun u => (extendedConstantCombination_le D).1 (D.hb.1 u)) fun u => z (.inl u)
  have h2 := extendedConstantCombination_mem_constantExtensionSpan (A := (J : Set _)) (b := b') (fun u => (extendedConstantCombination_le D).2 (D.hb'.1 u)) fun u => z (.inr u)
  convert add_mem (add_mem h1 h2) (mul_mem_constantExtensionSpan_subalgebra h1 h2) using 1
  rw [ElementOfCoordinates]; noncomm_ring

theorem extendedConstantCombination_u (H : LocalExtensionProperties X x t) (D : CoordinatedLocalData x t N c I J b b') (a) : ∃ g : G X k, g.val = 1 + ExtendedConstantCombination X b a ∧
    g.val - 1 ∈ ConstantExtensionSpan X J ∧ (g⁻¹).val - 1 ∈ ConstantExtensionSpan X J := by
  have h1 := extendedConstantCombination_mem_constantExtensionSpan (A := (J : Set _)) (b := b) (fun u => (extendedConstantCombination_le D).1 (D.hb.1 u)) a
  obtain ⟨g, e⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan H D.hJ.2.1 h1
  exact ⟨g, by rw [← e, add_sub_cancel], e ▸ h1, inv_sub_one_mem_constantExtensionSpan H D.hJ (e ▸ h1)⟩

theorem extendedConstantCombination_ex (H : LocalExtensionProperties X x t) (D : CoordinatedLocalData x t N c I J b b') {m} (hm : m - 1 ∈ ConstantExtensionSpan X J) :
    ∃ z, m - ElementOfCoordinates X b b' z ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation (t ^ N))) := by
  obtain ⟨a, ha⟩ := exists_sub_extendedConstantCombination_mem H.ok (b := b) (S := I.toSubmodule) (fun y hy => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (D.sup.le hy)
    obtain ⟨l, hl⟩ := D.hb.2.2 u hu
    exact ⟨l, by rw [add_sub_right_comm]; exact add_mem hl hv⟩) hm
  obtain ⟨g, e, h1, h2⟩ := extendedConstantCombination_u H D a
  rw [sub_sub, ← e] at ha
  obtain ⟨a', ha'⟩ := exists_sub_extendedConstantCombination_mem H.ok D.hb'.2.2 (extendedConstantCombination_lm (fun a ha b hb => (D.mulMemIdeal a ha b hb).1) h2 ha)
  refine ⟨Sum.elim a a', ?_⟩
  convert extendedConstantCombination_lm (mul_mem_boundedValuationMatrices_of_nil D.hJ.2.1 _) h1 ha' using 1
  rw [mul_sub, Units.mul_inv_cancel_left, sub_sub, ← mul_one_add, e]; rfl

theorem coordinates_eq_of_sub_mem_span (H : LocalExtensionProperties X x t) (D : CoordinatedLocalData x t N c I J b b') {z z' : Fin r ⊕ Fin r' → X.kb}
    (h : ElementOfCoordinates X b b' z - ElementOfCoordinates X b b' z' ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation (t ^ N)))) : z = z' := by
  obtain ⟨g, e, h1, h2⟩ := extendedConstantCombination_u H D fun u => z (.inl u)
  obtain ⟨g', e', h1', -⟩ := extendedConstantCombination_u H D fun u => z' (.inl u)
  have j := extendedConstantCombination_mem_constantExtensionSpan (X := X) (A := (I : Set _)) (b := b') D.hb'.1
  have j' : ∀ a ∈ J, ∀ b ∈ (I : Set (Matrix (Fin k) (Fin k) K)), a * b ∈ (I : Set (Matrix (Fin k) (Fin k) K)) := fun a ha b hb => (D.mulMemIdeal a ha b hb).1
  have i1 := extendedConstantCombination_lm j' h1 (j fun u => z (.inr u))
  have i2 := extendedConstantCombination_lm j' h1' (j fun u => z' (.inr u))
  have i3 := constantExtensionSpan_mono (boundedValuationMatrices_subset_of_cong (S := (I : Set _)) H.un D.hI.1 D.hI.2.2) h
  have q1 : (fun u => z (.inl u)) = fun u => z' (.inl u) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_extendedConstantCombination_mem_span H.ok D.hb
    rw [extendedConstantCombination_sub]
    have := Submodule.add_mem _ (Submodule.sub_mem _ i3 i1) i2
    rwa [ElementOfCoordinates, ElementOfCoordinates, ← e, ← e', mul_one_add, mul_one_add, show ∀ a b c d : Matrix (Fin k) (Fin k) X.L, a + b - (c + d) - b + d = a - c from
      fun a b c d => by abel, e, e', add_sub_add_left_eq_sub] at this
  have q2 : (fun u => z (.inr u)) = fun u => z' (.inr u) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_extendedConstantCombination_mem_span H.ok D.hb'
    rw [extendedConstantCombination_sub]
    have := extendedConstantCombination_lm (mul_mem_boundedValuationMatrices_of_nil D.hJ.2.1 _) h2 h
    rwa [ElementOfCoordinates, ElementOfCoordinates, ← q1, ← e, ← mul_sub, Units.inv_mul_cancel_left, add_sub_add_left_eq_sub] at this
  funext u
  rcases u with u | u
  exacts [congrFun q1 u, congrFun q2 u]

theorem extendedConstantCombination_idx (H : LocalExtensionProperties X x t) (D : CoordinatedLocalData x t N c I J b b') :
    (Kb X x N : Subgroup (G X k)).relIndex (OnePlusExtendedSubalgebra X J) = (Nat.card ka ^ (r + r')) ^ X.n := by
  choose g hg using fun z => exists_unit_sub_one_eq_of_mem_constantExtensionSpan H D.hJ.2.1 (extendedConstantCombination_g (X := X) D z)
  have hm : ∀ z, g z ∈ OnePlusExtendedSubalgebra X J := fun z => mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (hg z ▸ extendedConstantCombination_g D z)
  simp only [sub_left_inj] at hg
  have hb : Function.Bijective fun z => (QuotientGroup.mk ⟨g z, hm z⟩ : OnePlusExtendedSubalgebra X J ⧸ (Kb X x N).subgroupOf (OnePlusExtendedSubalgebra X J)) := by
    refine ⟨fun z z' e => ?_, fun q => ?_⟩
    · have := (inv_mul_mem_Kb_iff_sub_mem_span H D.hJ (hm z) (hm z')).1 (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e) :)
      rw [hg, hg] at this
      exact (coordinates_eq_of_sub_mem_span H D this).symm
    · obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨z, hz⟩ := extendedConstantCombination_ex H D (sub_one_mem_constantExtensionSpan_of_mem_JJ H D.hJ d.2)
      exact ⟨z, QuotientGroup.eq.2 ((inv_mul_mem_Kb_iff_sub_mem_span H D.hJ (hm z) d.2).2 (by rwa [hg]))⟩
  have := H.ok.1
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_of_bijective _ hb, Nat.card_fun, Module.natCard_eq_pow_finrank (K := ka), H.ok.2.2.2.1,
    ← pow_mul, ← pow_mul, mul_comm]
  simp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
