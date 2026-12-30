import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LevelCharacter
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IntegralApproximation
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om] {X : Ce ka K} {v : P ka K}

theorem exists_linearMap_eq_constantExtensionTrace (hX : X.IsValidConstantExtension) : ∃ τ : X.L →ₗ[K] K, ∀ a, algebraMap K X.L (τ a) = ConstantExtensionTrace X a := by
  choose τ h using fun a => show ConstantExtensionTrace X a ∈ (algebraMap K X.L).range by simpa using trace_smul_mem_range_algebraMap hX a 1
  refine ⟨⟨⟨τ, fun a b => (algebraMap K X.L).injective (by simp only [map_add, h])⟩, fun s a => (algebraMap K X.L).injective ?_⟩, h⟩
  simp only [h, smul_eq_mul, map_mul, RingHom.id_apply, constantExtensionTrace_eq_sum, Algebra.smul_def, AlgEquiv.commutes, Finset.mul_sum]

variable {τ : X.L →ₗ[K] K}
theorem residueClass_trace_eq_zero_of_valuation_lt_one (hX : X.IsValidConstantExtension) (h : ∀ a, algebraMap K X.L (τ a) = ConstantExtensionTrace X a) {a} (ha : ∀ W, liesOverPlace₄ X v W → W.1.valuation a < 1) : ResidueClassAtPlace v (τ a) = 0 := by
  obtain ⟨V, hV⟩ := exists_place_above₂ hX v
  have : v.1.valuation (τ a) < 1 := by
    rw [← valuation_map_lt_one_iff_of_comap _ hV, h, constantExtensionTrace_eq_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (valuation_map_lt_one_iff_of_comap _ (comap_theta_pow_eq_pl_iterate hX V j) a).2 (ha _ (ov_pl_iterate_of_ok hX hV j))
  exact (residueClass_eq_zero_iff ((v.1.valuation_le_one_iff _).1 this.le)).2 this

theorem constantExtensionTrace_mem_valuationSubring (hX : X.IsValidConstantExtension) (h : ∀ a, algebraMap K X.L (τ a) = ConstantExtensionTrace X a) {a} (ha : ∀ W, liesOverPlace₄ X v W → a ∈ W.1) : τ a ∈ v.1 := by
  obtain ⟨V, hV⟩ := exists_place_above₂ hX v
  rw [← algebraMap_mem_iff_of_over hV, h, constantExtensionTrace_eq_sum]
  exact sum_mem fun j _ => ((comap_theta_pow_eq_pl_iterate hX V j).ge (ha _ (ov_pl_iterate_of_ok hX hV j)) :)

theorem residueClass_constantExtensionTrace_add (hX : X.IsValidConstantExtension) (h : ∀ a, algebraMap K X.L (τ a) = ConstantExtensionTrace X a) {a b c} (ha : ∀ W, liesOverPlace₄ X v W → a ∈ W.1) (hb : ∀ W, liesOverPlace₄ X v W → b ∈ W.1) (hc : ∀ W, liesOverPlace₄ X v W → c ∈ W.1)
    (e : ∀ W, liesOverPlace₄ X v W → ResidueClassAtPlace W a = ResidueClassAtPlace W b + ResidueClassAtPlace W c) : ResidueClassAtPlace v (τ a) = ResidueClassAtPlace v (τ b) + ResidueClassAtPlace v (τ c) := by
  have i := fun W hW => add_mem (hb W hW) (hc W hW)
  have j := fun W hW => sub_mem (ha W hW) (i W hW)
  have := residueClass_add (constantExtensionTrace_mem_valuationSubring hX h j) (constantExtensionTrace_mem_valuationSubring hX h i)
  rw [← map_add, sub_add_cancel, map_add, residueClass_add (constantExtensionTrace_mem_valuationSubring hX h hb) (constantExtensionTrace_mem_valuationSubring hX h hc), residueClass_trace_eq_zero_of_valuation_lt_one hX h (a := _ - _) fun W hW => (residueClass_eq_zero_iff (j W hW)).1 ?_, zero_add] at this
  · exact this
  · have := residueClass_add (j W hW) (i W hW)
    rw [sub_add_cancel, residueClass_add (hb W hW) (hc W hW), e W hW] at this
    exact right_eq_add.1 this

theorem exists_surjective_residueClass_trace_map (hX : X.IsValidConstantExtension) (h : ∀ a, algebraMap K X.L (τ a) = ConstantExtensionTrace X a) {V} (hV : liesOverPlace₄ X v V) : ∃ β : FunctionFieldLFunctionRoots.PlaceResidueField X.kb X.L V →+ FunctionFieldLFunctionRoots.PlaceResidueField ka K v, Function.Surjective β ∧
    ∀ a, (∀ W, liesOverPlace₄ X v W → a ∈ W.1 ∧ (W ≠ V → ResidueClassAtPlace W a = 0)) → β (ResidueClassAtPlace V a) = ResidueClassAtPlace v (τ a) := by
  have ex : ∀ r, ∃ a, ResidueClassAtPlace V a = r ∧ ∀ W, liesOverPlace₄ X v W → a ∈ W.1 ∧ (W ≠ V → ResidueClassAtPlace W a = 0) := fun r => by
    obtain ⟨b, p, q⟩ := exists_integral_approximation hX v (Pi.single V (FunctionFieldLFunctionRoots.resLift V r)) fun W _ => by
      by_cases e : W = V
      · subst e; simpa using (residueClass_resLift r).1
      · simp [e]
    have p := (integral_over_places_iff_mem_span hX v b).2 p
    refine ⟨b, ?_, fun W hW => ⟨p W hW, fun e => (residueClass_eq_zero_iff (p W hW)).2 ?_⟩⟩
    · have j := sub_mem (p V hV) (residueClass_resLift r).1
      have := residueClass_add j (residueClass_resLift r).1
      have q := q V hV
      rw [Pi.single_eq_same] at q
      rwa [sub_add_cancel, (residueClass_eq_zero_iff j).2 q, zero_add, (residueClass_resLift r).2] at this
    · have q := q W hW
      rwa [Pi.single_eq_of_ne e, sub_zero] at q
  choose σ s1 s2 using ex
  have z : ∀ W : P X.kb X.L, ResidueClassAtPlace W 0 = 0 := fun W => (residueClass_eq_zero_iff (zero_mem _)).2 (by simp)
  have sp : ∀ a, (∀ W, liesOverPlace₄ X v W → a ∈ W.1 ∧ (W ≠ V → ResidueClassAtPlace W a = 0)) → ResidueClassAtPlace v (τ (σ (ResidueClassAtPlace V a))) = ResidueClassAtPlace v (τ a) := fun a ha => by
    rw [residueClass_constantExtensionTrace_add hX h (fun W hW => (s2 _ W hW).1) (fun W hW => (ha W hW).1) (fun W _ => zero_mem _) fun W hW => ?_, residueClass_trace_eq_zero_of_valuation_lt_one hX h (a := 0) (by simp), add_zero]
    by_cases e : W = V
    · subst e; rw [s1, z, add_zero]
    · rw [(s2 _ W hW).2 e, (ha W hW).2 e, z, add_zero]
  have ml : ∀ s a, (∀ W, liesOverPlace₄ X v W → s ∈ W.1) → (∀ W, liesOverPlace₄ X v W → a ∈ W.1 ∧ (W ≠ V → ResidueClassAtPlace W a = 0)) → ∀ W, liesOverPlace₄ X v W → s * a ∈ W.1 ∧ (W ≠ V → ResidueClassAtPlace W (s * a) = 0) :=
    fun s a hs ha W hW => ⟨mul_mem (hs W hW) (ha W hW).1, fun e => by rw [residueClass_mul (hs W hW) (ha W hW).1, (ha W hW).2 e, mul_zero]⟩
  refine ⟨AddMonoidHom.mk' (fun r => ResidueClassAtPlace v (τ (σ r))) fun r s => residueClass_constantExtensionTrace_add hX h (fun W hW => (s2 _ W hW).1) (fun W hW => (s2 _ W hW).1) (fun W hW => (s2 _ W hW).1) fun W hW => ?_, fun y => ?_, sp⟩
  · by_cases e : W = V
    · subst e; simp only [s1]
    · simp only [(s2 _ W hW).2 e, add_zero]
  · obtain ⟨d, hd⟩ := not_forall.1 (mt (mem_of_constantExtensionTrace_smul_mem hX V.max (σ 1)) fun q => one_ne_zero ((s1 1).symm.trans ((residueClass_eq_zero_iff (s2 1 V hV).1).2 q)))
    have g := ml (algebraMap _ _ d) _ (fun W _ => W.2.1 d) (s2 1)
    rw [← h, Algebra.smul_def] at hd
    generalize algebraMap _ _ d * σ 1 = a at hd g
    have i := constantExtensionTrace_mem_valuationSubring hX h fun W hW => (g W hW).1
    have n : ResidueClassAtPlace v (τ a) ≠ 0 := fun e => hd ((valuation_map_lt_one_iff_of_comap _ hV _).2 ((residueClass_eq_zero_iff i).1 e))
    obtain ⟨l1, l2⟩ := residueClass_resLift (y / ResidueClassAtPlace v (τ a))
    refine ⟨_, (sp _ (ml _ a (fun W hW => (algebraMap_mem_iff_of_over hW _).2 l1) g)).trans ?_⟩
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, residueClass_mul l1 i, l2, div_mul_cancel₀ _ n]

theorem jj_of_nl_iwahoriRadical {π : Kˣ} (H : LocalExtensionProperties X v π) {N} (hI : IsNilpotentLevelSubalgebra v N (IwahoriRadical (k := k + 1) v id)) {u : G X (k + 1)} :
    u ∈ OnePlusExtendedSubalgebra X (IwahoriRadical v id) ↔ ∀ V, liesOverPlace₄ X v V → MemProUnipotentIwahori V (Units.map (algebraMap K X.L : K →* X.L) π) u := by
  refine ⟨fun hu V hV a b => ?_, fun hu => mem_onePlusExtendedSubalgebra_of_sub_one_mem_span ?_⟩
  · have := sub_one_mem_constantExtensionSpan_of_mem_JJ H hI hu
    generalize u.val - 1 = y at this
    induction this using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      split_ifs with e
      · exact (valuation_map_le_iff_of_comap_eq₂ _ hV _ _).2 (H.un.2 _ ((hy a b).2 e))
      · exact (V.1.valuation_le_one_iff _).2 ((algebraMap_mem_iff_of_over hV _).2 (hy a b).1)
    | zero => simp
    | add y z _ _ p q => exact Valuation.map_add_le _ p q
    | smul o y _ p =>
      rw [Matrix.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 o))).trans p
  · rw [Matrix.matrix_eq_sum_single (u.val - 1)]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    have s : ∀ o ∈ v.1, (b ≤ a → v.1.valuation o < 1) → algebraMap K X.L o ∈ (ConstantExtensionSpan X (IwahoriRadical (k := k + 1) v id)).comap (singleLinearMap X.kb a b) := fun o p q => by
      have : single a b o ∈ IwahoriRadical v id := fun i j => by
        rw [Matrix.single_apply]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨p, q⟩
        · simp
      simpa using matrixBaseChangeHom_mem_constantExtensionSpan (X := X) this
    show _ ∈ (ConstantExtensionSpan X (IwahoriRadical (k := k + 1) v id)).comap (singleLinearMap X.kb a b)
    by_cases e : b ≤ a
    · obtain ⟨V, hV⟩ := H.ex
      refine mem_of_valuation_conjugates_lt_one H.ok hV (fun j _ => ?_) _ fun y hy => s y ((v.1.valuation_le_one_iff _).1 hy.le) fun _ => hy
      have := hu _ (ov_pl_iterate_of_ok H.ok hV j) a b
      rw [if_pos e] at this
      exact this.trans_lt (H.up _ (ov_pl_iterate_of_ok H.ok hV j)).1
    · refine Submodule.span_le.2 ?_ (H.sp _ fun V hV => (V.1.valuation_le_one_iff _).1 ((hu V hV a b).trans_eq (if_neg e)))
      rintro _ ⟨o, p, rfl⟩
      exact s o p fun q => (e q).elim
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
