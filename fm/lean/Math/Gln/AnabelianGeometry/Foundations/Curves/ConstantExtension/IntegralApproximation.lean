import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Trace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.PowerFixedElements
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K} {x : P ka K}

theorem valuation_map_le_iff_of_comap {F E : Type} [Field F] [Field E] (f : F →+* E) {V : ValuationSubring E} {W : ValuationSubring F}
    (h : V.comap f = W) (a b : F) : V.valuation (f a) ≤ V.valuation (f b) ↔ W.valuation a ≤ W.valuation b := by
  by_cases hb : b = 0
  · simp [hb]
  have h1 : 0 < W.valuation b := by simpa [pos_iff_ne_zero] using hb
  have h2 : 0 < V.valuation (f b) := by simpa [pos_iff_ne_zero] using hb
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀, V.valuation_le_one_iff, W.valuation_le_one_iff, ← h]
  rfl

theorem valuation_map_lt_one_iff_of_comap {F E : Type} [Field F] [Field E] (f : F →+* E) {V : ValuationSubring E} {W : ValuationSubring F}
    (h : V.comap f = W) (a : F) : V.valuation (f a) < 1 ↔ W.valuation a < 1 := by
  have := valuation_map_le_iff_of_comap f h 1 a
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

theorem algebraMap_mem_iff_of_over {V} (h : liesOverPlace₄ X x V) (a : K) : algebraMap K X.L a ∈ V.1 ↔ a ∈ x.1 := by
  rw [← show _ = x.1 from h]; rfl

theorem trace_smul_mem_of_forall_pow_mem (hX : X.IsValidConstantExtension) (U : Submodule X.kb X.L) {a : X.L} (h : ∀ j < X.n, (X.θ ^ j) a ∈ U) (d : X.kb) :
    ConstantExtensionTrace X (d • a) ∈ U := by
  rw [constantExtensionTrace_eq_sum]
  exact U.sum_mem fun j hj => by rw [theta_pow_smul hX]; exact U.smul_mem _ (h j (Finset.mem_range.1 hj))

theorem mem_of_conjugates_mem (hX : X.IsValidConstantExtension) (U W : Submodule X.kb X.L) {a : X.L} (h : ∀ j < X.n, (X.θ ^ j) a ∈ U)
    (hW : ∀ y, algebraMap K X.L y ∈ U → algebraMap K X.L y ∈ W) : a ∈ W :=
  mem_of_constantExtensionTrace_smul_mem hX W a fun d => by
    have h1 := trace_smul_mem_of_forall_pow_mem hX U h d
    obtain ⟨y, hy⟩ := trace_smul_mem_range_algebraMap hX a d
    rw [← hy] at h1 ⊢
    exact hW y h1

theorem existsUnique_place_below (hX : X.IsValidConstantExtension) (V : P X.kb X.L) : ∃! x, liesOverPlace₄ X x V := by
  refine ⟨⟨V.1.comap (algebraMap K X.L), fun c => ?_, fun h => V.2.2 (eq_top_iff.2 fun a _ => ?_)⟩, rfl,
    fun y hy => Subtype.ext (Eq.symm hy)⟩
  · show algebraMap K X.L _ ∈ V.1
    rw [← hX.2.2.2.2.1]; exact V.2.1 _
  · refine (Submodule.span_le (p := V.ring)).2 ?_ (mem_span_range_algebraMap hX a)
    rintro _ ⟨y, rfl⟩
    show y ∈ V.1.comap (algebraMap K X.L)
    rw [h]; trivial

theorem pl_eq_comap_theta (hX : X.IsValidConstantExtension) (V : P X.kb X.L) : (pl X V).1 = V.1.comap (X.θ : X.L →+* X.L) := by
  have h : ∃ W : P X.kb X.L, W.1 = V.1.comap (X.θ : X.L →+* X.L) := by
    refine ⟨⟨V.1.comap (X.θ : X.L →+* X.L), fun c => ?_, fun h => V.2.2 (eq_top_iff.2 fun a _ => ?_)⟩, rfl⟩
    · show X.θ _ ∈ V.1
      rw [hX.2.2.2.2.2.1]; exact V.1.pow_mem (V.2.1 c) _
    · obtain ⟨b, rfl⟩ := X.θ.surjective a
      show b ∈ V.1.comap (X.θ : X.L →+* X.L)
      rw [h]; trivial
  rw [pl, dif_pos h]; exact h.choose_spec

theorem comap_theta_pow_eq_pl_iterate (hX : X.IsValidConstantExtension) (V : P X.kb X.L) (i : ℕ) :
    V.1.comap ((X.θ ^ i : X.L ≃ₐ[K] X.L) : X.L →+* X.L) = ((pl X)^[i] V).1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', pl_eq_comap_theta hX, ← ih, pow_succ]; rfl

theorem ov_pl_iterate_of_ok (hX : X.IsValidConstantExtension) {V} (h : liesOverPlace₄ X x V) (i : ℕ) : liesOverPlace₄ X x ((pl X)^[i] V) := by
  rw [liesOverPlace₄, ← comap_theta_pow_eq_pl_iterate hX, ← show _ = x.1 from h]
  ext a
  show (X.θ ^ i) (algebraMap K X.L a) ∈ V.1 ↔ _
  rw [AlgEquiv.commutes]; rfl

theorem exists_place_above₂ (hX : X.IsValidConstantExtension) (x : P ka K) : ∃ V, liesOverPlace₄ X x V := by
  obtain ⟨W, h⟩ := ptAvgVal_ext (E := X.L) x.1
  refine ⟨⟨W, fun c => FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_fixed W (Q := Nat.card ka ^ X.n) ?_ ?_, fun e => x.2.2 ?_⟩, h⟩
  · exact Nat.one_lt_pow (by have := one_le_extensionDegree hX; omega) (two_le_card_constantField hX)
  · rw [← map_pow, const_pow_card_pow_degree_eq_self hX]
  · rw [← h, e]; rfl

theorem mem_of_valuation_conjugates_lt_one (hX : X.IsValidConstantExtension) {V} (hV : liesOverPlace₄ X x V) {a : X.L} (h : ∀ j < X.n, ((pl X)^[j] V).1.valuation a < 1)
    (W : Submodule X.kb X.L) (hW : ∀ y, x.1.valuation y < 1 → algebraMap K X.L y ∈ W) : a ∈ W :=
  mem_of_conjugates_mem hX V.max W (fun j hj => (valuation_map_lt_one_iff_of_comap _ (comap_theta_pow_eq_pl_iterate hX V j) a).2 (h j hj))
    fun y hy => hW y ((valuation_map_lt_one_iff_of_comap _ hV y).1 hy)

theorem exists_weak_approximation_lt_unif (hX : X.IsValidConstantExtension) (S : Finset (P X.kb X.L)) (a : P X.kb X.L → X.L) :
    ∃ b, ∀ V ∈ S, V.1.valuation (b - a V) < 1 ∧ ∀ t, B.IsUnif V t → V.1.valuation (b - a V) < V.1.valuation t := by
  have := hX.1
  have hb := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  choose t ht using hb.1
  obtain ⟨b, h⟩ := hb.2.2.2.2.2.2.2.1 S a t 2 fun V _ => ht V
  refine ⟨b, fun V hV => ?_⟩
  have : V.1.valuation (b - a V) < V.1.valuation (t V) := (h V hV).trans_lt (by
    rw [zpow_two]
    simpa using mul_lt_mul_of_pos_left (ht V).1 (valuation_unif_pos₃ (ht V)))
  exact ⟨this.trans (ht V).1, fun s hs => this.trans_le (hs.2 _ (ht V).1)⟩

theorem placesAbove_transitive (hX : X.IsValidConstantExtension) {V W} (hV : liesOverPlace₄ X x V) (hW : liesOverPlace₄ X x W) : ∃ i < X.n, (pl X)^[i] V = W := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := exists_weak_approximation_lt_unif hX (insert W ((Finset.range X.n).image fun i => (pl X)^[i] V)) fun U => if U = W then 1 else 0
  have h1 : b ∈ W.max := mem_of_valuation_conjugates_lt_one hX hV (fun j hj => by
    have := (hb _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)))).1
    rwa [if_neg (hn j hj), sub_zero] at this) _ fun y hy => (valuation_map_lt_one_iff_of_comap _ hW y).2 hy
  have h2 : b - 1 ∈ W.max := by
    have := (hb W (Finset.mem_insert_self _ _)).1
    rwa [if_pos rfl] at this
  have h3 : W.1.valuation (b - (b - 1)) < 1 := W.max.sub_mem h1 h2
  simp at h3

theorem finite_placesAbove (hX : X.IsValidConstantExtension) (x : P ka K) : {V | liesOverPlace₄ X x V}.Finite := by
  obtain ⟨V, hV⟩ := exists_place_above₂ hX x
  exact ((Set.finite_lt_nat X.n).image fun i => (pl X)^[i] V).subset fun W hW => placesAbove_transitive hX hV hW

theorem integral_over_places_iff_mem_span (hX : X.IsValidConstantExtension) (x : P ka K) (a : X.L) :
    (∀ V, liesOverPlace₄ X x V → a ∈ V.1) ↔ a ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K)) := by
  refine ⟨fun h => ?_, fun h V hV => (Submodule.span_le (p := V.ring)).2 ?_ h⟩
  · obtain ⟨V, hV⟩ := exists_place_above₂ hX x
    refine mem_of_conjugates_mem hX V.ring _ (fun j _ => ?_) fun y hy => Submodule.subset_span ⟨y, (algebraMap_mem_iff_of_over hV y).1 hy, rfl⟩
    have := h _ (ov_pl_iterate_of_ok hX hV j)
    rw [← comap_theta_pow_eq_pl_iterate hX] at this
    exact this
  · rintro _ ⟨y, hy, rfl⟩
    exact (algebraMap_mem_iff_of_over hV y).2 hy

theorem isUnif_algebraMap_of_over (hX : X.IsValidConstantExtension) {V} (hV : liesOverPlace₄ X x V) (t : K) (ht : B.IsUnif x t) : B.IsUnif V (algebraMap K X.L t) := by
  have := hX.1
  obtain ⟨u, hu⟩ := (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1).1 V
  refine ⟨(valuation_map_lt_one_iff_of_comap _ hV t).2 ht.1, fun a ha => (hu.2 a ha).trans ?_⟩
  obtain ⟨b, hb⟩ := exists_weak_approximation_lt_unif hX (finite_placesAbove hX x).toFinset fun U => if U = V then u else 0
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
  have h1 : V.1.valuation b = V.1.valuation u := Valuation.map_eq_of_sub_lt _ (by simpa using (hb V hV).2 u hu)
  let W : Submodule X.kb X.L :=
    { carrier := {a | V.1.valuation a ≤ V.1.valuation (algebraMap K X.L t)}
      add_mem' := fun {a b} h h' => show V.1.valuation (a + b) ≤ V.1.valuation (algebraMap K X.L t) from
        Valuation.map_add_le _ h h'
      zero_mem' := by simp
      smul_mem' := fun c a h => by
        show V.1.valuation (c • a) ≤ V.1.valuation (algebraMap K X.L t)
        rw [Algebra.smul_def, map_mul]
        simpa using mul_le_mul' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) h }
  rw [← h1]
  refine mem_of_valuation_conjugates_lt_one hX hV (fun j _ => ?_) W fun y hy => (valuation_map_le_iff_of_comap _ hV y t).2 (ht.2 y hy)
  by_cases e : (pl X)^[j] V = V
  · rw [e, h1]; exact hu.1
  · simpa [e] using (hb _ (ov_pl_iterate_of_ok hX hV j)).1

theorem exists_integral_approximation (hX : X.IsValidConstantExtension) (x : P ka K) (a : P X.kb X.L → X.L) (h : ∀ V, liesOverPlace₄ X x V → a V ∈ V.1) :
    ∃ b ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K)), ∀ V, liesOverPlace₄ X x V → b - a V ∈ V.max := by
  obtain ⟨b, hb⟩ := exists_weak_approximation_lt_unif hX (finite_placesAbove hX x).toFinset a
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
  refine ⟨b, (integral_over_places_iff_mem_span hX x b).1 fun V hV => ?_, fun V hV => (hb V hV).1⟩
  simpa using add_mem ((V.1.valuation_le_one_iff _).1 (hb V hV).1.le) (h V hV)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
