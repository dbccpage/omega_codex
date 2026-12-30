import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.ConstantFieldSpan
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ} {J : NonUnitalMatrixSubalgebra ka K k}

structure LocalExtensionProperties (X : Ce ka K) (x : P ka K) (t : K) : Prop where
  ok : X.IsValidConstantExtension
  ex : ∃ V, liesOverPlace₄ X x V
  un : B.IsUnif x t
  up : ∀ V, liesOverPlace₄ X x V → B.IsUnif V (algebraMap K X.L t)
  sp : ∀ a, (∀ V, liesOverPlace₄ X x V → a ∈ V.1) → a ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K))
  ord : X.θ ^ X.n = 1
  fix : ∀ a, X.θ a = a → a ∈ (algebraMap K X.L).range

theorem localExtensionProperties_of_isUnif (h : E0) (hX : X.IsValidConstantExtension) (ht : B.IsUnif x t) : LocalExtensionProperties X x t := by
  obtain ⟨-, h1, h2, h3, -, -, h4⟩ := h ka K X ℚ 1 hX le_rfl
  obtain ⟨h5, h6, h7⟩ := h4 x
  exact ⟨hX, Set.nonempty_of_ncard_ne_zero (s := {V | liesOverPlace₄ X x V}) (by rw [h5]; exact Nat.gcd_ne_zero_left (by omega)), ht,
    fun V hV => (h6 V hV).2.1 t ht, fun a => (h7 a).1, by rw [← h2, pow_orderOf_eq_one], h3⟩

theorem finite_residueField_place₂ (hX : X.IsValidConstantExtension) (x : P ka K) : Finite (IsLocalRing.ResidueField x.1) := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  exact Nat.finite_of_card_ne_zero (by
    rw [FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg (CharP.char_is_prime ka (ringChar ka)) hX.2.1 x]; exact pow_ne_zero _ Nat.card_pos.ne')

theorem exists_pow_mem_boundedValuationMatrices_of_mem_span (H : LocalExtensionProperties X x t) (hJ : Nil x J) : ∃ m : ℕ, ∀ y ∈ ConstantExtensionSpan X J, ∀ V, liesOverPlace₄ X x V →
    y ∈ BoundedValuationMatrices k V 1 ∧ y ^ m ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t)) := by
  have := finite_residueField_place₂ H.ok x
  obtain ⟨m, hm⟩ := exists_pow_valuation_lt_one_of_nil hJ
  refine ⟨m, fun y hy V hV => ⟨?_, constantExtensionSpan_le_boundedValuationMatrices hV t ?_⟩⟩
  · simpa using constantExtensionSpan_le_boundedValuationMatrices hV 1 (constantExtensionSpan_mono (fun s hs a b => by simpa [x.1.valuation_le_one_iff] using (hJ s hs).1 a b) hy)
  · have := Submodule.pow_mem_pow _ hy m
    rw [ConstantExtensionSpan, Submodule.span_pow, ← Set.image_pow] at this
    exact constantExtensionSpan_mono (fun s hs a b => H.un.2 _ (hm s hs a b)) this

theorem exists_mem_Kx_eq_one_add_of_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hJ : Nil x J) {y} (hy : y ∈ ConstantExtensionSpan X J) {V} (hV : liesOverPlace₄ X x V) :
    ∃ g ∈ Kx k V, g.val = 1 + y := by
  obtain ⟨m, hm⟩ := exists_pow_mem_boundedValuationMatrices_of_mem_span H hJ
  exact exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (hm y hy V hV).1 fun a b => ((hm y hy V hV).2 a b).trans_lt (H.up V hV).1

theorem exists_unit_sub_one_eq_of_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hJ : Nil x J) {y} (hy : y ∈ ConstantExtensionSpan X J) : ∃ g : G X k, g.val - 1 = y := by
  obtain ⟨V, hV⟩ := H.ex
  obtain ⟨g, -, e⟩ := exists_mem_Kx_eq_one_add_of_mem_constantExtensionSpan H hJ hy hV
  exact ⟨g, by rw [e, add_sub_cancel_left]⟩

theorem mem_Kx_of_sub_one_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hJ : Nil x J) {g : G X k} (hy : g.val - 1 ∈ ConstantExtensionSpan X J) {V} (hV : liesOverPlace₄ X x V) :
    g ∈ Kx k V := by
  obtain ⟨u, hu, e⟩ := exists_mem_Kx_eq_one_add_of_mem_constantExtensionSpan H hJ hy hV
  rwa [← show u = g from Units.ext (by rw [e, add_sub_cancel])]

theorem mem_constantExtensionSpan_of_valuation_le_pow (H : LocalExtensionProperties X x t) (hN : 1 ≤ N) {S : Set (Matrix (Fin k) (Fin k) K)} (hS : ∀ h, Cong x N h → h.val - 1 ∈ S)
    {y} (hy : ∀ V, liesOverPlace₄ X x V → y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ N)) : y ∈ ConstantExtensionSpan X S := by
  refine constantExtensionSpan_mono (fun s hs => ?_) (mem_constantExtensionSpan_boundedValuationMatrices H.sp (zpow_ne_zero N (ne_zero_of_isUnif₁₂ H.un)) (by simpa only [map_zpow₀] using hy))
  rw [map_zpow₀] at hs
  obtain ⟨g, hg, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices H.un hN hs
  simpa [e] using hS g hg

theorem mul_mem_constantExtensionSpan_subalgebra {a b : Matrix (Fin k) (Fin k) X.L} (ha : a ∈ ConstantExtensionSpan X J) (hb : b ∈ ConstantExtensionSpan X J) : a * b ∈ ConstantExtensionSpan X J :=
  mul_mem_constantExtensionSpan_of_mul_mem (fun _ ha _ hb => mul_mem ha hb) ha hb

theorem inv_sub_one_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : G X k} (hy : g.val - 1 ∈ ConstantExtensionSpan X J) : (g⁻¹).val - 1 ∈ ConstantExtensionSpan X J := by
  obtain ⟨m, hm⟩ := exists_pow_mem_boundedValuationMatrices_of_mem_span H hJ.2.1
  have hz : 1 - g.val ∈ ConstantExtensionSpan X J := by simpa using neg_mem hy
  have e : (1 - g.val) * (g⁻¹).val = (g⁻¹).val - 1 := by rw [sub_mul, one_mul, Units.mul_inv]
  generalize 1 - g.val = z at hz e
  have key : ∀ M : ℕ, z ^ (M + 1) ∈ ConstantExtensionSpan X J ∧ (g⁻¹).val - 1 - z ^ M * (z * (g⁻¹).val) ∈ ConstantExtensionSpan X J := by
    intro M
    induction M with
    | zero => rw [zero_add, pow_one, pow_zero, one_mul, e, sub_self]; exact ⟨hz, zero_mem _⟩
    | succ M ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem_constantExtensionSpan_subalgebra ih.1 hz, ?_⟩
      have := add_mem ih.2 ih.1
      rw [← mul_assoc, ← pow_succ] at this
      rw [e]
      convert this using 1
      noncomm_ring
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hJ.1)
  have := add_mem (key (m * n)).2 (mem_constantExtensionSpan_of_valuation_le_pow H hJ.1 hJ.2.2 (y := z ^ (m * n) * (z * (g⁻¹).val)) fun V hV => by
    have := mul_mem_boundedValuationMatrices (pow_mem_boundedValuationMatrices (hm z hz V hV).2 n) (mul_mem_boundedValuationMatrices (hm z hz V hV).1 (mem_boundedValuationMatrices_one_of_mem_Kx (inv_mem (mem_Kx_of_sub_one_mem_constantExtensionSpan H hJ.2.1 hy hV))))
    rwa [mul_one, mul_one, ← pow_mul, ← zpow_natCast (V.1.valuation _)] at this)
  rwa [sub_add_cancel] at this

theorem mul_sub_one_eq_add_add_mul (a b : G X k) : (a * b).val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
  rw [Units.val_mul]; noncomm_ring

theorem mem_onePlusExtendedSubalgebra_of_sub_one_mem_span {g : G X k} (h : g.val - 1 ∈ ConstantExtensionSpan X J) : g ∈ OnePlusExtendedSubalgebra X J := Subgroup.subset_closure h

theorem sub_one_mem_constantExtensionSpan_of_mem_JJ (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : G X k} (h : g ∈ OnePlusExtendedSubalgebra X J) : g.val - 1 ∈ ConstantExtensionSpan X J := by
  induction h using Subgroup.closure_induction with
  | mem g hg => exact hg
  | one => simp
  | mul a b _ _ ha hb => rw [mul_sub_one_eq_add_add_mul]; exact add_mem (add_mem ha hb) (mul_mem_constantExtensionSpan_subalgebra ha hb)
  | inv a _ ha => exact inv_sub_one_mem_constantExtensionSpan H hJ ha

theorem onePlusExtendedSubalgebra_mono {I : NonUnitalMatrixSubalgebra ka K k} (h : ∀ y ∈ I, y ∈ J) : OnePlusExtendedSubalgebra X I ≤ OnePlusExtendedSubalgebra X J :=
  Subgroup.closure_mono fun _ hg => constantExtensionSpan_mono h hg

theorem tg_val_sub_one (g : G X k) : (tg X g).val - 1 = MatrixTwistHom X (g.val - 1) := by rw [map_sub, map_one]; rfl
theorem io_val_sub_one (g : GL (Fin k) K) : (io X g).val - 1 = MatrixBaseChangeHom X (g.val - 1) := by rw [map_sub, map_one]; rfl

theorem tg_mem_JJ (hX : X.IsValidConstantExtension) {g : G X k} (h : g ∈ OnePlusExtendedSubalgebra X J) : tg X g ∈ OnePlusExtendedSubalgebra X J :=
  (Subgroup.closure_le ((OnePlusExtendedSubalgebra X J).comap (tg X))).2 (fun g hg => mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (by rw [tg_val_sub_one]; exact twist_mem_constantExtensionSpan hX hg)) h

theorem mem_onePlusExtendedSubalgebra_one_of_sub_one_mem {g : GL (Fin k) K} (h : g.val - 1 ∈ J) : g ∈ OnePlusExtendedSubalgebra (one ka K) J :=
  mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (X := one ka K) (matrixBaseChangeHom_mem_constantExtensionSpan (X := one ka K) h)

theorem mem_onePlusExtendedSubalgebra_one_of_io_mem (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : GL (Fin k) K} (h : io X g ∈ OnePlusExtendedSubalgebra X J) : g ∈ OnePlusExtendedSubalgebra (one ka K) J := by
  have := sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ h
  rw [io_val_sub_one] at this
  exact mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (mem_of_matrixBaseChangeHom_mem_constantExtensionSpan H.ok (S := J.toSubmodule) this)

theorem exists_unit_eq_one_add_of_nil (hJ : Nil x J) {y} (hy : y ∈ J) : ∃ g : GL (Fin k) K, g.val = 1 + y := by
  obtain ⟨g, -, e⟩ := exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (V := x) (fun a b => (x.1.valuation_le_one_iff _).2 ((hJ y hy).1 a b)) (hJ y hy).2
  exact ⟨g, e⟩

theorem exists_io_eq_of_tg_fixed (H : LocalExtensionProperties X x t) {g : G X k} (h : tg X g = g) : ∃ γ, io X γ = g := by
  have key : ∀ g : G X k, tg X g = g → ∃ y, MatrixBaseChangeHom X y = g.val := fun g h => by
    choose y hy using fun a b => H.fix (g.val a b) (congrArg (fun u : G X k => u.val a b) h)
    exact ⟨Matrix.of y, Matrix.ext hy⟩
  obtain ⟨y, hy⟩ := key g h
  obtain ⟨z, hz⟩ := key g⁻¹ (by rw [map_inv, h])
  exact ⟨⟨y, z, matrixBaseChangeHom_injective (X := X) (by rw [map_mul, hy, hz, Units.mul_inv, map_one]),
    matrixBaseChangeHom_injective (X := X) (by rw [map_mul, hy, hz, Units.inv_mul, map_one])⟩, Units.ext hy⟩

theorem iterate_tg_degree_eq_self (H : LocalExtensionProperties X x t) (g : G X k) : (tg X)^[X.n] g = g := by
  have : ∀ n : ℕ, ∀ a b, ((tg X)^[n] g).val a b = (X.θ ^ n) (g.val a b) := fun n a b => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]; rfl
  ext a b
  rw [this, H.ord]; rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
