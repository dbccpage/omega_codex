import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.PadicSection.Excision.TypeTwo

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.ResidueDegree
open SectionsAndComplements.FunctionField₂ IsLocalRing Submodule
open TypeTwo (residue_eq_iff residue_ne_zero_iff)
open scoped IntermediateField

variable {L : Type} [Field L] {v : ValuationSubring L}

theorem coe_ne_zero {f : v} (h : residue v f ≠ 0) : f.1 ≠ 0 :=
  fun e => h (by rw [show f = 0 from Subtype.ext e, map_zero])

theorem div_mem_iff {f g : L} (hg : g ≠ 0) : f / g ∈ v ↔ v.valuation f ≤ v.valuation g := by
  rw [← v.valuation_le_one_iff, map_div₀, div_le_one₀ (v.valuation.pos_iff.2 hg)]

theorem exists_div (f : v) {g : v} (hg : residue v g ≠ 0) :
    ∃ q : v, q.1 = f.1 / g.1 ∧ residue v q = residue v f / residue v g := by
  obtain ⟨q, rfl⟩ := ((residue_ne_zero_iff_isUnit g).1 hg).dvd (a := f)
  exact ⟨q, by simp [coe_ne_zero hg], by rw [map_mul, mul_div_cancel_left₀ _ hg]⟩

theorem exists_residue_eq {f : v} {g : L} (h : v.valuation (f.1 - g) < 1) :
    ∃ hg : g ∈ v, residue v ⟨g, hg⟩ = residue v f :=
  ⟨by simpa using sub_mem f.2 (v.mem_of_valuation_le_one _ h.le), (residue_eq_iff.2 h).symm⟩

variable (v) in
def ReducesInto (A B : Type) [Field A] [Field B] [Algebra A L] [Algebra B (ResidueField v)] : Prop :=
  ∀ (a : A) (f : v), f.1 = algebraMap A L a → ∃ b : B, algebraMap B _ b = residue v f

namespace ReducesInto
variable {A B ι : Type} [Field A] [Field B] [Algebra A L] [Algebra B (ResidueField v)] {f : ι → v}

theorem exists_unit (h : ReducesInto v A B) (hf : LinearIndependent B fun i => residue v (f i))
    {c : ι →₀ A} (hc : c ≠ 0) : ∃ (a : A) (g : v), a ≠ 0 ∧ residue v g ≠ 0 ∧
      (c.sum fun i a => a • (f i).1) = algebraMap A L a * g ∧
      residue v g ∈ span B (Set.range fun i => residue v (f i)) := by
  obtain ⟨j, hj, hmax⟩ := c.support.exists_max_image (fun i => v.valuation (algebraMap A L (c i)))
    (Finsupp.support_nonempty_iff.2 hc)
  have h0 := Finsupp.mem_support_iff.1 hj
  have h0' : algebraMap A L (c j) ≠ 0 := by simpa using h0
  have hmem (i) : algebraMap A L (c i / c j) ∈ v := by
    by_cases hi : c i = 0
    · simp [hi]
    · rw [map_div₀, div_mem_iff h0']
      exact hmax i (Finsupp.mem_support_iff.2 hi)
  choose b hb using fun i => h _ ⟨_, hmem i⟩ rfl
  have hres : residue v (∑ i ∈ c.support, ⟨_, hmem i⟩ * f i) =
      ∑ i ∈ c.support, b i • residue v (f i) := by
    simp only [map_sum, map_mul, Algebra.smul_def, hb]
  refine ⟨c j, ∑ i ∈ c.support, ⟨_, hmem i⟩ * f i, h0, fun e => ?_, ?_, ?_⟩
  · have hbj := hb j
    rw [linearIndependent_iff'.1 hf _ b (hres.symm.trans e) j hj,
      show (⟨_, hmem j⟩ : v) = 1 from Subtype.ext (by simp [h0])] at hbj
    simp at hbj
  · simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, MulMemClass.coe_mul,
      Algebra.smul_def, map_div₀, ← mul_assoc, mul_div_cancel₀ _ h0']
  · rw [hres]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

theorem linearIndependent (h : ReducesInto v A B)
    (hf : LinearIndependent B fun i => residue v (f i)) : LinearIndependent A fun i => (f i).1 := by
  refine linearIndependent_iff.2 fun c hc => by_contra fun h0 => ?_
  obtain ⟨a, g, ha, hg, e, -⟩ := h.exists_unit hf h0
  exact mul_ne_zero (by simpa using ha) (coe_ne_zero hg) (e.symm.trans hc)

theorem residue_mem (h : ReducesInto v A B) (hf : LinearIndependent B fun i => residue v (f i))
    {K : IntermediateField B (ResidueField v)} (hK : ∀ i, residue v (f i) ∈ K) {x : v} {y z : L}
    (hy : y ∈ span A (Set.range fun i => (f i).1)) (hz : z ∈ span A (Set.range fun i => (f i).1))
    (hx : x.1 = y / z) : residue v x ∈ K := by
  by_cases h0 : residue v x = 0
  · exact h0 ▸ zero_mem _
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  obtain ⟨a, g, -, hg, e, m⟩ := h.exists_unit hf (c := c) fun e => coe_ne_zero h0 (by simp [hx, e])
  obtain ⟨a', g', -, hg', e', m'⟩ :=
    h.exists_unit hf (c := d) fun e => coe_ne_zero h0 (by simp [hx, e])
  obtain ⟨q, hq, hres⟩ := exists_div (x * g') hg
  obtain ⟨b, hb⟩ := h (a / a') q (by
    have := coe_ne_zero hg
    have := coe_ne_zero hg'
    rw [hq, MulMemClass.coe_mul, hx, e, e', map_div₀]
    field_simp)
  have hle : span B (Set.range fun i => residue v (f i)) ≤ K.toSubalgebra.toSubmodule :=
    span_le.2 (Set.range_subset_iff.2 hK)
  rw [show residue v x = algebraMap B _ b * residue v g / residue v g' by
    rw [hb, hres, map_mul]; field_simp]
  exact div_mem (mul_mem (K.algebraMap_mem b) (hle m)) (hle m')

theorem transcendental_iff_linearIndependent {K E : Type} [Field K] [Field E] [Algebra K E] {t : E} :
    Transcendental K t ↔ LinearIndependent K fun i : ℕ => t ^ i := by
  have e : (fun i : ℕ => t ^ i) = (Polynomial.aeval t).toLinearMap ∘ Polynomial.basisMonomials K := by
    ext
    simp
  rw [transcendental_iff_injective, e]
  exact ⟨fun h => (Polynomial.basisMonomials K).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    fun h => LinearMap.injective_of_linearIndependent (Polynomial.basisMonomials K).span_eq h⟩

theorem isAlgebraic (h : ReducesInto v A B) {t : v} (ht : IsAlgebraic A t.1) :
    IsAlgebraic B (residue v t) := by
  by_contra hn
  refine transcendental_iff_linearIndependent.2 (h.linearIndependent (f := fun i : ℕ => t ^ i) ?_) ht
  simpa only [map_pow] using transcendental_iff_linearIndependent.1 hn

theorem mem_adjoin_of_transcendental (h : ReducesInto v A B) {t x : v}
    (ht : Transcendental B (residue v t)) (hx : x.1 ∈ A⟮t.1⟯) : residue v x ∈ B⟮residue v t⟯ := by
  obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_simple_iff A _).1 hx
  have hs (P : Polynomial A) : P.aeval t.1 ∈ span A (Set.range fun i : ℕ => (t ^ i).1) := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  refine h.residue_mem (f := fun i : ℕ => t ^ i) ?_ (fun i => ?_) (hs P) (hs Q) e
  · simpa only [map_pow] using transcendental_iff_linearIndependent.1 ht
  · rw [map_pow]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) i

theorem mem_adjoin_of_inert (h : ReducesInto v A B) {n : ℕ} (hn : n.Prime) {s x : v} {a : A} {u : B}
    (ha : s.1 ^ n = algebraMap A L a) (hu : residue v s ^ n = algebraMap B _ u) (hne : ∀ b, b ^ n ≠ u)
    {P : Polynomial A} (hx : P.aeval s.1 = x.1) : residue v x ∈ B⟮residue v s⟯ := by
  have hs (P : Polynomial A) : P.aeval s.1 ∈ span A (Set.range fun i : Fin n => (s ^ i.1).1) := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun i _ => smul_mem _ _ ?_
    rw [← Nat.div_add_mod i n, pow_add, pow_mul, ha, ← map_pow, ← Algebra.smul_def]
    exact smul_mem _ _ (subset_span ⟨⟨_, Nat.mod_lt i hn.pos⟩, rfl⟩)
  have hli := linearIndependent_pow (K := B) (residue v s)
  rw [← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hn hne) (by simp [hu])
    (Polynomial.monic_X_pow_sub_C u hn.ne_zero), Polynomial.natDegree_X_pow_sub_C] at hli
  refine h.residue_mem (f := fun i : Fin n => s ^ i.1) (by simpa only [map_pow] using hli)
    (fun i => ?_) (hs P) (hs 1) (by simp [hx])
  rw [map_pow]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

end ReducesInto

theorem exists_approximation (E : Subfield L) {n : ℕ} (hn : residue v n ≠ 0) {s : v}
    (hs : s.1 ^ n ∈ E) (N : ℕ) : ∃ h : v, h.1 ∈ E ∧ (s - 1) ^ (N + 1) ∣ s - h := by
  obtain ⟨m, hm, -⟩ := exists_div 1 hn
  have hmn : m * n = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, hm, div_mul_cancel₀ _ (coe_ne_zero hn)])
  induction N with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨h, hE, hd⟩ := ih
    refine ⟨h + m * (s ^ n - h ^ n), add_mem hE (mul_mem ?_ (sub_mem hs (pow_mem hE n))), ?_⟩
    · rw [hm]
      exact div_mem (one_mem _) (by simp)
    have e₁ : Ideal.Quotient.mk (.span {s - 1}) s = Ideal.Quotient.mk _ 1 :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    have e₂ : Ideal.Quotient.mk (.span {s - 1}) s = Ideal.Quotient.mk _ h :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((dvd_pow_self _ N.succ_ne_zero).trans hd))
    have e : s - 1 ∣ n - ∑ i ∈ Finset.range n, s ^ i * h ^ (n - 1 - i) := by
      rw [← Ideal.Quotient.eq_zero_iff_dvd]
      simp [← e₂, e₁]
    rw [pow_succ]
    exact (mul_dvd_mul hd e).trans ⟨m, by
      linear_combination m * geom_sum₂_mul s h n - (s - h) * hmn⟩

theorem exists_lipschitz {A : Type} [Field A] [Algebra A L] (P : Polynomial A) : ∃ c : v.ValueGroup,
    ∀ s h : v, v.valuation (P.aeval s.1 - P.aeval h.1) ≤ c * v.valuation (s - h : v) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨⟨c, hc⟩, d, hd⟩ := And.intro hP hQ
    refine ⟨max c d, fun s h => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact v.valuation.map_add_le ((hc s h).trans (by gcongr; simp)) ((hd s h).trans (by gcongr; simp))
  | monomial i a =>
    refine ⟨v.valuation (algebraMap A L a), fun s h => ?_⟩
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow s h i
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub, map_mul]
    gcongr
    exact (v.valuation_le_iff _ _).2 ⟨q, congrArg Subtype.val ((mul_comm _ _).trans hq.symm)⟩

section Genus
open KaehlerDifferential (D)
variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k' F']
  (e : k ≃+* k') (f : F ≃+* F') (h : ∀ a, f (algebraMap k F a) = algebraMap k' F' (e a))
include h

theorem exists_map_regular : ∃ φ : Ω[F⁄k] →+ Ω[F'⁄k'], (∀ (a : F) ω, φ (a • ω) = f a • φ ω) ∧
    (∀ a, φ (D k F a) = D k' F' (f a)) ∧ ∀ ω ∈ regular k F, φ ω ∈ regular k' F' := by
  let := e.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  let := (f.toRingHom.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := .of_algebraMap_eq h
  have : Algebra.IsIntegral F F' := Algebra.isIntegral_of_surjective f.surjective
  exact ⟨(KaehlerDifferential.map k k' F F').toAddMonoidHom,
    fun a ω => ((KaehlerDifferential.map k k' F F').map_smul a ω).trans (algebraMap_smul F' a _).symm,
    KaehlerDifferential.map_D k k' F F', fun _ => Basic.map_mem_regular k' F'⟩

theorem genus_le : genus k F ≤ genus k' F' := by
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := exists_map_regular e f h
  obtain ⟨ψ, ψ₁, ψ₂, -⟩ := exists_map_regular e.symm f.symm fun a => f.injective (by simp [h])
  have inv : Function.LeftInverse ψ φ := fun ω => by
    induction (KaehlerDifferential.span_range_derivation k F).ge (mem_top (x := ω))
      using span_induction with
    | mem _ hx => obtain ⟨a, rfl⟩ := hx; simp [φ₂, ψ₂]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [φ₁, ψ₁, hx]
  refine rank_le_of_surjective_injective e
    (.mk' (fun ω => ⟨φ ω, φ₃ _ ω.2⟩) fun _ _ => Subtype.ext (φ.map_add _ _)) e.surjective
    (fun _ _ H => Subtype.ext (inv.injective (congrArg Subtype.val H))) fun a ω => Subtype.ext ?_
  change φ (a • ω.1) = e a • φ ω
  rw [← algebraMap_smul F a, φ₁, h, algebraMap_smul]

theorem genus_congr : genus k F = genus k' F' :=
  (genus_le e f h).antisymm (genus_le e.symm f.symm fun a => f.injective (by simp [h]))

end Genus
end MainClauses.AnabelianReciprocity.PadicSection.Excision.ResidueDegree
