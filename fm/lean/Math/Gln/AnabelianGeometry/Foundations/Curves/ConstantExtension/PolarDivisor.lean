import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.DegreeLemmas
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_polynomial_basis {t : K} (ht : Transcendental ka t) (U : Submodule ka K) [FiniteDimensional ka U] : ∃ (ρ : ℕ) (ω : Fin ρ → K),
    (∀ R : Subalgebra ka K, t ∈ R → (∀ a ∈ U, a ∈ R) → ∀ i, ω i ∈ R) ∧ (∀ a ∈ U, ∃ f : Fin ρ → ka[X], a = ∑ i, aeval t (f i) * ω i) ∧
    LinearIndependent ka fun p : ℕ × Fin ρ => t ^ p.1 * ω p.2 := by
  letI : Algebra ka[X] K := (aeval t : ka[X] →ₐ[ka] K).toRingHom.toAlgebra
  have sm : ∀ (f : ka[X]) (a : K), f • a = aeval t f * a := fun _ _ => rfl
  have : IsScalarTower ka ka[X] K := IsScalarTower.of_algebraMap_eq fun c => ((aeval t : ka[X] →ₐ[ka] K).commutes c).symm
  have : FaithfulSMul ka[X] K := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional U).2 inferInstance
  let M : Submodule ka[X] K := Submodule.span ka[X] (s : Set K)
  have : Module.Finite ka[X] M := Module.Finite.span_of_finite _ s.finite_toSet
  have : Module.Free ka[X] M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ka[X] M
  refine ⟨_, fun i => b i, fun R tR UR i => ?_, fun a ha => ?_, ?_⟩
  · suffices ∀ a ∈ M, a ∈ R from this _ (b i).2
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact UR x (hs ▸ Submodule.subset_span hx)
    | zero => exact zero_mem _
    | add x y _ _ p q => exact add_mem p q
    | smul f x _ p => exact mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 tR) (aeval_mem_adjoin_singleton ka t)) p
  · have hm : a ∈ M := Submodule.span_le_restrictScalars ka ka[X] _ (hs ▸ ha)
    refine ⟨b.repr ⟨a, hm⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨a, hm⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  · have := linearIndependent_smul (basisMonomials ka).linearIndependent (b.linearIndependent.map' M.subtype M.ker_subtype)
    simpa [sm, aeval_monomial] using this

theorem eq_zero_of_sum_aeval_mul_eq_zero {t : K} {ρ : ℕ} {ω : Fin ρ → K} (h : LinearIndependent ka fun p : ℕ × Fin ρ => t ^ p.1 * ω p.2) (f : Fin ρ → ka[X])
    (e : ∑ i, aeval t (f i) * ω i = 0) : f = 0 := by
  funext i; ext j
  let N := Finset.univ.sup (fun i => (f i).natDegree) + j + 1
  refine linearIndependent_iff'.1 h (Finset.range N ×ˢ Finset.univ) (fun p => (f p.2).coeff p.1) ?_ (j, i) (by simp [N])
  rw [Finset.sum_product_right, ← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (f i).natDegree ≤ Finset.univ.sup fun i => (f i).natDegree := Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  rw [aeval_eq_sum_range' (n := N) (by omega), Finset.sum_mul]
  simp

variable [Finite ka] (hF : B.IsFunField ka K)
include hF

theorem riemann_roch_large_degree₂ : ∃ g c : ℤ, ∀ D : B.HDiv ka K, c < D.deg → (Module.finrank ka (B.LSp D) : ℤ) = D.deg + 1 - g := by
  obtain ⟨g, K0, om, h⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hF
  refine ⟨g, K0.deg, fun D hD => ?_⟩
  rw [← h.2.2.2.2.2.2.2 D, PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF (K0 - D) (by rw [FunctionFieldLFunctionRoots.divisor_deg_sub₆]; omega)]
  simp

theorem exists_mem_riemannRoch_space_of_le (p : P ka K → Prop) (a : K) (ha : ∀ V, ¬ p V → a ∈ V.1) : ∃ j : ℕ, ∀ D : B.HDiv ka K, (∀ V, p V → j ≤ D V) → (∀ V, 0 ≤ D V) → a ∈ B.LSp D := by
  by_cases a0 : a = 0
  · exact ⟨0, fun D _ _ => a0 ▸ zero_mem _⟩
  obtain ⟨E, hE⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.1 a a0
  obtain ⟨c, hc⟩ := E.finite_range.bddBelow
  refine ⟨c.natAbs, fun D h1 h2 => Submodule.subset_span fun V t ht => ?_⟩
  have h3 := hc ⟨V, rfl⟩
  rw [hE V t ht, PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht]
  by_cases q : p V
  · have := h1 V q; omega
  · have h4 := (V.1.valuation_le_one_iff _).2 (ha V q)
    rw [hE V t ht, ← zpow_zero (V.1.valuation t), PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht] at h4
    have := h2 V; omega

theorem exists_pole_only_at_place (x : P ka K) : ∃ t : K, ∀ V : P ka K, t ∈ V.1 ↔ V ≠ x := by
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hF
  obtain ⟨g, c, h⟩ := riemann_roch_large_degree₂ hF
  have hd := (hB.2.2.2.2.2.2.1 x).1
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℤ, 0 ≤ m ∧ c < m ∧ g < m := ⟨max 0 (max (c + 1) (g + 1)), by omega⟩
  have e : m ≤ B.HDiv.deg (Finsupp.single x m : B.HDiv ka K) := by
    rw [FunctionFieldLFunctionRoots.divisor_deg_single₅]; exact le_mul_of_one_le_right m0 (by exact_mod_cast hd)
  have h1 := h _ (m1.trans_le e)
  have := hB.2.1 0
  obtain ⟨t, t1, t2⟩ : ∃ t ∈ B.LSp (Finsupp.single x m : B.HDiv ka K), t ∉ B.LSp (0 : B.HDiv ka K) := by
    by_contra q
    push Not at q
    have := Submodule.finrank_mono (show B.LSp (Finsupp.single x m : B.HDiv ka K) ≤ B.LSp 0 from q)
    rw [hB.2.2.2.1] at this
    omega
  have h2 : ∀ V : P ka K, V ≠ x → t ∈ V.1 := fun V hV => by
    obtain ⟨u, hu⟩ := hB.1 V
    simpa [hV] using mem_riemannRochSpace_iff_inL₃.1 t1 V u hu
  refine ⟨t, fun V => ⟨fun q e => t2 (Submodule.subset_span fun W u _ => ?_), h2 V⟩⟩
  have : t ∈ W.1 := by
    by_cases w : W = x
    · rw [w, ← e]; exact q
    · exact h2 W w
  simpa using this

theorem exists_poles_exactly_on_finset (T : Finset (P ka K)) : ∃ t : K, ∀ V : P ka K, t ∈ V.1 ↔ V ∉ T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x T hx ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := exists_pole_only_at_place hF x
    refine ⟨u + t, fun V => ?_⟩
    by_cases e : V = x
    · rw [add_mem_cancel_right ((ht V).2 (e ▸ hx)), hu]; simp [e]
    · rw [add_mem_cancel_left ((hu V).2 e), ht]; simp [e]

theorem exists_poleDivisor_mem_riemannRochSpace_iff {T : Finset (P ka K)} (hT : T.Nonempty) {t : K} (ht : ∀ V : P ka K, t ∈ V.1 ↔ V ∉ T) : ∃ D : B.HDiv ka K, (∀ V ∈ T, 1 ≤ D V) ∧ (∀ V, 0 ≤ D V) ∧ 1 ≤ D.deg ∧
    ∀ (j : ℕ) a, a ∈ B.LSp (j • D) ↔ ∀ V : P ka K, V.1.valuation a ≤ if V ∈ T then V.1.valuation t ^ j else 1 := by
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hF
  obtain ⟨x, hx⟩ := hT
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 t fun e => (ht x).1 (e ▸ zero_mem _) hx
  have h1 : ∀ V ∈ T, 1 ≤ (-E.filter (· ∈ T)) V := fun V hV => by
    obtain ⟨u, hu⟩ := hB.1 V
    have : ¬ _ := fun q => (ht V).1 ((V.1.valuation_le_one_iff _).1 q) hV
    rw [hE V u hu, ← zpow_zero (V.1.valuation u), PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hu] at this
    simp [hV]; omega
  have h2 : ∀ V, 0 ≤ (-E.filter (· ∈ T)) V := fun V => by
    by_cases q : V ∈ T
    · exact zero_le_one.trans (h1 V q)
    · simp [q]
  refine ⟨-E.filter (· ∈ T), h1, h2, ?_, fun j a => ?_⟩
  · have := PrincipalDivisorDegreeZero₃.deg_nonneg (D := -E.filter (· ∈ T) - Finsupp.single x 1) (fun V => by
      by_cases q : V = x
      · subst q; simpa using h1 V hx
      · simpa [q] using h2 V)
    rw [FunctionFieldLFunctionRoots.divisor_deg_sub₆, FunctionFieldLFunctionRoots.divisor_deg_single₅] at this
    have := (hB.2.2.2.2.2.2.1 x).1
    omega
  · have e : ∀ (V : P ka K) u, B.IsUnif V u → V.1.valuation u ^ (-((j • -E.filter (· ∈ T)) V)) = if V ∈ T then V.1.valuation t ^ j else 1 := fun V u hu => by
      split_ifs with q
      · rw [hE V u hu, ← zpow_natCast, ← _root_.zpow_mul]; simp [q, mul_comm]
      · simp [q]
    rw [mem_riemannRochSpace_iff_inL₃]
    exact ⟨fun h V => by obtain ⟨u, hu⟩ := hB.1 V; rw [← e V u hu]; exact h V u hu, fun h V u hu => by rw [e V u hu]; exact h V⟩

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
