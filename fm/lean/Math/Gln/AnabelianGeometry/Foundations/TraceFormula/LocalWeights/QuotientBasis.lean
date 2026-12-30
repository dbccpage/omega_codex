import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.NormInvariance
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}

def IsBasisModulo {M : Type} [AddCommGroup M] [Module ka M] (U S : Submodule ka M) {r : ℕ} (b : Fin r → M) : Prop :=
  (∀ u, b u ∈ U) ∧ (∀ l : Fin r → ka, ∑ u, l u • b u ∈ S → l = 0) ∧ ∀ y ∈ U, ∃ l : Fin r → ka, y - ∑ u, l u • b u ∈ S

theorem exists_isBasisModulo_of_finite {M : Type} [AddCommGroup M] [Module ka M] (U S : Submodule ka M) [Module.Finite ka (U.map S.mkQ)] :
    ∃ (r : ℕ) (b : Fin r → M), IsBasisModulo U S b := by
  let β := Module.finBasis ka (U.map S.mkQ)
  choose b hb e using fun u => (β u).2
  have key : ∀ l : Fin _ → ka, S.mkQ (∑ u, l u • b u) = (∑ u, l u • β u).1 := fun l => by
    simp only [map_sum, map_smul, e, Submodule.coe_sum, Submodule.coe_smul]
  refine ⟨_, b, hb, fun l hl => ?_, fun y hy => ⟨β.repr ⟨_, y, hy, rfl⟩, ?_⟩⟩
  · refine funext (Fintype.linearIndependent_iff.1 β.linearIndependent l (Subtype.ext ?_))
    rw [← key]; exact (Submodule.Quotient.mk_eq_zero S).2 hl
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, key, β.sum_repr, sub_self]

theorem exists_finite_representatives_mod_uniformizer_pow₂ [Finite (IsLocalRing.ResidueField x.1)] (ht : B.IsUnif x t) (n : ℕ) :
    ∃ R : Set K, R.Finite ∧ ∀ a ∈ x.1, ∃ r ∈ R, x.1.valuation (a - r) ≤ x.1.valuation (t ^ n) := by
  induction n with
  | zero => exact ⟨{0}, by simp, fun a ha => ⟨0, rfl, by simpa [x.1.valuation_le_one_iff] using ha⟩⟩
  | succ n ih =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨s, hs⟩ := (IsLocalRing.residue_surjective (R := x.1)).hasRightInverse
    refine ⟨Set.image2 (fun r c => r + (s c).1 * t ^ n) R Set.univ, hR.image2 _ Set.finite_univ, fun a ha => ?_⟩
    obtain ⟨r, hr, e⟩ := h a ha
    obtain ⟨c, hc⟩ := (x.1.valuation_le_iff _ _).1 e
    refine ⟨_, ⟨r, hr, IsLocalRing.residue _ c, trivial, rfl⟩, ?_⟩
    have h1 : x.1.valuation (c - s (IsLocalRing.residue _ c) : x.1) < 1 := by
      rw [← x.1.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, hs, sub_self]
    show x.1.valuation (a - (r + _)) ≤ _
    rw [← sub_sub, ← hc, ← sub_mul, pow_succ', map_mul, map_mul]
    exact mul_le_mul' (ht.2 _ h1) le_rfl

theorem exists_isBasisModulo_of_integral [Finite (IsLocalRing.ResidueField x.1)] (ht : B.IsUnif x t) (hN : 0 ≤ N) {U S : Submodule ka (Matrix (Fin k) (Fin k) K)}
    (hU : ∀ y ∈ U, ∀ a b, y a b ∈ x.1) (hS : BoundedValuationMatrices k x (x.1.valuation (t ^ N)) ≤ S) : ∃ (r : ℕ) (b : Fin r → _), IsBasisModulo U S b := by
  lift N to ℕ using hN
  obtain ⟨R, hR, h⟩ := exists_finite_representatives_mod_uniformizer_pow₂ ht N
  have := hR.to_subtype
  have : Finite (U.map S.mkQ) := by
    refine Set.Finite.to_subtype ((Set.finite_range fun m : Fin k → Fin k → R => S.mkQ (Matrix.of fun a b => (m a b).1)).subset ?_)
    rintro _ ⟨y, hy, rfl⟩
    choose r hr e using fun a b => h _ (hU y hy a b)
    refine ⟨fun a b => ⟨r a b, hr a b⟩, ((Submodule.Quotient.eq S).2 (hS fun a b => ?_)).symm⟩
    rw [zpow_natCast]; exact e a b
  exact exists_isBasisModulo_of_finite U S

def ExtendedConstantCombination (X : Ce ka K) {I : Type} [Fintype I] (b : I → Matrix (Fin k) (Fin k) K) (a : I → X.kb) : Matrix (Fin k) (Fin k) X.L :=
  ∑ u, a u • MatrixBaseChangeHom X (b u)

variable {I : Type} [Fintype I] {U S : Submodule ka (Matrix (Fin k) (Fin k) K)}
theorem matrixGaloisTrace_extendedConstantCombination (hX : X.IsValidConstantExtension) (b : I → Matrix (Fin k) (Fin k) K) (a : I → X.kb) :
    MatrixGaloisTrace X (ExtendedConstantCombination X b a) = MatrixBaseChangeHom X (∑ u, Algebra.trace ka X.kb (a u) • b u) := by
  rw [map_sum]
  simp only [← matrixGaloisTrace_smul_baseChange hX]
  exact map_sum (AddMonoidHom.mk' (MatrixGaloisTrace X) matrixGaloisTrace_add) _ _

theorem extendedConstantCombination_sub (b : I → Matrix (Fin k) (Fin k) K) (a a' : I → X.kb) : ExtendedConstantCombination X b (a - a') = ExtendedConstantCombination X b a - ExtendedConstantCombination X b a' := by
  simp only [ExtendedConstantCombination, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem extendedConstantCombination_mem_constantExtensionSpan {A : Set (Matrix (Fin k) (Fin k) K)} {b : I → Matrix (Fin k) (Fin k) K} (h : ∀ u, b u ∈ A) (a : I → X.kb) :
    ExtendedConstantCombination X b a ∈ ConstantExtensionSpan X A := sum_mem fun u _ => Submodule.smul_mem _ _ (matrixBaseChangeHom_mem_constantExtensionSpan (h u))

theorem eq_zero_of_extendedConstantCombination_mem_span (hX : X.IsValidConstantExtension) {r : ℕ} {b : Fin r → _} (h : IsBasisModulo U S b) {a} (ha : ExtendedConstantCombination X b a ∈ ConstantExtensionSpan X S) : a = 0 := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  funext u
  by_contra h0
  obtain ⟨c, hc⟩ := Algebra.trace_surjective ka X.kb 1
  obtain ⟨s, hs, e⟩ := exists_matrixGaloisTrace_smul_eq hX ha (c / a u)
  have e' : (c / a u) • ExtendedConstantCombination X b a = ExtendedConstantCombination X b fun v => c / a u * a v := by
    simp only [ExtendedConstantCombination, Finset.smul_sum, smul_smul]
  rw [e', matrixGaloisTrace_extendedConstantCombination hX] at e
  have := congrFun (h.2.1 _ (matrixBaseChangeHom_injective e ▸ hs)) u
  rw [div_mul_cancel₀ _ h0, hc] at this
  exact one_ne_zero this

theorem baseChange_sum_eq_extendedConstantCombination (hX : X.IsValidConstantExtension) (b : I → Matrix (Fin k) (Fin k) K) (l : I → ka) :
    MatrixBaseChangeHom X (∑ u, l u • b u) = ExtendedConstantCombination X b fun u => algebraMap ka _ (l u) := by
  simp only [map_sum, matrixBaseChangeHom_smul hX, ExtendedConstantCombination]

theorem exists_sub_extendedConstantCombination_mem (hX : X.IsValidConstantExtension) {A : Set (Matrix (Fin k) (Fin k) K)} {b : I → _} (h : ∀ y ∈ A, ∃ l : I → ka, y - ∑ u, l u • b u ∈ S)
    {y} (hy : y ∈ ConstantExtensionSpan X A) : ∃ a, y - ExtendedConstantCombination X b a ∈ ConstantExtensionSpan X S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨l, hl⟩ := h s hs
    exact ⟨_, by rw [← baseChange_sum_eq_extendedConstantCombination hX, ← map_sub]; exact matrixBaseChangeHom_mem_constantExtensionSpan hl⟩
  | zero => exact ⟨0, by simp [ExtendedConstantCombination]⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, ?_⟩
    convert add_mem hu hv using 1
    simp only [ExtendedConstantCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  | smul d a _ ha =>
    obtain ⟨u, hu⟩ := ha
    refine ⟨d • u, ?_⟩
    convert Submodule.smul_mem _ d hu using 1
    simp only [ExtendedConstantCombination, Pi.smul_apply, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul]

theorem exists_extendedConstantCombination_mem_span_iff (S : Submodule ka (Matrix (Fin k) (Fin k) K)) (y : I → Matrix (Fin k) (Fin k) K) : ∃ (r : ℕ) (l : I → Fin r → ka),
    ∀ (X : Ce ka K) a, X.IsValidConstantExtension → (ExtendedConstantCombination X y a ∈ ConstantExtensionSpan X S ↔ ∀ u, ∑ w, a w * algebraMap ka _ (l w u) = 0) := by
  have : Module.Finite ka (Submodule.span ka (Set.range y)) := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨r, b, h⟩ := exists_isBasisModulo_of_finite (Submodule.span ka (Set.range y)) S
  choose l hl using fun w => h.2.2 (y w) (Submodule.subset_span ⟨w, rfl⟩)
  refine ⟨r, l, fun X a hX => ?_⟩
  have e : ExtendedConstantCombination X y a - ExtendedConstantCombination X b (fun u => ∑ w, a w * algebraMap ka _ (l w u)) ∈ ConstantExtensionSpan X S := by
    convert extendedConstantCombination_mem_constantExtensionSpan hl a using 1
    simp only [ExtendedConstantCombination, map_sub, baseChange_sum_eq_extendedConstantCombination hX, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  refine ⟨fun H => congrFun (eq_zero_of_extendedConstantCombination_mem_span hX h ((Submodule.sub_mem_iff_right _ H).1 e)), fun H => ?_⟩
  simpa [H, ExtendedConstantCombination] using e
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
