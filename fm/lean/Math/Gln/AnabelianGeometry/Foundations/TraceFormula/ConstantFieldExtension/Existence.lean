import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Existence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Galois
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.SplittingFieldFrobenius
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_constantExtension_of_degree [Finite ka] (hK : B.IsFunField ka K) {n : ℕ} (hn : 1 ≤ n) : ∃ X : Ce ka K, X.IsValidConstantExtension ∧ X.n = n ∧ Nonempty (X.L →ₐ[K] Cl K) := by
  obtain ⟨kb, L, i1, i2, i3, i4, i5, bl, hC⟩ := FunctionFieldLFunctionRoots₂.constantExtension_exists_holds ka K n hK hn
  obtain ⟨-, hfd, hdeg⟩ := FunctionFieldLFunctionRoots₂.constantExtension_finrank_eq ka K kb L n bl hK hC hn
  have := FunctionFieldLFunctionRoots₂.constantExtension_isGalois ka K kb L n bl hK hC hn
  obtain ⟨hcard, hF, hc, hcl, -⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  have : Finite kb := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : FiniteDimensional ka kb := Module.Finite.of_finite
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := kbˣ)
  set r : L := algebraMap kb L u with hr
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  have hiu : IsIntegral ka (u : kb) := Algebra.IsIntegral.isIntegral _
  have hrg : aeval r ((minpoly ka (u : kb)).map (algebraMap ka K)) = 0 := by
    have e : (algebraMap K L).comp (algebraMap ka K) = (algebraMap kb L).comp (algebraMap ka kb) := RingHom.ext hc
    rw [aeval_def, eval₂_map, e, hr, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hcoef : ∀ i, ∃ a : ka, algebraMap ka K a = (minpoly K r).coeff i := fun i =>
    hK.2.2 _ (isIntegral_coeff_of_dvd _ (minpoly K r) (minpoly.monic hiu) (minpoly.monic hint) (minpoly.dvd K r hrg) i).isAlgebraic
  obtain ⟨p, hp⟩ := CharP.exists ka
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨m, hpp, hcd⟩ := FiniteField.card ka p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : ExpChar L p := ExpChar.prime hpp
  have hq' : Nat.card ka = p ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card, hcd]
  have hcq : ∀ i, ((minpoly K r).coeff i) ^ (p ^ (m : ℕ)) = (minpoly K r).coeff i := by
    intro i
    obtain ⟨a, ha⟩ := hcoef i
    rw [← ha, ← map_pow, ← hcd, FiniteField.pow_card]
  have h0 : aeval (r ^ Nat.card ka) (minpoly K r) = 0 := by
    rw [hq', FunctionFieldLFunctionRoots.frobenius_aeval_pow_char_pow_of_coeff_fixed p m _ hcq r, minpoly.aeval, zero_pow (pow_pos hpp.pos _).ne']
  have heq : minpoly K r = minpoly K (r ^ Nat.card ka) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h0 (minpoly.monic hint)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) L).1 heq.symm
  have hσ : σ r = r ^ Nat.card ka := hσ
  refine ⟨{kb := kb, L := L, θ := σ, n := n}, ⟨‹_›, hK, hF, hdeg, fun c => (hc c).symm, fun c => ?_, ?_⟩, rfl, ⟨IsAlgClosed.lift⟩⟩
  · show σ (algebraMap kb L c) = algebraMap kb L c ^ Nat.card ka
    by_cases h : c = 0
    · subst h; simp [show Nat.card ka ≠ 0 by omega]
    · obtain ⟨i, hi⟩ := hu (Units.mk0 c h)
      have : c = (u : kb) ^ i := by simpa using (congrArg Units.val hi).symm
      rw [this, map_pow, map_pow, ← hr, hσ, ← pow_mul, ← pow_mul, mul_comm]
  · show Algebra.adjoin K (Set.range (algebraMap kb L)) = ⊤
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x]
    refine eq_top_iff.2 fun a _ => ?_
    have : a ∈ Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap kb L)) := hcl ▸ trivial
    exact this

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
