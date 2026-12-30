import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.ParahoricMatrices
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UnipotentMatrices
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section mat
variable {F : Type} [Field F] {n : ℕ}
def HasIdentityLowerRows (a : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Prop :=
  ∀ i, i ≠ 0 → ∀ j, a i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j

theorem UT_of_NS {a : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (h : HasIdentityLowerRows a) : IsBlockUpperTriangular₅ a :=
  fun i hi => by rw [h i hi, one_apply_ne hi]

theorem hasIdentityLowerRows_mul_apply {a : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (h : HasIdentityLowerRows a)
    (b : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i) (hi : i ≠ 0) (j) : (a * b) i j = b i j := by
  have : (a * b) i j = ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * b) i j := by
    rw [mul_apply, mul_apply]; exact Finset.sum_congr rfl fun c _ => by rw [h i hi]
  rw [this, Matrix.one_mul]

theorem hasIdentityLowerRows_mul {a b : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (ha : HasIdentityLowerRows a) (hb : HasIdentityLowerRows b) : HasIdentityLowerRows (a * b) :=
  fun i hi j => by rw [hasIdentityLowerRows_mul_apply ha b i hi, hb i hi]

theorem hasIdentityLowerRows_of_mul_eq_one {a b : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (ha : HasIdentityLowerRows a) (e : a * b = 1) : HasIdentityLowerRows b :=
  fun i hi j => by rw [← hasIdentityLowerRows_mul_apply ha b i hi, e]

theorem hasIdentityLowerRows_one : HasIdentityLowerRows (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := fun _ _ _ => rfl

theorem hasIdentityLowerRows_conj {a M' M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (ha : HasIdentityLowerRows a) (hM : IsBlockUpperTriangular₅ M') (e : M' * M = 1) :
    HasIdentityLowerRows (M' * a * M) := by
  intro i hi j
  have h1 : (M' * a) i = M' i := by
    funext c
    have : (M' * a) i c = (M' * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) i c := by
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = 0
      · subst hb; rw [hM i hi, zero_mul, zero_mul]
      · rw [ha b hb]
    rw [this, Matrix.mul_one]
  rw [mul_apply]
  simp_rw [h1]
  rw [← mul_apply, e]
end mat

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}

theorem opp_c (hs : SplitE E₀ w) : Opp E₀ w (conjPlace k w) := by
  obtain ⟨p, hp, hpw⟩ := AdelicSimilitudeGroup.ex_prime w
  obtain ⟨x, hxw, hxE, hxc⟩ := hs
  exact ⟨⟨p, hp, hpw, by rw [AdelicSimilitudeGroup.mem_cPl, AdelicSimilitudeGroup.cc_nat]; exact hpw⟩, x, hxw, hxE, hxc⟩

theorem sim_mul {a b : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν μ : (RationalFiniteAdeles k)ˣ} (ha : Sim C 1 a ν) (hb : Sim C 1 b μ) :
    Sim C 1 (a * b) (ν * μ) := by
  simp only [Sim, ← Algebra.TensorProduct.one_def, mul_one, Units.val_mul, adjointInvolution_mul] at *
  rw [mul_assoc, ← mul_assoc (dag B _ a.val), ha, cen, ← mul_assoc, hb]
  simp [mul_comm]

theorem sim_inv {a : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} (ha : Sim C 1 a ν) : Sim C 1 a⁻¹ ν⁻¹ := by
  simp only [Sim, ← Algebra.TensorProduct.one_def, mul_one] at *
  have h1 : dag B (adc C) (a⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * dag B (adc C) a.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have h2 : ((((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) : Ad k ⊗[k] B) * ((((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.mul_inv]
    simp [Algebra.TensorProduct.one_def]
  have h3 : dag B (adc C) (a⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) = a.val := by
    rw [← ha, ← mul_assoc, h1, one_mul]
  calc _ = dag B (adc C) (a⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) *
        ((((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1)) * (a⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h3, ← cen, mul_assoc, Units.mul_inv, mul_one]

theorem v_mul (ν μ : (RationalFiniteAdeles k)ˣ) : Valued.v ((((ν * μ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) w) =
    Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) * Valued.v (((μ : RationalFiniteAdeles k) : Ad k) w) := by
  rw [Units.val_mul, Subring.coe_mul, ad_mul, map_mul]

theorem v_inv (ν : (RationalFiniteAdeles k)ˣ) (h : Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) = 1) :
    Valued.v ((((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) w) = 1 := by
  have := v_mul (w := w) ν ν⁻¹
  rw [mul_inv_cancel, h, one_mul, Units.val_one, Subring.coe_one] at this
  rw [← this]; exact map_one _

theorem actsTriviallyOnIgusa_iff₂ (δ : UnitarySimilitudeGroupType B C) : ActsTriviallyOnIgusa ψ E₀ δ ↔ HasIdentityLowerRows (cw ψ δ) ∧ Valued.v (cw ψ δ 0 0) = 1 ∧
    (∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
    ∃ ν, Sim C (1 : B) δ.1 ν ∧ Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) = 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi j => ?_, h2, h4⟩
    by_cases hj : j = 0
    · subst hj; rw [h1 i hi, one_apply_ne hi]
    · rw [h3 i j hi hj, one_apply]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨UT_of_NS h1, h2, fun i j hi _ => by rw [h1 i hi, one_apply], h3⟩

theorem pr_val_mul (a b : UnitarySimilitudeGroupType B C) (u : Pl k) : pr B u ((a * b).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
    pr B u (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * pr B u (b.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
  rw [← map_mul]; rfl

theorem pr_val_one (u : Pl k) : pr B u ((1 : UnitarySimilitudeGroupType B C).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := map_one _

theorem pr_inv (a : UnitarySimilitudeGroupType B C) (u : Pl k) (h : pr B u (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    pr B u ((a⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have := pr_val_mul a a⁻¹ u
  rwa [mul_inv_cancel, pr_val_one, h, one_mul, eq_comm] at this

theorem actsTriviallyOnIgusa_one₃ : ActsTriviallyOnIgusa ψ E₀ (1 : UnitarySimilitudeGroupType B C) := by
  rw [actsTriviallyOnIgusa_iff₂, splitComponent_one]
  refine ⟨hasIdentityLowerRows_one, by simp, fun u _ _ => pr_val_one u, 1, by
    simp [Sim, dagger_one, ← Algebra.TensorProduct.one_def], ?_⟩
  simp only [Units.val_one, Subring.coe_one]; exact map_one _

theorem actsTriviallyOnIgusa_mul₂ {a b : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) (hb : ActsTriviallyOnIgusa ψ E₀ b) : ActsTriviallyOnIgusa ψ E₀ (a * b) := by
  rw [actsTriviallyOnIgusa_iff₂] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, μ, b4, b5⟩ := hb
  refine ⟨by rw [splitComponent_mul]; exact hasIdentityLowerRows_mul a1 b1, ?_, fun u hu ho => ?_, ν * μ, sim_mul a4 b4, ?_⟩
  · rw [splitComponent_mul, mul_zero_zero_of_isBlockUpperTriangular (UT_of_NS b1), map_mul, a2, b2, one_mul]
  · rw [pr_val_mul, a3 u hu ho, b3 u hu ho, one_mul]
  · rw [v_mul, a5, b5, one_mul]

theorem actsTriviallyOnIgusa_inv₂ {a : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) : ActsTriviallyOnIgusa ψ E₀ a⁻¹ := by
  rw [actsTriviallyOnIgusa_iff₂] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  refine ⟨hasIdentityLowerRows_of_mul_eq_one a1 (splitComponent_mul_inv ψ a), ?_, fun u hu ho => pr_inv a u (a3 u hu ho), ν⁻¹, sim_inv a4, v_inv ν a5⟩
  have h00 : cw ψ a⁻¹ 0 0 * cw ψ a 0 0 = 1 := by
    rw [← mul_zero_zero_of_isBlockUpperTriangular (UT_of_NS a1), splitComponent_inv_mul, one_apply_eq]
  have := congrArg Valued.v h00
  rwa [map_mul, a2, mul_one, map_one] at this
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section unip
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}
theorem NS_Un (y : Fin (n + 1) → Ew E w) : HasIdentityLowerRows (FirstRowUnipotentMatrix y) := fun i hi j => by
  rw [Un_apply_eq_one_add_ite, if_neg hi, add_zero]
theorem Un_zero_zero_eq_one (y : Fin (n + 1) → Ew E w) (h : y 0 = 0) : FirstRowUnipotentMatrix y 0 0 = 1 := by
  rw [Un_apply_eq_one_add_ite, if_pos rfl, h, add_zero, one_apply_eq]
theorem intM_Un_of_valuation_le_one (y : Fin (n + 1) → Ew E w) (h : ∀ j, Valued.v (y j) ≤ 1) : IsIntegralLocalMatrix₂ (FirstRowUnipotentMatrix y) := fun i j => by
  rw [Un_apply_eq_one_add_ite]
  refine Valuation.map_add_le _ (isIntegralLocalMatrix_one i j) ?_
  split_ifs
  · exact h j
  · simp
end unip

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} (J : Inc (C := C) ψ) (hs : SplitE E₀ w)
include J hs

theorem ι_comp (g : GLw w (n + 1)) (u : Pl k) (hu : u ≠ w) (ho : ¬ Opp E₀ w u) :
    pr B u ((J.ι g).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  obtain ⟨g', hg', e⟩ := J.atW g
  rw [← e]
  exact (mem_localUnitarySubgroup_iff₂ C).1 hg' u hu fun h => ho (h ▸ opp_c hs)

theorem actsTriviallyOnIgusa_iota_of_hasIdentityLowerRows {g : GLw w (n + 1)} (h1 : HasIdentityLowerRows g.val) (h2 : Valued.v (g.val 0 0) = 1) :
    ActsTriviallyOnIgusa ψ E₀ (J.ι g) := by
  rw [actsTriviallyOnIgusa_iff₂, J.splitComponent_inclusion]
  refine ⟨h1, h2, ι_comp J hs g, 1, ?_, ?_⟩
  · obtain ⟨g', hg', e⟩ := J.atW g
    rw [AdelicSimilitudeGroup.sim_iff, ← e, (mem_U C).1 g'.2]
    simp [Algebra.TensorProduct.one_def]
  · simp only [Units.val_one, Subring.coe_one]; exact map_one _

theorem actsTriviallyOnIgusa_iota_unipotent (y : Fin (n + 1) → Ew k w) (h : y 0 = 0) : ActsTriviallyOnIgusa ψ E₀ (J.ι (uG y h)) :=
  actsTriviallyOnIgusa_iota_of_hasIdentityLowerRows J hs (NS_Un y) (by rw [firstRowUnipotentUnit_val, Un_zero_zero_eq_one y h]; exact map_one _)

theorem actsTriviallyOnIgusa_conj₃ {a m : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) (hm : m ∈ MM (C := C) ψ) : ActsTriviallyOnIgusa ψ E₀ (m⁻¹ * a * m) := by
  have hm' : m⁻¹ ∈ MM (C := C) ψ := inv_mem hm
  rw [J.mem_levi_aux] at hm hm'
  rw [actsTriviallyOnIgusa_iff₂] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  obtain ⟨μ, hμ⟩ := m.1.2 |> fun h => (show ∃ μ, Sim C 1 (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) μ from m.2)
  have hi : cw ψ m⁻¹ 0 0 * cw ψ m 0 0 = 1 := by
    rw [← col_mul _ _ hm.1, splitComponent_inv_mul, one_apply_eq]
  refine ⟨by rw [splitComponent_mul, splitComponent_mul]; exact hasIdentityLowerRows_conj a1 hm'.1 (splitComponent_inv_mul ψ m), ?_, fun u hu ho => ?_,
    μ⁻¹ * ν * μ, ?_, ?_⟩
  · rw [splitComponent_mul, splitComponent_mul, col_mul _ _ hm.1, col_mul _ _ (UT_of_NS a1), map_mul, map_mul, a2, mul_one, ← map_mul, hi,
      map_one]
  · rw [pr_val_mul, pr_val_mul, a3 u hu ho, mul_one, ← pr_val_mul, inv_mul_cancel, pr_val_one]
  · exact sim_mul (sim_mul (sim_inv hμ) a4) hμ
  · rw [v_mul, v_mul, a5, mul_one, ← v_mul, inv_mul_cancel]
    simp only [Units.val_one, Subring.coe_one]; exact map_one _

theorem actsTriviallyOnIgusa_rest₂ {a : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) : ActsTriviallyOnIgusa ψ E₀ (J.rest a) := by
  have h := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a).1 ha
  have hι : ActsTriviallyOnIgusa ψ E₀ (J.ι (cwG ψ a)) := actsTriviallyOnIgusa_iota_of_hasIdentityLowerRows J hs (by rw [val_splitComponentGL]; exact h.1) (by rw [val_splitComponentGL]; exact h.2.1)
  exact actsTriviallyOnIgusa_mul₂ (actsTriviallyOnIgusa_inv₂ hι) ha

theorem cl6 {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) {b : UnitarySimilitudeGroupType B C} (hb : b ∈ K) (hP : InP ψ b) :
    ∃ u : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MM (C := C) ψ := by
  have hut : IsBlockUpperTriangular₅ (cw ψ b) := hP
  obtain ⟨-, ht0⟩ := isBlockUpperTriangular_of_mul_eq_one hut (splitComponent_inv_mul ψ b)
  have hi : cw ψ b⁻¹ 0 0 * cw ψ b 0 0 = 1 := by rw [← col_mul _ _ hut, splitComponent_inv_mul, one_apply_eq]
  set t := cw ψ b 0 0
  have hti : t⁻¹ = cw ψ b⁻¹ 0 0 := (eq_inv_of_mul_eq_one_left hi).symm
  set y : Fin (n + 1) → Ew k w := cut (fun j => t⁻¹ * cw ψ b 0 j)
  have hy0 : y 0 = 0 := cut_zero _
  have hyj : ∀ j, j ≠ 0 → y j = t⁻¹ * cw ψ b 0 j := fun j hj => cut_ne _ hj
  have hyi : ∀ j, Valued.v (y j) ≤ 1 := fun j => by
    by_cases hj : j = 0
    · subst hj; rw [hy0, map_zero]; exact zero_le
    · rw [hyj j hj, map_mul, hti]
      exact mul_le_one' (hK.1 _ (inv_mem hb) 0 0) (hK.1 _ hb 0 j)
  have hyi' : ∀ j, Valued.v ((-y) j) ≤ 1 := fun j => by
    rw [Pi.neg_apply, Valuation.map_neg]; exact hyi j
  refine ⟨J.ι (uG y hy0), actsTriviallyOnIgusa_iota_unipotent J hs y hy0, J.ι_K hK ⟨?_, ?_⟩, ?_⟩
  · rw [firstRowUnipotentUnit_val]; exact intM_Un_of_valuation_le_one y hyi
  · rw [firstRowUnipotentUnit_inv_val]; exact intM_Un_of_valuation_le_one _ hyi'
  · rw [J.mem_levi_aux, splitComponent_mul, ← map_inv, J.splitComponent_inclusion, firstRowUnipotentUnit_inv_val]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [mul_firstRowUnipotent_apply, hut i hi, zero_mul, add_zero]
    · rw [mul_firstRowUnipotent_apply, Pi.neg_apply, hyj j hj, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      exact add_neg_cancel _

theorem cl8 {δ a : UnitarySimilitudeGroupType B C} (hδ : δ ∈ MM (C := C) ψ) (hsl : Slope ψ δ) (ha : ActsTriviallyOnIgusa ψ E₀ a) :
    ∃ u n₀ : UnitarySimilitudeGroupType B C, ActsTriviallyOnIgusa ψ E₀ u ∧ ActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MM (C := C) ψ ∧ δ * a = u * (δ * n₀) * u⁻¹ := by
  have hδ' := (J.mem_levi_aux).1 hδ
  have hN := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a).1 ha
  obtain ⟨a1, a2, -, -⟩ := hN
  set s := cw ψ a 0 0
  have hs0 : s ≠ 0 := fun e => by rw [e, map_zero] at a2; exact zero_ne_one a2
  set r : Fin (n + 1) → Ew k w := cut (fun j => s⁻¹ * cw ψ a 0 j)
  have hr0 : r 0 = 0 := cut_zero _
  have hrj : ∀ j, j ≠ 0 → r j = s⁻¹ * cw ψ a 0 j := fun j hj => cut_ne _ hj
  set h := uG r hr0
  set n₀ := a * (J.ι h)⁻¹ with hn₀
  have hIN : ActsTriviallyOnIgusa ψ E₀ n₀ := actsTriviallyOnIgusa_mul₂ ha (actsTriviallyOnIgusa_inv₂ (actsTriviallyOnIgusa_iota_unipotent J hs r hr0))
  have hcn : cw ψ n₀ = cw ψ a * FirstRowUnipotentMatrix (-r) := by rw [hn₀, splitComponent_mul, ← map_inv, J.splitComponent_inclusion, firstRowUnipotentUnit_inv_val]
  have hBD : IsBlockDiagonal₂ (cw ψ n₀) := by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [hcn, mul_firstRowUnipotent_apply, UT_of_NS a1 i hi, zero_mul, add_zero]
    · rw [hcn, mul_firstRowUnipotent_apply, Pi.neg_apply, hrj j hj, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      exact add_neg_cancel _
  have hNS : HasIdentityLowerRows (cw ψ n₀) := ((actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) n₀).1 hIN).1
  have hv00 : Valued.v (cw ψ n₀ 0 0) = 1 := ((actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) n₀).1 hIN).2.1
  have hnM : n₀ ∈ MM (C := C) ψ := (J.mem_levi_aux).2 hBD
  set D := δ * n₀ with hD
  have hDM : D ∈ MM (C := C) ψ := mul_mem hδ hnM
  have hDB := (J.mem_levi_aux).1 hDM
  have hD00 : cw ψ D 0 0 = cw ψ δ 0 0 * cw ψ n₀ 0 0 := by rw [hD, splitComponent_mul, col_mul _ _ hBD.1]
  have hDij : ∀ i j, i ≠ 0 → j ≠ 0 → cw ψ D i j = cw ψ δ i j := fun i j hi hj => by
    rw [hD, splitComponent_mul, mul_apply, Finset.sum_eq_single j (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [hNS j hj, one_apply_eq, mul_one]
    · by_cases hb0 : b = 0
      · subst hb0; rw [hBD.2 j hj, mul_zero]
      · rw [hNS b hb0, one_apply_ne hb, mul_zero]
  have hDs : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (cw ψ D i j) < Valued.v (cw ψ D 0 0) := fun i j hi hj => by
    rw [hDij i j hi hj, hD00, map_mul, hv00, mul_one]; exact hsl.2 i j hi hj
  obtain ⟨y, hy0, hy⟩ := solve Valued.v (cw ψ D) hDs (fun j => cw ψ D 0 0 * r j)
  set g := uG y hy0
  refine ⟨J.ι g, n₀, actsTriviallyOnIgusa_iota_unipotent J hs y hy0, hIN, hnM, ?_⟩
  have hmat : cwG ψ D * (h * g) * (cwG ψ D)⁻¹ = g := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, val_splitComponentGL, firstRowUnipotentUnit_val, firstRowUnipotentUnit_val, Un_mul_Un_eq_Un_add _ _ hr0]
    ext i j
    rw [mul_firstRowUnipotent_apply, Un_mul_apply]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      congr 1
      by_cases hj : j = 0
      · subst hj
        rw [Pi.add_apply, hr0, hy0, add_zero, mul_zero, vecMul, dotProduct,
          Finset.sum_eq_zero fun c _ => ?_]
        by_cases hc : c = 0
        · subst hc; rw [hy0, zero_mul]
        · rw [hDB.1 c hc, mul_zero]
      · have := hy j hj
        rw [Pi.add_apply, mul_add, ← this]; ring
    · rw [if_neg hi, hDB.1 i hi, zero_mul]
  have hc := J.conj D (h * g)
  rw [hmat, map_mul] at hc
  have e1 : δ * a = D * J.ι h := by rw [hD, hn₀]; group
  have hfin : D * J.ι h * J.ι g = J.ι g * D := by
    calc D * J.ι h * J.ι g = D * (J.ι h * J.ι g) * D⁻¹ * D := by group
      _ = J.ι g * D := by rw [hc]
  rw [e1, eq_mul_inv_iff_mul_eq]; exact hfin
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section mat
variable {F : Type} [Field F] {n : ℕ}
theorem mul_apply_col_of_hasIdentityLowerRows (a b : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (ha : IsBlockDiagonal₂ a) (hn : HasIdentityLowerRows a) (i : Fin (n + 1))
    {j : Fin (n + 1)} (hj : j ≠ 0) : (b * a) i j = b i j := by
  rw [mul_apply, Finset.sum_eq_single j (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [hn j hj, one_apply_eq, mul_one]
  · by_cases hc0 : c = 0
    · subst hc0; rw [ha.2 j hj, mul_zero]
    · rw [hn c hc0, one_apply_ne hc, mul_zero]

theorem blockDiagonal_commute_of_hasIdentityLowerRows {a b : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (ha : IsBlockDiagonal₂ a) (hn : HasIdentityLowerRows a) (hb : IsBlockDiagonal₂ b) :
    a * b = b * a := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; rw [row_mul _ _ ha.2, col_mul _ _ ha.1, mul_comm]
    · rw [row_mul _ _ ha.2, mul_apply_col_of_hasIdentityLowerRows a b ha hn 0 hj, hb.2 j hj, mul_zero]
  · by_cases hj : j = 0
    · subst hj; rw [hasIdentityLowerRows_mul_apply hn b i hi, col_mul _ _ ha.1, hb.1 i hi, zero_mul]
    · rw [hasIdentityLowerRows_mul_apply hn b i hi, mul_apply_col_of_hasIdentityLowerRows a b ha hn i hj]
end mat

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}

theorem scal (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : UnitarySimilitudeGroupType B C} (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) (u : Pl k) :
    ∃ a : Ew k u, pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = a ⊗ₜ[k] (1 : B) := by
  by_cases hu : u = w
  · subst hu; exact ⟨1, h1.trans Algebra.TensorProduct.one_def⟩
  by_cases ho : Opp E₀ w u
  · obtain ⟨⟨p, hp, hpw, hpu⟩, -⟩ := id ho
    have hc := (AdelicSimilitudeGroup.opp_one hb hs hp hpw hpu).2
    have hno : ¬ Opp E₀ w (conjPlace k u) := fun h => hc ⟨ho, h⟩
    have h3 : pr B (conjPlace k u) (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
      by_cases e : conjPlace k u = w
      · rw [e]; exact h1
      · exact h2 _ e hno
    have := AdelicSimilitudeGroup.comp_c h3
    rwa [cPl_cPl] at this
  · exact ⟨1, (h2 u hu ho).trans Algebra.TensorProduct.one_def⟩

theorem central (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : UnitarySimilitudeGroupType B C} (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) (y : UnitarySimilitudeGroupType B C) :
    ζ * y = y * ζ := by
  apply Subtype.ext; apply Units.ext
  refine ext_localComponent₂ fun u => ?_
  obtain ⟨a, ha⟩ := scal hb hs h1 h2 u
  have e1 := pr_val_mul ζ y u
  have e2 := pr_val_mul y ζ u
  rw [ha] at e1 e2
  rw [show ((ζ * y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((ζ * y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val from rfl]
  exact e1.trans ((AdelicSimilitudeGroup.central_comm u a _).trans e2.symm)

variable (J : Inc (C := C) ψ) (hb : Base k E₀) (hs : SplitE E₀ w)
include J

theorem pr_rest_eq_one (a : UnitarySimilitudeGroupType B C) : pr B w ((J.rest a).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 :=
  AdelicSimilitudeGroup.localComponent_eq_one_of_splitComponentGL_eq_one ψ (J.rest_w a)

theorem iota_commute_of_hasIdentityLowerRows {A : GLw w (n + 1)} (h1 : IsBlockDiagonal₂ A.val) (h2 : HasIdentityLowerRows A.val) {m : UnitarySimilitudeGroupType B C}
    (hm : m ∈ MM (C := C) ψ) : J.ι A * m = m * J.ι A := by
  have hB := (J.mem_levi_aux).1 hm
  have hAM : A * cwG ψ m = cwG ψ m * A := Units.ext (by
    rw [Units.val_mul, Units.val_mul, val_splitComponentGL]; exact blockDiagonal_commute_of_hasIdentityLowerRows h1 h2 hB)
  conv_lhs => rw [J.dec m, ← mul_assoc, ← map_mul, hAM, map_mul, mul_assoc, J.comm' A m, ← mul_assoc,
    ← J.dec m]

include hb hs
theorem rest_central {a : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) (y : UnitarySimilitudeGroupType B C) : J.rest a * y = y * J.rest a := by
  have hr := actsTriviallyOnIgusa_rest₂ J hs ha
  exact central hb hs (pr_rest_eq_one J a) ((actsTriviallyOnIgusa_iff₂ (J.rest a)).1 hr).2.2.1 y

theorem commute_of_actsTriviallyOnIgusa₂ {a m : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) (hm : m ∈ MM (C := C) ψ) :
    a * m = m * a := by
  have hB := (J.mem_levi_aux).1 haM
  have hN := ((actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a).1 ha).1
  have hc := iota_commute_of_hasIdentityLowerRows J (A := cwG ψ a) (by rw [val_splitComponentGL]; exact hB) (by rw [val_splitComponentGL]; exact hN) hm
  rw [J.dec a, mul_assoc, rest_central J hb hs ha m, ← mul_assoc, hc, mul_assoc]

theorem clause_ten {δ m a : UnitarySimilitudeGroupType B C} (hδ : δ ∈ MM (C := C) ψ) (hsl : Slope ψ δ) (hm : ActsTriviallyOnIgusa ψ E₀ m)
    (ha : ActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) (e : m * δ * a = δ * m) : a = 1 ∧ m ∈ MM (C := C) ψ := by
  have hδB := (J.mem_levi_aux).1 hδ
  have haB := (J.mem_levi_aux).1 haM
  obtain ⟨m1, m2, -, -⟩ := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) m).1 hm
  have a1 := ((actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a).1 ha).1
  have hm0 : cw ψ m 0 0 ≠ 0 := fun h => by rw [h, map_zero] at m2; exact zero_ne_one m2
  have hδ0 : cw ψ δ 0 0 ≠ 0 := (isBlockUpperTriangular_of_mul_eq_one hδB.1 (splitComponent_inv_mul ψ δ)).2
  have em : cw ψ m * cw ψ δ * cw ψ a = cw ψ δ * cw ψ m := by
    rw [← splitComponent_mul, ← splitComponent_mul, ← splitComponent_mul, e]
  obtain ⟨-, hmB⟩ := corner_eq_one_and_blockDiagonal_of_mul_eq Valued.v _ _ _ (UT_of_NS m1) hδB haB hsl.2
    (fun i j hi _ => by rw [a1 i hi, one_apply]) hm0 hδ0 em
  have hmM : m ∈ MM (C := C) ψ := (J.mem_levi_aux).2 hmB
  refine ⟨?_, hmM⟩
  have hc := commute_of_actsTriviallyOnIgusa₂ J hb hs hm hmM hδ
  rw [hc, mul_assoc] at e
  exact mul_left_cancel (mul_left_cancel e |>.trans (mul_one m).symm |> fun h => h)
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1 Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section ad
variable {k : Fld} [NumberField k] [IsCMField k]

theorem opp_fin (E₀ : Fld) (w : Pl k) : {u : Pl k | Opp E₀ w u}.Finite := by
  obtain ⟨p, hp, hpw⟩ := AdelicSimilitudeGroup.ex_prime w
  refine (AdelicSimilitudeGroup.finite_over p hp).subset fun u hu => ?_
  obtain ⟨⟨q, hq, hqw, hqu⟩, -⟩ := hu
  exact AdelicSimilitudeGroup.prime_uniq hp hq hpw hqw ▸ hqu

open scoped Classical in
def zA (E₀ : Fld) (w : Pl k) (d : ∀ u : Pl k, Ew k u) : Ad k :=
  mkAd (fun u => if Opp E₀ w u then d u else 1) ((opp_fin E₀ w).subset fun u hu => by
    by_contra ho
    have ho' : ¬ Opp E₀ w u := ho
    apply hu
    show Valued.v (if Opp E₀ w u then d u else 1) ≤ 1
    rw [if_neg ho', map_one])

open scoped Classical in
theorem zA_apply_eq_ite (E₀ : Fld) (w : Pl k) (d : ∀ u : Pl k, Ew k u) (u : Pl k) :
    zA E₀ w d u = if Opp E₀ w u then d u else 1 := rfl

theorem zA_mul_zA_eq_one {E₀ : Fld} {w : Pl k} {d d' : ∀ u : Pl k, Ew k u} (h : ∀ u, Opp E₀ w u → d u * d' u = 1) :
    zA E₀ w d * zA E₀ w d' = 1 := by
  refine DFunLike.ext _ _ fun u => ?_
  rw [ad_mul, zA_apply_eq_ite, zA_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · rw [if_pos ho, if_pos ho, h u ho]; rfl
  · rw [if_neg ho, if_neg ho, one_mul]; rfl

theorem auxiliaryElement_mul {E₀ : Fld} {w : Pl k} (d d' : ∀ u : Pl k, Ew k u) :
    zA E₀ w d * zA E₀ w d' = zA E₀ w (fun u => d u * d' u) := by
  refine DFunLike.ext _ _ fun u => ?_
  rw [ad_mul, zA_apply_eq_ite, zA_apply_eq_ite, zA_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · rw [if_pos ho, if_pos ho, if_pos ho]
  · rw [if_neg ho, if_neg ho, if_neg ho, one_mul]
end ad

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {w : Pl k} {E₀ : Fld}

theorem tmul_mul_one (a b : Ad k) : (a ⊗ₜ[k] (1 : B)) * (b ⊗ₜ[k] (1 : B)) = (a * b) ⊗ₜ[k] (1 : B) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem rest_val (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : UnitarySimilitudeGroupType B C} {ν : (RationalFiniteAdeles k)ˣ}
    (hν : Sim C 1 (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) ν) (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => ((ν : RationalFiniteAdeles k) : Ad k) u) ⊗ₜ[k] (1 : B) := by
  refine ext_localComponent₂ fun u => ?_
  rw [localComponent_tmul, zA_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · rw [if_pos ho]
    obtain ⟨⟨p, hp, hpw, hpu⟩, -⟩ := id ho
    have hno : ¬ Opp E₀ w (conjPlace k u) := fun h => (AdelicSimilitudeGroup.opp_one hb hs hp hpw hpu).2 ⟨ho, h⟩
    have h3 : pr B (conjPlace k u) (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
      by_cases e : conjPlace k u = w
      · rw [e]; exact h1
      · exact h2 _ e hno
    have h4 := congrArg (pr B u) (AdelicSimilitudeGroup.sim_iff.1 hν)
    rw [map_mul, pr_dagger_eq_localDagger C (cPl_cPl u), h3, localDagger_one, one_mul, localComponent_tmul] at h4
    exact h4
  · rw [if_neg ho, ← Algebra.TensorProduct.one_def]
    by_cases e : u = w
    · rw [e]; exact h1
    · exact h2 u e ho

theorem val_eq_zA_tmul_of_isOppositeCentral {c : UnitarySimilitudeGroupType B C} {a : ℚ} (h : IsOppositeCentral E₀ w a c) :
    (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => (a : Ew k u)) ⊗ₜ[k] (1 : B) := by
  obtain ⟨z, hz, hu⟩ := h
  rw [hz]
  congr 1
  exact DFunLike.ext _ _ fun u => by rw [hu u, zA_apply_eq_ite]

theorem inv_val {x : UnitarySimilitudeGroupType B C} {d d' : ∀ u : Pl k, Ew k u} (hx : (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w d ⊗ₜ[k] (1 : B))
    (hd : ∀ u, Opp E₀ w u → d u * d' u = 1) :
    ((x⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w d' ⊗ₜ[k] (1 : B) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hx, tmul_mul_one, zA_mul_zA_eq_one hd, ← Algebra.TensorProduct.one_def]
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1 Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section ad
variable {k : Fld} [NumberField k] [IsCMField k] {E₀ : Fld} {w : Pl k}

theorem open_lt (u : Pl k) : IsOpen {x : Ew k u | Valued.v x < 1} := by
  have e : {x : Ew k u | Valued.v x < 1} = {x : Ew k u | ‖x‖ < 1} := Set.ext fun x => (nlt x).symm
  rw [e]; exact isOpen_lt continuous_norm continuous_const

theorem ev_val {u : Pl k} {I : Type} {l : Filter I} {f : I → Ew k u} {a : Ew k u} (ha : a ≠ 0)
    (h : Tendsto f l (𝓝 a)) : ∀ᶠ i in l, Valued.v (f i) = Valued.v a := by
  have hva : Valued.v a ≠ 0 := (map_ne_zero _).2 ha
  have hop : IsOpen {x : Ew k u | Valued.v (x * a⁻¹ - 1) < 1} :=
    (open_lt u).preimage ((continuous_mul_const _).sub continuous_const)
  have hmem : a ∈ {x : Ew k u | Valued.v (x * a⁻¹ - 1) < 1} := by
    simp [mul_inv_cancel₀ ha]
  filter_upwards [h (hop.mem_nhds hmem)] with i hi
  have hi' : Valued.v (f i * a⁻¹ - 1) < 1 := hi
  have h1 : Valued.v (f i * a⁻¹) = 1 := by
    have := Valuation.map_one_add_of_lt (v := Valued.v) hi'
    rwa [add_sub_cancel] at this
  rw [map_mul, map_inv₀] at h1
  exact (mul_inv_eq_one₀ hva).1 h1

theorem tendsto_zA_nhds_one {I : Type} {l : Filter I} (d : I → ∀ u : Pl k, Ew k u)
    (h : ∀ u, Opp E₀ w u → Tendsto (fun i => d i u) l (𝓝 1)) :
    Tendsto (fun i => zA E₀ w (d i)) l (𝓝 1) := by
  refine ClassFieldsTheory.B.tends_ad' ?_ fun u => ?_
  · have : ∀ᶠ i in l, ∀ u ∈ {u | Opp E₀ w u}, Valued.v (d i u) = 1 :=
      (Filter.eventually_all_finite (opp_fin E₀ w)).2 fun u hu => by
        simpa using ev_val one_ne_zero (h u hu)
    filter_upwards [this] with i hi u
    rw [zA_apply_eq_ite]
    split_ifs with ho
    · exact (hi u ho).le
    · rw [map_one]
  · by_cases ho : Opp E₀ w u
    · simp only [zA_apply_eq_ite, if_pos ho]; exact h u ho
    · simp only [zA_apply_eq_ite, if_neg ho]; exact tendsto_const_nhds
end ad
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
variable {E : Type} [Field E] [NumberField E] (w : Pl E)

def mH : AddSubgroup (Ew E w) where
  carrier := {x | Valued.v x < 1}
  add_mem' {a b} ha hb := show Valued.v (a + b) < 1 from Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Valuation.map_neg] using ha

theorem isClosed_setOf_valuation_lt_one : IsClosed {x : Ew E w | Valued.v x < 1} := by
  have ho : IsOpen {x : Ew E w | Valued.v x < 1} := by
    have e : {x : Ew E w | Valued.v x < 1} = {x : Ew E w | ‖x‖ < 1} := Set.ext fun x => (nlt x).symm
    rw [e]; exact isOpen_lt continuous_norm continuous_const
  exact AddSubgroup.isClosed_of_isOpen (mH w) (show IsOpen ((mH w : AddSubgroup (Ew E w)) : Set (Ew E w)) from ho)

theorem hens' (g : (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)[X]) (a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) (h0 : Valued.v ((g.eval a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) < 1)
    (h1 : Valued.v ((g.derivative.eval a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) = 1) :
    ∃ r : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w, g.eval r = 0 ∧ Valued.v (((r - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)) : Ew E w) < 1 := by
  have hcv : Continuous (Valued.v : Ew E w → _) :=
    Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)
  have : CompactSpace (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) := isCompact_iff_compactSpace.1 (int_cpt w)
  have hc : ∀ p : (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)[X], Continuous fun x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w => Valued.v ((p.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) := fun p =>
    hcv.comp (continuous_subtype_val.comp p.continuous)
  have hcl : IsClosed {x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w | Valued.v (((x - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)) : Ew E w) < 1} :=
    (isClosed_setOf_valuation_lt_one w).preimage (continuous_subtype_val.comp (continuous_id.sub continuous_const))
  have hderiv : ∀ x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w, Valued.v (((x - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)) : Ew E w) < 1 →
      Valued.v ((g.derivative.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) = 1 := by
    intro x hx
    obtain ⟨d, e3⟩ := sub_dvd_eval_sub x a g.derivative
    rw [eq_add_of_sub_eq e3, AddMemClass.coe_add, Valuation.map_add_eq_of_lt_right, h1]
    rw [h1, MulMemClass.coe_mul, map_mul]
    exact mul_lt_one_of_lt_of_le hx d.2
  obtain ⟨x, hx, hm⟩ := hcl.isCompact.exists_isMinOn ⟨a, by simp⟩ (hc g).continuousOn
  have hx1 : Valued.v (((x - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)) : Ew E w) < 1 := hx
  have hx' : Valued.v ((g.derivative.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) = 1 := hderiv x hx1
  have h2 : Valued.v ((g.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) < 1 := lt_of_le_of_lt (hm (by simp)) h0
  obtain ⟨u, hu⟩ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hx'
  refine ⟨x, by_contra fun hn => ?_, hx1⟩
  let h : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w := -(↑u⁻¹ * g.eval x)
  have hh : Valued.v (h : Ew E w) ≤ Valued.v ((g.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) := by
    simp only [h, NegMemClass.coe_neg, MulMemClass.coe_mul, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (↑u⁻¹ : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w).2
  obtain ⟨c, e⟩ := exists_mul_sq_add_linear_part_eq_eval_add g x h
  have e2 : g.derivative.eval x * h + g.eval x = 0 := by rw [← hu]; simp [h]
  rw [add_assoc, e2, add_zero] at e
  have hxh : Valued.v (((x + h - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)) : Ew E w) < 1 := by
    rw [show x + h - a = (x - a) + h by ring, AddMemClass.coe_add]
    exact Valuation.map_add_lt _ hx1 (hh.trans_lt h2)
  have h3 := hm (a := x + h) hxh
  simp only [Set.mem_ofPred_eq, ← e, sq, MulMemClass.coe_mul, map_mul] at h3
  have h4 : Valued.v ((g.eval x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) ≠ 0 := by simpa using hn
  have h5 := h3.trans (mul_le_mul' c.2 (mul_le_mul' hh hh))
  rw [one_mul, le_mul_iff_one_le_left (zero_lt_iff.2 h4)] at h5
  exact h2.not_ge h5
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions Matrix UnitarySimilitudeShimura.B1
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section lo
variable {F : Type} [Field F] {n : ℕ}
def Lo (x : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F := (FirstRowUnipotentMatrix x)ᵀ

theorem Lo_apply (x : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    Lo x i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j + if j = 0 then x i else 0 := by
  rw [Lo, transpose_apply, Un_apply_eq_one_add_ite, one_apply, one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem Lo_mul (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (x : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    (Lo x * M) i j = M i j + x i * M 0 j := by
  have h := mul_firstRowUnipotent_apply Mᵀ x j i
  have h2 : (Lo x * M) i j = (Mᵀ * FirstRowUnipotentMatrix x) j i := by
    rw [Lo, ← transpose_apply (Mᵀ * FirstRowUnipotentMatrix x) i j, transpose_mul, transpose_transpose]
  rw [h2, h, transpose_apply, transpose_apply, mul_comm]

theorem mul_Lo (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (x : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    (M * Lo x) i j = M i j + if j = 0 then (M *ᵥ x) i else 0 := by
  have h := Un_mul_apply Mᵀ x j i
  have h2 : (M * Lo x) i j = (FirstRowUnipotentMatrix x * Mᵀ) j i := by
    rw [Lo, ← transpose_apply (FirstRowUnipotentMatrix x * Mᵀ) i j, transpose_mul, transpose_transpose]
  rw [h2, h, transpose_apply, vecMul_transpose]

theorem Lo_Lo (x y : Fin (n + 1) → F) (h : y 0 = 0) : Lo x * Lo y = Lo (x + y) := by
  rw [Lo, Lo, Lo, ← transpose_mul, Un_mul_Un_eq_Un_add _ _ h]; congr 2; exact add_comm y x

theorem Lo_zero : Lo (0 : Fin (n + 1) → F) = 1 := by rw [Lo, firstRowUnipotent_zero, transpose_one]

def lowerUnipotentUnit (x : Fin (n + 1) → F) (h : x 0 = 0) : GL (Fin (n + 1)) F :=
  ⟨Lo x, Lo (-x), by rw [Lo_Lo _ _ (by simp [h]), add_neg_cancel, Lo_zero],
    by rw [Lo_Lo _ _ h, neg_add_cancel, Lo_zero]⟩

theorem lG_val_eq_Lo (x : Fin (n + 1) → F) (h : x 0 = 0) : (lowerUnipotentUnit x h).val = Lo x := rfl
theorem lG_inv_val_eq_Lo_neg (x : Fin (n + 1) → F) (h : x 0 = 0) : ((lowerUnipotentUnit x h)⁻¹).val = Lo (-x) := rfl
end lo

section hens
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem res_zero {x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w} (h : Valued.v (x : Ew E w) < 1) : IsLocalRing.residue _ x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact h.ne

theorem val_lt {x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w} (h : IsLocalRing.residue _ x = 0) : Valued.v (x : Ew E w) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at h
  exact lt_of_le_of_ne x.2 h

theorem val_one {x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w} (h : IsLocalRing.residue _ x ≠ 0) : Valued.v (x : Ew E w) = 1 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at h
  exact h

theorem res_ne {x : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w} (h : Valued.v (x : Ew E w) = 1) : IsLocalRing.residue _ x ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact h

theorem ex_eig (G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)) (hI : IsIntegralLocalMatrix₂ G) (h0 : Valued.v (G 0 0) = 1)
    (hr : ∀ i, i ≠ 0 → ∀ j, Valued.v (G i j) < 1) :
    ∃ l : Ew E w, Valued.v l = 1 ∧ (scalar (Fin (n + 1)) l - G).det = 0 := by
  let Gi : Matrix (Fin (n + 1)) (Fin (n + 1)) (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) := fun i j => ⟨G i j, hI i j⟩
  have hGi : Gi.map (algebraMap (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) (Ew E w)) = G := by ext i j; rfl
  let ρ := IsLocalRing.residue (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w)
  set χ := Gi.charpoly
  set a := Gi 0 0
  have ha : ρ a ≠ 0 := res_ne h0
  have hR : χ.map ρ = (X - C (ρ a)) * X ^ n := by
    rw [← charpoly_map, UltrametricSlopeMatrices.charpoly_blk (Gi.map ρ) fun i hi => res_zero (hr i hi 0)]
    have : (Gi.map ρ).submatrix Fin.succ Fin.succ = 0 := by
      ext i j; exact res_zero (hr _ (Fin.succ_ne_zero i) _)
    rw [this, charpoly_zero, Fintype.card_fin]; rfl
  have e0 : ρ (χ.eval a) = 0 := by
    rw [← eval_map_apply, hR]; simp
  have e1 : ρ (χ.derivative.eval a) = ρ a ^ n := by
    rw [← eval_map_apply, ← derivative_map, hR]
    simp [derivative_mul]
  obtain ⟨r, hr0, hr1⟩ := hens' w χ a (val_lt e0) (val_one (by rw [e1]; exact pow_ne_zero _ ha))
  refine ⟨r, ?_, ?_⟩
  · have : (r : Ew E w) = ((r - a : DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) : Ew E w) + (a : Ew E w) := by simp
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [show Valued.v (a : Ew E w) = 1 from h0]; exact hr1)]
    exact h0
  · rw [← eval_charpoly, ← hGi, charpoly_map]
    show eval (algebraMap (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.PlaceCompletionIntegers w) (Ew E w) r) _ = 0
    rw [eval_map_apply, hr0, map_zero]
end hens
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix UnitarySimilitudeShimura.B1
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem Lo_int (y : Fin (n + 1) → Ew E w) (h : ∀ j, Valued.v (y j) ≤ 1) : IsIntegralLocalMatrix₂ (Lo y) := fun i j => by
  rw [Lo_apply]
  refine Valuation.map_add_le _ (isIntegralLocalMatrix_one i j) ?_
  split_ifs
  · exact h i
  · simp

theorem ex_vec (G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w))
    (hr : ∀ i, i ≠ 0 → ∀ j, Valued.v (G i j) < 1) (l : Ew E w) (hl : Valued.v l = 1)
    (hd : (scalar (Fin (n + 1)) l - G).det = 0) :
    ∃ x : Fin (n + 1) → Ew E w, x 0 = 0 ∧ (∀ i, Valued.v (x i) < 1) ∧
      G *ᵥ (Pi.single 0 1 + x) = l • (Pi.single 0 1 + x) := by
  classical
  obtain ⟨z, hz0, hz⟩ := (exists_mulVec_eq_zero_iff).2 hd
  have hz' : G *ᵥ z = l • z := by
    rw [sub_mulVec, sub_eq_zero] at hz
    rw [← hz]; simp [scalar_apply]
  have hz00 : z 0 ≠ 0 := fun h => hz0 (UltrametricSlopeMatrices.no_eig Valued.v G l
    (fun i j hi _ => by rw [hl]; exact hr i hi j) z h (fun i _ => by rw [hz']; rfl))
  set u : Fin (n + 1) → Ew E w := (z 0)⁻¹ • z with hu
  have hu0 : u 0 = 1 := by simp [hu, hz00]
  have hGu : G *ᵥ u = l • u := by rw [hu, mulVec_smul, hz', smul_comm]
  have hxu : (Pi.single 0 1 : Fin (n + 1) → Ew E w) + cut u = u := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [hu0]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, cut_ne _ hj, zero_add]
  refine ⟨cut u, cut_zero _, ?_, by rw [hxu]; exact hGu⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, 1 ≤ Valued.v (cut u i) := by simpa using hne
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (cut u i)) ⟨0, Finset.mem_univ _⟩
  have h1 : 1 ≤ Valued.v (cut u j) := hi₀.trans (hj i₀ (Finset.mem_univ _))
  have hj0 : j ≠ 0 := by
    rintro rfl; rw [cut_zero, map_zero] at h1; exact absurd h1 (by simp)
  have hv0 : Valued.v (cut u j) ≠ 0 := fun e => by rw [e] at h1; exact absurd h1 (by simp)
  have key : Valued.v ((G *ᵥ u) j) < Valued.v (cut u j) := by
    rw [mulVec, dotProduct]
    refine Valuation.map_sum_lt _ hv0 fun c _ => ?_
    by_cases hc : c = 0
    · subst hc; rw [hu0, mul_one]; exact (hr j hj0 0).trans_le h1
    · rw [map_mul, ← cut_ne u hc]
      calc Valued.v (G j c) * Valued.v (cut u c) ≤ Valued.v (G j c) * Valued.v (cut u j) :=
            mul_le_mul' le_rfl (hj c (Finset.mem_univ _))
        _ < 1 * Valued.v (cut u j) := mul_lt_mul_of_pos_right (hr j hj0 c) (zero_lt_iff.2 hv0)
        _ = _ := one_mul _
  rw [hGu, Pi.smul_apply, smul_eq_mul, map_mul, hl, one_mul, ← cut_ne u hj0] at key
  exact lt_irrefl _ key

section
variable (G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)) (l : Ew E w) (x : Fin (n + 1) → Ew E w)

def G1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w) := Lo (-x) * (G * Lo x)

variable {G l x}
theorem fromSplitPrimes_apply_col_zero (hx : x 0 = 0) (he : G *ᵥ (Pi.single 0 1 + x) = l • (Pi.single 0 1 + x)) (i : Fin (n + 1)) :
    G1 G x i 0 = l * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)) i 0 := by
  have h1 : Lo x *ᵥ (Pi.single 0 1 : Fin (n + 1) → Ew E w) = Pi.single 0 1 + x := by
    funext c
    rw [mulVec_single_one]
    show Lo x c 0 = _
    rw [Lo_apply, if_pos rfl, Pi.add_apply, one_apply, Pi.single_apply]
  have h2 : Lo (-x) *ᵥ ((Pi.single 0 1 : Fin (n + 1) → Ew E w) + x) = Pi.single 0 1 := by
    rw [← h1, mulVec_mulVec, Lo_Lo _ _ hx, neg_add_cancel, Lo_zero, one_mulVec]
  have h3 : G1 G x *ᵥ (Pi.single 0 1 : Fin (n + 1) → Ew E w) = l • Pi.single 0 1 := by
    rw [G1, ← mulVec_mulVec, ← mulVec_mulVec, h1, he, mulVec_smul, h2]
  have h4 := congrFun h3 i
  rw [mulVec_single_one] at h4
  simpa [one_apply, Pi.single_apply] using h4
end
end
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix UnitarySimilitudeShimura.B1
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem valued_fromSplitPrimes_lt_one {G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)} {x : Fin (n + 1) → Ew E w} (hI : IsIntegralLocalMatrix₂ G)
    (hr : ∀ i, i ≠ 0 → ∀ j, Valued.v (G i j) < 1) (hx : ∀ i, Valued.v (x i) < 1)
    (i : Fin (n + 1)) (hi : i ≠ 0) (j : Fin (n + 1)) : Valued.v (G1 G x i j) < 1 := by
  have hint : IsIntegralLocalMatrix₂ (G * Lo x) := isIntegralLocalMatrix_mul hI (Lo_int x fun c => (hx c).le)
  rw [G1, Lo_mul, Pi.neg_apply]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [mul_Lo]
    refine Valuation.map_add_lt _ (hr i hi j) ?_
    split_ifs
    · rw [mulVec, dotProduct]
      refine Valuation.map_sum_lt _ one_ne_zero fun c _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hx c).le) (hr i hi c)
    · simp
  · rw [map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint 0 j)) (hx i)

theorem intM_fromSplitPrimes {G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)} {x : Fin (n + 1) → Ew E w} (hI : IsIntegralLocalMatrix₂ G)
    (hx : ∀ i, Valued.v (x i) < 1) : IsIntegralLocalMatrix₂ (G1 G x) :=
  isIntegralLocalMatrix_mul (Lo_int (-x) fun c => by rw [Pi.neg_apply, Valuation.map_neg]; exact (hx c).le)
    (isIntegralLocalMatrix_mul hI (Lo_int x fun c => (hx c).le))

theorem ex_z (D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)) (hI : IsIntegralLocalMatrix₂ D) (h0 : Valued.v (D 0 0) = 1)
    (hr : ∀ i, i ≠ 0 → ∀ j, Valued.v (D i j) < 1) :
    ∃ z : Fin (n + 1) → Ew E w, z 0 = 0 ∧ (∀ j, Valued.v (z j) ≤ 1) ∧
      ∀ j, j ≠ 0 → (z ᵥ* D) j - D 0 0 * z j = D 0 j := by
  classical
  obtain ⟨z, hz0, hz⟩ := solve Valued.v D (fun i j hi _ => by rw [h0]; exact hr i hi j) (fun j => D 0 j)
  refine ⟨z, hz0, ?_, hz⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, 1 < Valued.v (z i) := by simpa using hne
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (z i)) ⟨0, Finset.mem_univ _⟩
  have h1 : 1 < Valued.v (z j) := hi₀.trans_le (hj i₀ (Finset.mem_univ _))
  have hj0 : j ≠ 0 := by
    rintro rfl; rw [hz0, map_zero] at h1; exact absurd h1 (by simp)
  have hv0 : Valued.v (z j) ≠ 0 := fun e => by rw [e] at h1; exact absurd h1 (by simp)
  have k1 : Valued.v ((z ᵥ* D) j) < Valued.v (z j) := by
    rw [vecMul, dotProduct]
    refine Valuation.map_sum_lt _ hv0 fun c _ => ?_
    by_cases hc : c = 0
    · subst hc; rw [hz0, zero_mul, map_zero]; exact zero_lt_iff.2 hv0
    · rw [map_mul]
      calc Valued.v (z c) * Valued.v (D c j) ≤ Valued.v (z j) * Valued.v (D c j) :=
            mul_le_mul' (hj c (Finset.mem_univ _)) le_rfl
        _ < Valued.v (z j) * 1 := mul_lt_mul_of_pos_left (hr c hc j) (zero_lt_iff.2 hv0)
        _ = _ := mul_one _
  have k2 : Valued.v (D 0 j) < Valued.v (z j) := lt_of_le_of_lt (hI 0 j) h1
  have e : D 0 0 * z j = (z ᵥ* D) j - D 0 j := by
    have := hz j hj0; linear_combination -this
  have k3 : Valued.v (D 0 0 * z j) < Valued.v (z j) := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt k1 k2)
  rw [map_mul, h0, one_mul] at k3
  exact lt_irrefl _ k3

theorem P_props {D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)} {z : Fin (n + 1) → Ew E w}
    (hc : ∀ i, i ≠ 0 → D i 0 = 0) (hz0 : z 0 = 0)
    (hz : ∀ j, j ≠ 0 → (z ᵥ* D) j - D 0 0 * z j = D 0 j) :
    IsBlockDiagonal₂ (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) ∧ (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) 0 0 = D 0 0 ∧
      ∀ i, i ≠ 0 → ∀ j, (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) i j = D i j := by
  have hv0 : ((-z) ᵥ* D) 0 = 0 := by
    rw [vecMul, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : c = 0
    · subst h; simp [hz0]
    · rw [hc c h, mul_zero]
  have hlow : ∀ i, i ≠ 0 → ∀ j, (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) i j = D i j := fun i hi j => by
    rw [mul_firstRowUnipotent_apply, Un_mul_apply, Un_mul_apply]; simp [hi, hc i hi]
  have h00 : (FirstRowUnipotentMatrix (-z) * D * FirstRowUnipotentMatrix z) 0 0 = D 0 0 := by
    rw [mul_firstRowUnipotent_apply, Un_mul_apply, if_pos rfl, hv0, hz0, add_zero, mul_zero, add_zero]
  refine ⟨⟨fun i hi => by rw [hlow i hi, hc i hi], fun j hj => ?_⟩, h00, hlow⟩
  rw [mul_firstRowUnipotent_apply, Un_mul_apply, Un_mul_apply, if_pos rfl, if_pos rfl, hv0, add_zero, neg_vecMul, Pi.neg_apply]
  have := hz j hj
  linear_combination -this
end
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1 Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}

theorem zeta_K (hb : Base k E₀) (hs : SplitE E₀ w) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (hKo : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hG : GoodAt E₀ K ψ)
    (hCz : ∀ a : ℚ, a ≠ 0 → ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w a c) {ζ : UnitarySimilitudeGroupType B C} (hN : ActsTriviallyOnIgusa ψ E₀ ζ)
    (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) : ζ ∈ K := by
  obtain ⟨-, -, h2, ν, hν, hv⟩ := (actsTriviallyOnIgusa_iff₂ ζ).1 hN
  set νA : Ad k := ((ν : RationalFiniteAdeles k) : Ad k) with hνA
  set νI : Ad k := (((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) with hνI
  have hνν : ∀ u, νA u * νI u = 1 := fun u => by
    rw [← ad_mul, hνA, hνI, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hν0 : ∀ u, νA u ≠ 0 := fun u h => by
    have := hνν u; rw [h, zero_mul] at this; exact zero_ne_one this
  let f : ℚ → Ad k := fun q => algebraMap k (Ad k) (q : k)
  let l : Filter ℚ := comap f (𝓝 νA)
  have hl : l.NeBot := by
    rw [comap_neBot_iff]
    intro t ht
    obtain ⟨x, hxt, q, rfl⟩ := mem_closure_iff_nhds.1 (ν : RationalFiniteAdeles k).2 t ht
    exact ⟨q, by simpa [f] using hxt⟩
  have hf : Tendsto f l (𝓝 νA) := tendsto_comap
  have hq : ∀ u, Tendsto (fun q : ℚ => (q : Ew k u)) l (𝓝 (νA u)) := fun u =>
    (((cont_eval u).tendsto νA).comp hf).congr fun q => AdelicSimilitudeGroup.rat_apply q u
  have hw : ∀ᶠ q : ℚ in l, Valued.v (q : Ew k w) = 1 := by
    have := ev_val (hν0 w) (hq w)
    simpa [hv] using this
  have hne : ∀ᶠ q : ℚ in l, q ≠ 0 := hw.mono fun q hq h => by
    subst h; simp at hq
  let c : ℚ → UnitarySimilitudeGroupType B C := fun q => if h : q ≠ 0 then (hCz q h).choose else 1
  have hc : ∀ q, q ≠ 0 → IsOppositeCentral E₀ w q (c q) := fun q h => by
    simp only [c, dif_pos h]; exact (hCz q h).choose_spec
  have hζv := rest_val hb hs hν h1 h2
  have hζi : ((ζ⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => νI u) ⊗ₜ[k] (1 : B) :=
    inv_val hζv fun u _ => hνν u
  have hq0 : ∀ u (q : ℚ), q ≠ 0 → (q : Ew k u) * (q : Ew k u)⁻¹ = 1 := fun u q h =>
    mul_inv_cancel₀ (by exact_mod_cast h)
  let x : ℚ → UnitarySimilitudeGroupType B C := fun q => ζ * (c q)⁻¹
  have hval : ∀ q : ℚ, q ≠ 0 → ((x q).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      zA E₀ w (fun u => νA u * (q : Ew k u)⁻¹) ⊗ₜ[k] (1 : B) := fun q h => by
    have e1 : (((c q)⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => (q : Ew k u)⁻¹) ⊗ₜ[k] (1 : B) :=
      inv_val (val_eq_zA_tmul_of_isOppositeCentral (hc q h)) fun u _ => hq0 u q h
    show (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (((c q)⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _
    rw [hζv, e1, tmul_mul_one, auxiliaryElement_mul]
  have hval' : ∀ q : ℚ, q ≠ 0 → (((x q).1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      zA E₀ w (fun u => (q : Ew k u) * νI u) ⊗ₜ[k] (1 : B) := fun q h => by
    have e0 : ((x q).1)⁻¹ = (c q).1 * (ζ⁻¹).1 := by
      show (ζ.1 * ((c q).1)⁻¹)⁻¹ = _
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    rw [e0, Units.val_mul, val_eq_zA_tmul_of_isOppositeCentral (hc q h), hζi, tmul_mul_one, auxiliaryElement_mul]
  have ht1 : Tendsto (fun q : ℚ => zA E₀ w (fun u => νA u * (q : Ew k u)⁻¹)) l (𝓝 1) :=
    tendsto_zA_nhds_one _ fun u _ => by
      have := ((hq u).inv₀ (hν0 u)).const_mul (νA u)
      rwa [mul_inv_cancel₀ (hν0 u)] at this
  have ht2 : Tendsto (fun q : ℚ => zA E₀ w (fun u => (q : Ew k u) * νI u)) l (𝓝 1) :=
    tendsto_zA_nhds_one _ fun u _ => by
      have := (hq u).mul_const (νI u)
      rwa [hνν u] at this
  have hone : ((1 : Ad k) ⊗ₜ[k] (1 : B)) = 1 := rfl
  have hx : Tendsto x l (𝓝 1) := by
    rw [AdelicSimilitudeGroup.isInd.tendsto_nhds_iff]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · have := ((cont_tmul (E := k) (A := Ad k) (1 : B)).tendsto 1).comp ht1
      rw [hone] at this
      exact this.congr' (hne.mono fun q h => (hval q h).symm)
    · have := ((cont_tmul (E := k) (A := Ad k) (1 : B)).tendsto 1).comp ht2
      rw [hone] at this
      exact this.congr' (hne.mono fun q h => (hval' q h).symm)
  obtain ⟨q, hqx, hqw, hq0'⟩ := ((hx.eventually (hKo.mem_nhds K.one_mem)).and (hw.and hne)).exists
  have hcK : c q ∈ K := hG.2.2 q (c q) hqw (hc q hq0')
  have : ζ = x q * c q := by simp [x]
  rw [this]; exact mul_mem hqx hcK
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1 Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section mat
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem intM_of_blockDiagonal_of_hasIdentityLowerRows {a : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)} (hB : IsBlockDiagonal₂ a) (hn : HasIdentityLowerRows a)
    (h1 : Valued.v (a 0 0) = 1) : IsIntegralLocalMatrix₂ a := fun i j => by
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; exact h1.le
    · rw [hB.2 j hj, map_zero]; exact zero_le
  · rw [hn i hi]; exact isIntegralLocalMatrix_one i j

theorem ex_small {ι : Type} (s : Finset ι) (f : ι → Ew E w) :
    ∃ c : Ew E w, c ≠ 0 ∧ ∀ i ∈ s, Valued.v (c * f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases ha : Valued.v (c * f a) ≤ 1
    · exact ⟨c, hc, fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ha
        · exact h i hi⟩
    · rw [not_le] at ha
      have h0 : c * f a ≠ 0 := fun e => by rw [e, map_zero] at ha; exact not_lt.2 zero_le ha
      have hv0 : Valued.v (c * f a) ≠ 0 := (map_ne_zero _).2 h0
      refine ⟨c * (c * f a)⁻¹, mul_ne_zero hc (inv_ne_zero h0), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_right_comm, mul_inv_cancel₀ h0, map_one]
      · rw [mul_right_comm, map_mul, map_inv₀]
        exact mul_le_one' (h i hi) (inv_le_one_of_one_le₀ ha.le)

def dG (c : Ew E w) (hc : c ≠ 0) : GLw w (n + 1) :=
  ⟨diagonal (fun i => if i = 0 then c⁻¹ else 1), diagonal (fun i => if i = 0 then c else 1),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      split_ifs <;> simp [hc],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      split_ifs <;> simp [hc]⟩

theorem conj_int {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ew E w)} (hn : HasIdentityLowerRows M) (h1 : Valued.v (M 0 0) = 1)
    {c : Ew E w} (hc : c ≠ 0) (h2 : ∀ j, j ≠ 0 → Valued.v (c * M 0 j) ≤ 1) :
    IsIntegralLocalMatrix₂ (diagonal (fun i : Fin (n + 1) => if i = 0 then c else 1) * M *
      diagonal (fun i : Fin (n + 1) => if i = 0 then c⁻¹ else 1)) := fun i j => by
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, if_pos rfl, mul_comm c, mul_assoc, mul_inv_cancel₀ hc, mul_one]; exact h1.le
    · rw [if_pos rfl, if_neg hj, mul_one]; exact h2 j hj
  · rw [if_neg hi, one_mul, hn i hi]
    by_cases hj : j = 0
    · subst hj; rw [one_apply_ne hi, zero_mul, map_zero]; exact zero_le
    · rw [if_neg hj, mul_one]; exact isIntegralLocalMatrix_one i j
end mat
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped NumberField TensorProduct Matrix Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix UnitarySimilitudeShimura.B1 Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem lineStabiliser_le_subgroup : LineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ ha => ha.1

theorem isOpen_KP₂ (hKo : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hct : Continuous (cwG (C := C) ψ)) :
    IsOpen (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) := by
  have hU : IsOpen {δ : UnitarySimilitudeGroupType B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} := by
    have e : {δ : UnitarySimilitudeGroupType B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} =
        ⋂ i : Fin (n + 1), {δ : UnitarySimilitudeGroupType B C | i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} := by
      ext δ; simp
    rw [e]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      exact (open_lt w).preimage ((Units.continuous_val.comp hct).matrix_elem i 0)
  have hmem : (1 : UnitarySimilitudeGroupType B C) ∈ (K : Set (UnitarySimilitudeGroupType B C)) ∩ {δ : UnitarySimilitudeGroupType B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} :=
    ⟨K.one_mem, fun i hi => by rw [splitComponent_one, one_apply_ne hi, map_zero]; exact zero_lt_one⟩
  refine Subgroup.isOpen_of_mem_nhds (LineStabiliser K ψ) (g := 1)
    (Filter.mem_of_superset ((hKo.inter hU).mem_nhds hmem) fun a ha => Subgroup.subset_closure ha)

theorem isCompact_KP (hKo : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hKc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (hct : Continuous (cwG (C := C) ψ)) : IsCompact (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) :=
  hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_KP₂ hKo hct)) lineStabiliser_le_subgroup

variable (J : Inc (C := C) ψ) (hG : GoodAt E₀ K ψ)
include J hG

theorem par_cwG_of_mem_KP {c : UnitarySimilitudeGroupType B C} (hc : c ∈ LineStabiliser K ψ) : Par (cwG ψ c) := by
  induction hc using Subgroup.closure_induction with
  | mem x hx =>
    have := J.w_K hG hx.1
    exact ⟨this.1, this.2, hx.2⟩
  | one => rw [map_one]; exact par_one
  | mul x y _ _ hx hy => rw [map_mul]; exact par_mul hx hy
  | inv x _ hx => rw [map_inv]; exact par_inv hx

theorem levi_of_mem_lineStabiliser {c m m' : UnitarySimilitudeGroupType B C} (hc : c ∈ LineStabiliser K ψ) (hm : m ∈ MM (C := C) ψ) (hm' : m' ∈ MM (C := C) ψ)
    (hsl : Slope ψ m) (hsl' : Slope ψ m') (e : c * m = m' * c) : c ∈ MM (C := C) ψ := by
  rw [J.mem_levi_aux]
  have h00 := par_00 (par_cwG_of_mem_KP J hG hc)
  rw [val_splitComponentGL] at h00
  refine blockDiagonal_of_intertwines_dominant_corner Valued.v _ _ _ ((J.mem_levi_aux).1 hm) ((J.mem_levi_aux).1 hm') hsl.2 hsl'.2
    (fun h => by rw [h, map_zero] at h00; exact zero_ne_one h00) ?_
  rw [← splitComponent_mul, ← splitComponent_mul, e]

variable (hb : Base k E₀) (hs : SplitE E₀ w) (hKo : IsOpen (K : Set (UnitarySimilitudeGroupType B C)))
  (hCz : ∀ a : ℚ, a ≠ 0 → ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w a c)
include hb hs hKo hCz

theorem rest_in_K {a : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) : J.rest a ∈ K :=
  zeta_K hb hs hKo hG hCz (actsTriviallyOnIgusa_rest₂ J hs ha) (pr_rest_eq_one J a)

theorem mem_of_actsTriviallyOnIgusa_of_mem_MM {a : UnitarySimilitudeGroupType B C} (ha : ActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) : a ∈ K := by
  have hB := (J.mem_levi_aux).1 haM
  have hBi := (J.mem_levi_aux).1 (inv_mem haM)
  obtain ⟨a1, a2, -, -⟩ := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a).1 ha
  obtain ⟨b1, b2, -, -⟩ := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) a⁻¹).1 (actsTriviallyOnIgusa_inv₂ ha)
  rw [J.dec a]
  refine mul_mem (J.ι_K hG ⟨?_, ?_⟩) (rest_in_K J hG hb hs hKo hCz ha)
  · rw [val_splitComponentGL]; exact intM_of_blockDiagonal_of_hasIdentityLowerRows hB a1 a2
  · rw [← map_inv, val_splitComponentGL]; exact intM_of_blockDiagonal_of_hasIdentityLowerRows hBi b1 b2

theorem cl9 {x : UnitarySimilitudeGroupType B C} (hx : ActsTriviallyOnIgusa ψ E₀ x) : ∃ g : UnitarySimilitudeGroupType B C, g⁻¹ * x * g ∈ K := by
  obtain ⟨a1, a2, -, -⟩ := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) x).1 hx
  obtain ⟨b1, b2, -, -⟩ := (actsTriviallyOnIgusa_iff₂ (ψ := ψ) (E₀ := E₀) x⁻¹).1 (actsTriviallyOnIgusa_inv₂ hx)
  obtain ⟨c, hc, hcs⟩ := ex_small (w := w) (Finset.univ : Finset (Bool × Fin (n + 1)))
    (fun p => if p.1 then cw ψ x 0 p.2 else cw ψ x⁻¹ 0 p.2)
  have h1 : ∀ j, j ≠ 0 → Valued.v (c * cw ψ x 0 j) ≤ 1 := fun j _ => by
    simpa using hcs (true, j) (Finset.mem_univ _)
  have h2 : ∀ j, j ≠ 0 → Valued.v (c * cw ψ x⁻¹ 0 j) ≤ 1 := fun j _ => by
    simpa using hcs (false, j) (Finset.mem_univ _)
  let d : GLw w (n + 1) := dG c hc
  refine ⟨J.ι d, ?_⟩
  have e : (J.ι d)⁻¹ * x * J.ι d = J.ι (d⁻¹ * cwG ψ x * d) * J.rest x := by
    conv_lhs => rw [J.dec x]
    rw [map_mul, map_mul, map_inv, mul_assoc ((J.ι d)⁻¹), mul_assoc (J.ι (cwG ψ x)), ← J.comm' d x]
    group
  rw [e]
  refine mul_mem (J.ι_K hG ⟨?_, ?_⟩) (rest_in_K J hG hb hs hKo hCz hx)
  · show IsIntegralLocalMatrix₂ (d⁻¹.val * (cwG ψ x).val * d.val)
    rw [val_splitComponentGL]
    exact conj_int a1 a2 hc h1
  · have e2 : (d⁻¹ * cwG ψ x * d)⁻¹ = d⁻¹ * cwG ψ x⁻¹ * d := by rw [map_inv]; group
    rw [e2]
    show IsIntegralLocalMatrix₂ (d⁻¹.val * (cwG ψ x⁻¹).val * d.val)
    rw [val_splitComponentGL]
    exact conj_int b1 b2 hc h2
end glob
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
