import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.SimultaneousEigenvector
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_two (y : G k n) (F : G k n → ℂ) (g : G k n) : act (Finsupp.single y 1 + Finsupp.single 1 (-1)) F g = F (g * y) - F g := by
  simp only [act]
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp; ring

theorem blockUnipotent_mem_iwahoriSet (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (i : ℕ) (x : Blk n i → v.adicCompletionIntegers k) : (uni fun p => (x p).val) ∈ IwahoriSet₄ v n := by
  have hb : ∀ a b, ‖blk (fun p => (x p).val) a b‖ ≤ 1 := fun a b => by
    simp only [blk, Matrix.of_apply]
    split_ifs
    · exact ((Bs.nrm v _).1).2 (x _).2
    · simp
  have h1 : ∀ a b : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · show ‖(1 + blk fun p => (x p).val) a b‖ ≤ 1
    rw [Matrix.add_apply]; exact norm_add_le_of_le_adicCompletion Bs _ _ (h1 a b) (hb a b)
  · show ‖(1 - blk fun p => (x p).val) a b‖ ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]; exact norm_add_le_of_le_adicCompletion Bs _ _ (h1 a b) (by rw [norm_neg]; exact hb a b)
  · show Valued.v ((1 + blk fun p => (x p).val) a b) < 1
    have : ¬ (a.val < i ∧ i ≤ b.val) := fun h => by have : b.val < a.val := hab; omega
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab)]
    simp [blk, this]

theorem stab_open (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) {F : G k n → ℂ} (hF : IwahoriForms.IsIwahoriFixed v F) :
    IsOpen {x | ∀ g, F (g * finitePlaceEmbedding v x) = F g} := by
  let St : Subgroup (GL (Fin n) (v.adicCompletion k)) :=
    { carrier := {x | ∀ g, F (g * finitePlaceEmbedding v x) = F g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by rw [← ha (g * finitePlaceEmbedding v a⁻¹), mul_assoc, ← map_mul]; simp }
  have : KlS Bs C v t ≤ St := fun x hx g => hF x (congruenceSubgroup_subset_iwahoriSet Bs ht1 hx).1 (congruenceSubgroup_subset_iwahoriSet Bs ht1 hx).2 g
  exact Subgroup.isOpen_mono this (isOpen_congruenceSubgroup₄ Bs C v ht)

theorem main : AdelicAnalysis.St_bas → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.LevelAnnihilatorDependsOnClass → LocalZetaFunction.ClassNonemptyWithParameters → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.LevelSatakePreservedOffSet → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.CommutingJointEigenvector → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.IntegralOperatorLevel → ClassAdmissibility.St_eM → RecurrencesAndSeparation.St_lvl → LocalZetaFunction.SatakeParametersUnique → IwahoriForms.IwahoriOperatorPreservesFixed → IwahoriForms.IwahoriOperatorsCommute₂ → LocalZetaFunction.IwahoriExponentsProperty := by
  intro hbas hadm1 hadm2 hclneS hclsp hemk hlevj hjev hcmp hq _ _ _ _ _ _ _ _ heM hlvl hsatU huI1 huI2 k _ _ _ _ v S d α a hv hExq hPar
  have Bs := hbas k
  have C := hcmp k d.n
  obtain ⟨hl, h0, g, hsame, hIg, hUg⟩ := hExq
  have := (hq k).2.1
  obtain ⟨w, b, hw1, hw2⟩ := hsame.exists
  obtain ⟨gn, gpos, gφ, gh⟩ := g
  obtain rfl : gn = d.n := hw2.1.symm.trans hw1.1
  simp only at hsame hIg hUg
  obtain ⟨φ', hCl', hid, -, hUE⟩ := hlvl k v ⟨d.n, gpos, gφ, gh⟩ (hsame.mono fun w ⟨b, _, h⟩ => ⟨b, h⟩) (hUg 1 one_pos d.pos).1
  obtain ⟨ϖ, hϖ, -⟩ := (hUg 1 one_pos d.pos).2.2
  have hCl : InCuspidalClass d φ' := by
    obtain ⟨h, hS, hL⟩ := hCl'
    refine ⟨h, ?_, hL⟩
    filter_upwards [hsame, hS] with w ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
    have : b = b' := hsatU k w d.n gφ b b' gh.ne h2 h3
    exact ⟨b, h1, this ▸ h4⟩
  have hI : IwahoriForms.IsIwahoriFixed v φ' := fun x hx hx' y => by
    have := hid (Finsupp.single (finitePlaceEmbedding v x) 1 + Finsupp.single 1 (-1)) (fun z hz => ?_) (by
      funext g; rw [act_two]; simp [hIg x hx hx' g])
    · have := congrFun this y
      rw [act_two] at this
      exact sub_eq_zero.1 this
    · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact on_j C v x
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact (OnG v d.n).one_mem
  have hU : ∀ i, 0 < i → i ≤ d.n → IwahoriForms.IwahoriHeckeOperator₆ v ϖ i φ' = (((√(q v) ^ (i * (d.n - i)) : ℝ) : ℂ) * (α.take i).prod) • φ' := fun i h1 h2 => by
    obtain ⟨ϖ', hϖ', h⟩ := (hUE i _ (hUg i h1 h2)).2.2
    rw [(huI1 k v d.n ϖ' i φ' hϖ' h2 hI).2.2 ϖ hϖ]
    funext g; exact h g
  obtain ⟨ψ₀, M, c1, c2, c3, c4, c5, c6⟩ := core hbas hcmp hadm1 hadm2 hclneS hclsp hemk hlevj hjev heM huI1 huI2 k v S d a hv hPar ϖ hϖ _ φ' hCl hI hU
  have hn : ‖ϖ.val‖ < 1 := by
    rw [((Bs.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, _root_.zpow_one]
    exact inv_lt_one_of_one_lt₀ (by linarith [(hq k).1 v])
  refine ⟨ψ₀, M, c1, c2, c3, c4, c5, fun i h1 h2 => ⟨stab_open Bs C v ϖ.ne_zero hn c5, fun x g => ?_, ϖ, hϖ, fun g => congrFun (c6 i h1 h2) g⟩⟩
  exact c5 _ (blockUnipotent_mem_iwahoriSet Bs C v i x).1 (blockUnipotent_mem_iwahoriSet Bs C v i x).2 g

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
