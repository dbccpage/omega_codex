import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.SimpleSubspaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Chr eulerPolynomial₃ qe)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.EigenvectorFromZeros (row IsSmallerCompactInvariant ep ElementaryShiftOnSequences uh pw sq)
open GeneralLinearForms.Proofs₂.LocalRayVector (blockEmbed_localInclusion)
namespace Raise

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

open HeckeCosetRepresentatives₅ WhittakerLevelInvariance LocalHeckeEigenvalue₂ in
theorem term {ϖ} (hϖ : Unif v ϖ) (i : ℕ) {φ : G k (m + 1) → ℂ} {w : GL (Fin (m + 1)) (kv v)} (hw : ∀ h : GL (Fin m) (kv v), (∀ a b, ‖h.val a b‖ ≤ q v) → (∀ a b, ‖h⁻¹.val a b‖ ≤ 1) →
    ∃ w', w * up m.le_succ h = up m.le_succ h * w' ∧ ∀ g, φ (g * finitePlaceEmbedding v w') = φ g) (g) : ep v ϖ i φ (g * finitePlaceEmbedding v w) = ep v ϖ i φ g := by
  have hb := adelic_analysis_basis_statement
  have q1 := (Ops.q1 v).le
  unfold ep hecke
  refine congrArg _ (finsum_mem_congr rfl fun y hy => ?_)
  obtain ⟨κ, hκ, κ', hκ', e⟩ := rep _ _ hy
  obtain ⟨w', c, f⟩ := hw y.out (e ▸ bd_mul_l hb (zero_le_one.trans q1) (bd_mul_r hb (zero_le_one.trans q1) (integral_of_mem_maximalCompact₂ adelicAnalysis_aux_three_holds hκ).1 fun a b => by
      show ‖(diagonal fun a : Fin m => if a.val < i then (ϖ⁻¹).val else 1) a b‖ ≤ _
      rw [diagonal_apply]
      split_ifs <;> simp [norm_w hb hϖ, q1, zero_le_one.trans q1]) (integral_of_mem_maximalCompact₂ adelicAnalysis_aux_three_holds hκ').1) (by
    rw [e, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    exact in_mul hb (integral_of_mem_maximalCompact₂ adelicAnalysis_aux_three_holds hκ').2 (in_mul hb (in_val_dia_uniformizer hb numberFieldPlaces_residueCard_holds hϖ i) (integral_of_mem_maximalCompact₂ adelicAnalysis_aux_three_holds hκ).2))
  simp only [one_mul, blockEmbed_localInclusion]
  rw [mul_assoc, ← map_mul, c, map_mul, ← mul_assoc, f]

variable [AdeleTopologyProperties k]

theorem iwahoriOperator_eq_levelRaising_average (c : k) (ϖ) (φ : G k (m + 1) → ℂ) (y) : IwahoriForms.NormalizedWhittakerSequence v c ϖ φ y = sq v ϖ c φ y := funext fun l => by
  rw [IwahoriForms.NormalizedWhittakerSequence, EigenvectorFromZeros.sq, pw, blockEmbed_localInclusion, twoRhoPairing, ← Finset.sum_add_distrib]
  congr 3; funext i; ring

open HeckeWhittakerAction ShintaniRecursionProof BandIdentitySeriesBounds WhittakerBasePoint in
theorem epW {ϖ} {c : k} {F : G k (m + 1) → ℂ} {y : G k (m + 1)} (hϖ : Unif v ϖ) (hUn : IsUnramifiedCharacterOff c {v}ᶜ) (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) (kF : IsSmallerCompactInvariant v F) (hy : gv v y = 1) :
    (∀ l, ¬ Antitone l → sq v ϖ c F y l = 0) ∧ ∀ i ≤ m, sq v ϖ c (ep v ϖ i F) y = ElementaryShiftOnSequences i (sq v ϖ c F y) := by
  have kit := s_EigenvectorFromZeros_adelicBasicFactsHold
  have B := kit.bas k
  obtain ⟨D, hD⟩ := kit.dif k
  have hc := hUn.2 D hD v (by simp)
  have hq := (kit.q1 k).1 v
  have LE := (s_EisensteinSums_St_coC k (m + 1) c F (m + 1) cF iF 0 (Nat.zero_le _)).2.2.1
  have kW : IsSmallerCompactInvariant v (co c 0 F) := fun κ hκ g => by
    rw [← (kit.co1 k (m + 1) c).rt 0 F _ g]
    congr 1
    exact funext (kF κ hκ)
  have hK : ∀ A : G k (m + 1) → ℂ, IsSmallerCompactInvariant v A → ∀ x ∈ KO v m, ∀ g, A (y * uh (finitePlaceEmbedding v (g * x))) = A (y * uh (finitePlaceEmbedding v g)) :=
    fun A hA x hx g => by rw [map_mul, map_mul, ← mul_assoc, hA x hx]
  have z : ∀ A : G k (m + 1) → ℂ, (∀ Y g, IsUnipotentTrivialColumns₂ 1 Y → A (Y * g) = psi (algebraMap k _ c * sup 0 Y) * A g) → IsSmallerCompactInvariant v A →
      ∀ l : Fin m → ℤ, ¬ Antitone l → A (y * pw v ϖ l) = 0 := fun A hA kA l hl =>
    zero_part (chi v B kit.psi c) (fun x => A (y * uh (finitePlaceEmbedding v x))) hϖ (exists_localChar_div_uniformizer_ne_one B kit.psi hq hD hc hϖ) (whittaker_local_unipotent_equivariant kit c hy A hA) (hK A kA) l hl
  refine ⟨fun l hl => by rw [EigenvectorFromZeros.sq, z _ LE kW l hl, zero_mul], fun i hi => funext fun l => ?_⟩
  obtain ⟨s, s', -, -, hs⟩ := s_EigenvectorFromZeros_St_epR k m v ϖ i hϖ hi
  have e1 : ∀ A : G k (m + 1) → ℂ, IsSmallerCompactInvariant v A → ep v ϖ i A = act (∑ x ∈ s, Finsupp.single (uh (finitePlaceEmbedding v x)) ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹) A :=
    fun A hA => funext fun g => by rw [ep, ((hs A hA).2.2 g).1, act_sum]
  rw [EigenvectorFromZeros.sq, e1 F kF, s_RecurrencesAndSeparation_St_coL k (m + 1) c 0 _ F cF, ← e1 _ kW, ElementaryShiftOnSequences]
  split_ifs with hl
  · rw [ep, hecke]
    refine Eq.trans ?_ (loc (chi v B kit.psi c) (fun x => co c 0 F (y * uh (finitePlaceEmbedding v x))) (by linarith) kit.cos hϖ (localChar_eq_one_of_integer B kit.psi hD hc)
      (whittaker_local_unipotent_equivariant kit c hy _ LE) (hK _ kW) i hi l hl)
    congr 2
    refine finsum_mem_congr rfl fun h _ => ?_
    show co c 0 F (y * uh (finitePlaceEmbedding v (T ϖ l)) * uh (1 * finitePlaceEmbedding v h.out)) = co c 0 F (y * uh (finitePlaceEmbedding v (T ϖ l * h.out)))
    rw [one_mul, map_mul, map_mul, mul_assoc]
  · rw [z _ (fun Y g hY => ?_) (hs _ kW).1 l hl, zero_mul]
    rw [e1 _ kW, act_sum, act_sum, Finset.sum_congr rfl fun x _ => by rw [mul_assoc, LE Y _ hY], ← Finset.mul_sum]; ring
end Raise

open Ops Simple Raise WhittakerLevelInvariance in
theorem s_raise (base : St_base) : St_raise := fun k _ _ _ m F v L l φ h fx i hi => by
  have B := base k m F v L
  have hb := adelic_analysis_basis_statement
  have hm := reductionTheory_matrix_holds
  obtain ⟨lj, kh, k1⟩ := B.fix_lev l φ fx
  obtain ⟨s, _, -, -, hs⟩ := s_EigenvectorFromZeros_St_epR k m v L.ϖ i L.unif hi
  refine ⟨?_, (B.fix _ _).2 fun κ hκ hκ' g => ?_, fun y hy => by rw [iwahoriOperator_eq_levelRaising_average, iwahoriOperator_eq_levelRaising_average, (epW L.unif L.un (aut B h).1 (aut B h).2 kh hy).2 i hi]⟩
  · rw [show ep v L.ϖ i φ = (_ : ℂ) • ∑ x ∈ s, R v (up m.le_succ x) φ from funext fun g => by
      rw [ep, ((hs φ kh).2.2 g).1, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; simp only [blockEmbed_localInclusion, R]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ((B.local_span_stable φ h).2 φ (B.local_span_stable φ h).1).2 _)
  obtain ⟨x, A, z, ρ, x1, hA, hz, hρ, rfl⟩ := split (p0 _) (lt1 B l.succ_pos) hκ hκ'
  obtain ⟨M, -, hM⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v _ (p0 l) (p1 B l)
  have q0 := one_pos.trans B.q1
  rw [map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    term L.unif i fun y a _ => ⟨_, row_up hm ρ y, lj _ (row_kl (p1 B l) fun j => (bd_vec hb q0.le (norm_nonneg _) (fun a' b => a b a') hρ j).trans_eq (by
      rw [B.pow, B.pow, pow_succ]; field_simp))⟩,
    term L.unif i fun y _ _ => ⟨_, UnitEntryDecomposition.scalarMatrix_succ_mul_comm z _, (B.fix_lev _ φ (B.fix_mono _ _ φ l.le_succ fx)).1 _ hz⟩, ← blockEmbed_localInclusion, (hs φ kh).1 A hA,
    term L.unif i fun y _ a => ⟨RankinSelbergDefinitions.col m (y⁻¹.val *ᵥ x), by rw [((hm _ _).cj m m.le_succ y _).1, mulVec_mulVec, Units.mul_inv, one_mulVec],
      (k1 M (hM ▸ le_rfl)).1 _ (col_mem_maximalCompact hb hm fun j => (bd_vec hb zero_le_one zero_le_one a x1 j).trans_eq (mul_one _))
        (((hm _ _).qz m m.le_succ _).2 ⟨_, 1, ((hm _ _).col m _ 0).1, by rw [map_one, mul_one]⟩)⟩]

end GeneralLinearForms.Newforms
