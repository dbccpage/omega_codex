import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.FiniteSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.Units

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem ex_esymm (m : ℕ) (e : ℕ → ℂ) (h0 : e 0 = 1) : ∃ a : Multiset ℂ, a.card = m ∧ ∀ i ≤ m, a.esymm i = e i := by
  let d : ℕ → ℂ := fun j => (-1) ^ (m - j) * e (m - j)
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j
  have hc : ∀ j, P.coeff j = if j ∈ Finset.range (m + 1) then d j else 0 := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hm : P.coeff m = 1 := by rw [hc, if_pos (by simp)]; simp [d, h0]
  have hdeg : P.natDegree = m := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hm]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hc, if_neg (by simp; omega)]
  have hl : P.leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hdeg, hm]
  have hr : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits P)
  refine ⟨P.roots, hr.trans hdeg, fun i hi => ?_⟩
  have := Polynomial.coeff_eq_esymm_roots_of_card hr (k := m - i) (by omega)
  rw [hl, hdeg, hc, if_pos (Finset.mem_range.2 (by omega)), one_mul] at this
  have e1 : m - (m - i) = i := by omega
  simp only [d, e1] at this
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this).symm

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem rightTranslate_apply₅ (y : G k m) (φ : AdelicBoundedContinuous k m) (g : G k m) : RightTranslationOperator₂ y φ g = φ (g * y) := rfl

theorem idele (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (v : Pl k) (t : (v.adicCompletion k)ˣ) :
    ∃ z : (Ad k)ˣ, (finitePlaceEmbedding v (blockScalarDiagonal m t) : G k m) = blockScalarDiagonal m z := by
  have key : ∀ s : (v.adicCompletion k)ˣ, pinf (1 + ev v (s.val - 1)) = 1 ∧ pv v (1 + ev v (s.val - 1)) = s.val ∧
      ∀ w ≠ v, pv w (1 + ev v (s.val - 1)) = 1 := by
    intro s
    obtain ⟨a1, a2, a3⟩ := B.ev v (s.val - 1)
    refine ⟨by rw [map_add, map_one, a1, add_zero], by rw [map_add, map_one, a2]; ring, fun w hw => ?_⟩
    rw [map_add, map_one, a3 w hw, add_zero]
  have hmul : ∀ s : (v.adicCompletion k)ˣ, (1 + ev v (s.val - 1)) * (1 + ev v ((s⁻¹).val - 1)) = 1 := by
    intro s
    refine B.ext _ _ ?_ fun w => ?_
    · rw [map_mul, (key s).1, (key s⁻¹).1, mul_one, map_one]
    · by_cases hw : w = v
      · subst hw; rw [map_mul, (key s).2.1, (key s⁻¹).2.1, s.mul_inv, map_one]
      · rw [map_mul, (key s).2.2 w hw, (key s⁻¹).2.2 w hw, mul_one, map_one]
  refine ⟨⟨_, _, hmul t, by simpa using hmul t⁻¹⟩, ?_⟩
  refine C.ext _ _ ?_ fun w => ?_
  · rw [(C.jF v _).1]
    unfold glInfiniteComponent
    rw [← GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_map]
    have : Units.map (pinf (k := k) : Ad k →* EE k) ⟨_, _, hmul t, by simpa using hmul t⁻¹⟩ = 1 := Units.ext (key t).1
    rw [this, GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_eq_one]
  · unfold gv
    rw [← GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_map]
    by_cases hw : w = v
    · subst hw
      have : Units.map (pv w : Ad k →* w.adicCompletion k) ⟨_, _, hmul t, by simpa using hmul t⁻¹⟩ = t := Units.ext (key t).2.1
      rw [this]; exact (C.jF w _).2.1
    · have : Units.map (pv w : Ad k →* w.adicCompletion k) ⟨_, _, hmul t, by simpa using hmul t⁻¹⟩ = 1 := Units.ext ((key t).2.2 w hw)
      rw [this, GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_eq_one]; exact (C.jF v _).2.2 w hw

theorem level_invariant_maximalCompact (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (v : Pl k) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1) (φ : G k m → ℂ)
    (hL : Lev Set.univ M φ) (x : GL (Fin m) (v.adicCompletion k)) (hx : x ∈ KO v m) (g : G k m) : φ (g * finitePlaceEmbedding v x) = φ g := by
  refine hL _ g ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
  · rw [(C.jF v x).1]; simp
  · by_cases hw : w = v
    · subst hw
      rw [(C.jF w x).2.1]
      refine ⟨hx, fun a b => ?_⟩
      rw [hM, Matrix.sub_apply, sub_eq_add_neg]
      refine ((B.nrm w _).2.2 _).2.trans (max_le (((C.ko w x).1 hx a b).1) ?_)
      rw [norm_neg]; exact GeneralLinearForms.Proofs₂.PureFormTranslates.one_le a b
    · rw [(C.jF v x).2.2 w hw]
      exact ⟨one_mem _, fun a b => by simp⟩

theorem hecke_sum (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ m) (F : G k m → ℂ)
    (g : G k m) : hecke v (blockScalarDiagonal i ϖ) F g =
      ∑ h ∈ (GeneralLinearForms.Proofs₂.PureFormTranslates.orbit_fin hcos v i ϖ hϖ hi).toFinset, F (g * finitePlaceEmbedding v h.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _

def hop (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ m) : AdelicBoundedContinuous k m →L[ℂ] AdelicBoundedContinuous k m :=
  ∑ h ∈ (GeneralLinearForms.Proofs₂.PureFormTranslates.orbit_fin hcos v i ϖ hϖ hi).toFinset, RightTranslationOperator₂ (finitePlaceEmbedding v h.out)

theorem coe_hop_eq_hecke (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ m) (φ : AdelicBoundedContinuous k m) :
    ⇑(hop hcos v i ϖ hϖ hi φ) = hecke v (blockScalarDiagonal i ϖ) φ := by
  funext g
  rw [hecke_sum hcos v i ϖ hϖ hi]
  simp [hop, rightTranslate_apply₅]

theorem hecke_cen (v : Pl k) (t : GL (Fin m) (v.adicCompletion k)) (F : G k m → ℂ) (c : G k m) (hc : ∀ g, c * g = g * c) (g : G k m) :
    hecke v t (fun x => F (x * c)) g = hecke v t F (g * c) := by
  unfold hecke
  refine finsum_congr fun h => finsum_congr fun _ => ?_
  show F (g * finitePlaceEmbedding v h.out * c) = _
  rw [mul_assoc, mul_assoc, hc]

theorem hecke_conj (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ m) (F : G k m → ℂ)
    (g : G k m) : hecke v (blockScalarDiagonal i ϖ) (fun x => conj (F x)) g = conj (hecke v (blockScalarDiagonal i ϖ) F g) := by
  rw [hecke_sum hcos v i ϖ hϖ hi, hecke_sum hcos v i ϖ hϖ hi, map_sum]

theorem hecke_comm (hcos : St_cos) (C : AdelicGLComponentProperties k m) {v w : Pl k} (hvw : w ≠ v) (i j : ℕ) (ϖ : (v.adicCompletion k)ˣ)
    (ϖ' : (w.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hϖ' : Unif w ϖ') (hi : i ≤ m) (hj : j ≤ m) (F : G k m → ℂ) :
    hecke v (blockScalarDiagonal i ϖ) (hecke w (blockScalarDiagonal j ϖ') F) = hecke w (blockScalarDiagonal j ϖ') (hecke v (blockScalarDiagonal i ϖ) F) := by
  funext g
  rw [hecke_sum hcos v i ϖ hϖ hi, hecke_sum hcos w j ϖ' hϖ' hj]
  simp only [hecke_sum hcos v i ϖ hϖ hi, hecke_sum hcos w j ϖ' hϖ' hj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, mul_assoc, GeneralLinearForms.Proofs₂.PureFormTranslates.comm_fin C hvw]

end GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
