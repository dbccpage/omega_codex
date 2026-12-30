import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Space

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces IsWhittakerTypeWeight)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass Ofs)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance (eqv rinv)
open GeneralLinearForms.Proofs₂.TestFunctionGauge (uni_inv uni_mul)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm uni_up)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem up_inj {R : Type} [CommRing R] (h : m ≤ n) {x y : GL (Fin m) R} (e : up h x = up h y) : x = y := by
  ext a b
  have := congrArg (·.val (a.castLE h) (b.castLE h)) e
  simpa [((reductionTheory_matrix_holds R n).up m h _).2.2.2.2] using this
def d0 (m : ℕ) (D : (Ad k)ˣ) : G k m := dg fun i => D ^ (m - i.val)
theorem up_d0 (D : (Ad k)ˣ) : up m.le_succ (d0 m D) = dd m D := by
  rw [d0, dd, RankinSelbergPairLocalFactors.blockEmbedding_diagonal_eq_diagonal_pad]
  congr 1; funext i
  split_ifs with e
  · rfl
  · rw [show m - i.val = 0 by omega, pow_zero]
theorem ginf_d0_eq_one {D : (Ad k)ˣ} (hD : IsDif D) : glInfiniteComponent (d0 m D) = 1 := (((reductionTheory_matrix_holds _ _).map _ pinf).2.2.1 _).trans (by
  rw [← RankinSelbergUnfoldingValue.diagonal_unit_one_of_commRing]; congr 1; funext i; exact Units.ext (by simp [hD.1]))
theorem ev_add (v : Pl k) (x y) : ev v (x + y) = ev v x + ev v y := Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

section
variable (D : (Ad k)ˣ) (v : Pl k)
def cj (κ : GL (Fin m) (v.adicCompletion k)) : GL (Fin m) (v.adicCompletion k) := gv v (d0 m D) * κ * (gv v (d0 m D))⁻¹
def lw (x : GL (Fin m) (v.adicCompletion k)) : ℂ := if h : ∃ y, Uni y ∧ ∃ κ ∈ KO v m, x = y * cj D v κ then psi (ev v (sup 0 h.choose)) else 0
variable {D v}
theorem differentConj_mul (a b : GL (Fin m) (v.adicCompletion k)) : cj D v (a * b) = cj D v a * cj D v b := by unfold cj; group
theorem psi_differentConj_eq_one (hD : IsDif D) {κ} (h : κ ∈ KO v m) : psi (ev v (sup 0 (cj D v κ))) = 1 := by
  have B := adelic_analysis_basis_statement k
  have e : sup 0 (cj D v κ) = pv v D.val * sup 0 κ := by
    have d : gv v (d0 m D) = dg fun i => Units.map (pv v).toMonoidHom D ^ (m - i.val) := (((reductionTheory_matrix_holds _ _).map _ (pv v)).2.2.1 _).trans (by simp only [map_pow])
    simp only [sup, Finset.mul_sum, cj, d]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with e
    · rw [Units.val_mul, Units.val_mul, TestFunctionGauge.diagonalGL_val₇, TestFunctionGauge.diagonalGL_inv_val₂, mul_diagonal, diagonal_mul, mul_right_comm, ← Units.val_mul,
        show m - a.val = m - b.val + 1 by omega, pow_succ', mul_inv_cancel_right]; rfl
    · simp
  rw [← (hD.2.2 v 1).2 norm_one.le (sup 0 κ) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => by
      split_ifs; exacts [(((adelicAnalysis_aux_three_holds k m).ko v κ).1 h a b).1, by simp]), e]
  congr 1
  refine B.ext _ _ (by simp [(B.ev v _).1]) fun w => ?_
  by_cases d : w = v
  · subst d; simp [(B.ev w _).2.1]
  · simp [(B.ev v _).2.2 w d]
theorem localWhittaker_unipotent_mul (hD : IsDif D) {y κ} (hy : Uni y) (h : κ ∈ KO v m) : lw D v (y * cj D v κ) = psi (ev v (sup 0 y)) := by
  have e : ∃ z, Uni z ∧ ∃ κ' ∈ KO v m, y * cj D v κ = z * cj D v κ' := ⟨y, hy, κ, h, rfl⟩
  rw [lw, dif_pos e]
  obtain ⟨a, κ', b, c⟩ := e.choose_spec
  generalize e.choose = z at a c
  have d : y⁻¹ * z = cj D v (κ * κ'⁻¹) := by
    rw [← mul_left_inj (cj D v κ'), mul_assoc, ← c, ← differentConj_mul]; group
  rw [← mul_inv_cancel_left y z, (reductionTheory_matrix_holds _ m).sup 0 _ _ hy (uni_mul reductionTheory_matrix_holds _ _ (uni_inv reductionTheory_matrix_holds _ hy) a), ev_add, (adelic_analysis_additive_character k).1, d,
    psi_differentConj_eq_one hD (mul_mem h (inv_mem b)), mul_one]
theorem support_localWhittaker {x} (h : lw D v x ≠ 0) : ∃ y, Uni y ∧ ∃ κ ∈ KO v m, x = y * cj D v κ := by_contra fun e => h (dif_neg e)
theorem lw_cj_eq_one (hD : IsDif D) {κ} (h : κ ∈ KO v m) : lw D v (cj D v κ) = 1 := by
  have := localWhittaker_unipotent_mul hD EulerFactorisationIwasawaSplitting.uni_one h
  rwa [one_mul, show (1 : GL (Fin m) _) = cj D v 1 by simp [cj], psi_differentConj_eq_one hD (one_mem _)] at this
theorem lw_uni_mul_mul_cj (hD : IsDif D) {y κ} (hy : Uni y) (h : κ ∈ KO v m) (x) : lw D v (y * x * cj D v κ) = psi (ev v (sup 0 y)) * lw D v x := by
  by_cases e : ∃ y, Uni y ∧ ∃ κ ∈ KO v m, x = y * cj D v κ
  · obtain ⟨z, a, κ', b, rfl⟩ := e
    rw [← mul_assoc, mul_assoc (y * z), ← differentConj_mul, localWhittaker_unipotent_mul hD (uni_mul reductionTheory_matrix_holds _ _ hy a) (mul_mem b h), localWhittaker_unipotent_mul hD a b, (reductionTheory_matrix_holds _ m).sup 0 _ _ hy a, ev_add, (adelic_analysis_additive_character k).1]
  · rw [show lw D v x = 0 from dif_neg e, mul_zero]
    refine dif_neg fun ⟨z, a, κ', b, c⟩ => e ⟨_, uni_mul reductionTheory_matrix_holds _ _ (uni_inv reductionTheory_matrix_holds _ hy) a, _, mul_mem b (inv_mem h), ?_⟩
    rw [differentConj_mul, ← mul_assoc, mul_assoc y⁻¹, ← c]; unfold cj; group
theorem lw_uni_mul (hD : IsDif D) {y : GL (Fin m) _} (hy : Uni y) (x) : lw D v (y * x) = psi (ev v (sup 0 y)) * lw D v x := by
  simpa [cj] using lw_uni_mul_mul_cj hD hy (one_mem _) x
theorem lw_mul_of_conj_mem_KO (hD : IsDif D) {z : GL (Fin m) _} (h : (gv v (d0 m D))⁻¹ * z * gv v (d0 m D) ∈ KO v m) (x) : lw D v (x * z) = lw D v x := by
  have := lw_uni_mul_mul_cj hD EulerFactorisationIwasawaSplitting.uni_one h x
  have e : cj D v ((gv v (d0 m D))⁻¹ * z * gv v (d0 m D)) = z := by unfold cj; group
  rwa [one_mul, e, show (1 : GL (Fin m) _) = cj D v 1 by simp [cj], psi_differentConj_eq_one hD (one_mem _), one_mul] at this
theorem continuous_localWhittaker (hD : IsDif D) : Continuous (lw D v : GL (Fin m) _ → ℂ) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  filter_upwards [((RecurrencesAndSeparation_Lib_loc.isOpen_integralGL₇ (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k m) v).preimage
    (show Continuous fun z => (gv v (d0 m D))⁻¹ * (x⁻¹ * z) * gv v (d0 m D) from (continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)).mem_nhds (x := x) (by simp)] with z hz
  rw [← lw_mul_of_conj_mem_KO hD hz x, mul_inv_cancel_left]

variable [AdeleTopologyProperties k]
theorem co_mul_jFin_eq_lw_mul (hD : IsDif D) {φ : AdelicBoundedContinuous k (m + 1)} (i : IsInvariantRationalUnipotentFromRow (m + 1) φ) (no : Nor D v φ) {g} (hg : gv v g = 1) (x) :
    co 1 0 φ (g * finitePlaceEmbedding v (up m.le_succ x)) = lw D v x * co 1 0 φ g := by
  have B := s_converseTheoremPreliminaries_St_base
  have u : ∀ κ, up m.le_succ (cj D v κ) = gv v (dd m D) * up m.le_succ κ * (gv v (dd m D))⁻¹ := fun κ => by
    rw [cj, map_mul, map_mul, map_inv, ← gv_up_comm reductionTheory_matrix_holds, up_d0]
  by_cases e : ∃ y, Uni y ∧ ∃ κ ∈ KO v m, x = y * cj D v κ
  · obtain ⟨y, a, κ, b, rfl⟩ := e
    rw [map_mul, map_mul, u, ← conj_jFin₂, ← mul_assoc g, rinv B (no.1 κ b), ← mul_one (g * _), eqv B s_EisensteinSums_St_coC φ.continuous i hg (uni_up reductionTheory_matrix_holds _ a),
      localWhittaker_unipotent_mul hD a b, ((reductionTheory_matrix_holds _ _).up _ _ y).2.2.2.1, map_one, one_mul, mul_one]
  · rw [show lw D v x = 0 from dif_neg e, zero_mul]
    by_contra ne
    obtain ⟨y, a, κ, b, c⟩ := no.2 _ x (by rw [map_mul, hg, one_mul, ((adelicAnalysis_aux_three_holds k _).jF v _).2.1]) ne
    exact e ⟨y, a, κ, b, up_inj m.le_succ (by rw [c, map_mul, u]; group)⟩
end

variable [AdeleTopologyProperties k]
theorem shintani_formula {v : Pl k} {ϖ} (hϖ : Unif v ϖ) {a : Multiset ℂ} (ha : a.prod ≠ 0) : ∃ s : (Fin (m + 1) → ℤ) → ℂ, ∀ (S : Finset (Pl k)) (φ : AdelicBoundedContinuous k (m + 1)) g, IsUnramifiedCharacterOff (1 : k) S → v ∉ S →
    IsInvariantRationalUnipotentFromRow (m + 1) φ → Sat v φ a → gv v g = 1 → (co 1 0 φ g ≠ 0 → Pieri a s ∧ s 0 = 1) ∧ ∀ y l, ∀ κ ∈ KO v (m + 1), Uni y →
      co 1 0 φ (g * finitePlaceEmbedding v (y * dg (fun j => ϖ ^ l j) * κ)) = psi (ev v (sup 0 y)) * (s l / (√(q v) : ℂ) ^ twoRhoPairing l) * co 1 0 φ g := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  have B := s_converseTheoremPreliminaries_St_base
  obtain ⟨s, H⟩ := s_Rw_St_fac k (m + 1) 1 D v ϖ a hD hϖ ha
  refine ⟨s, fun S φ g un hv i sa hg => ?_⟩
  obtain ⟨h1, h2⟩ := H φ S 1 g i sa hv (base_one hD un) (hg ▸ one_mem _)
  simp only [show (dg 1 : G k (m + 1)) = 1 from Units.ext (by simp [dg]), one_mul] at h1 h2
  refine ⟨h1, fun y l κ hκ hy => ?_⟩
  rw [map_mul, map_mul, ← mul_assoc, rinv B (sa.2.1 κ hκ), ← mul_assoc, eqv B s_EisensteinSums_St_coC φ.continuous i hg hy, comm1 B.cmp hg, h2, map_one, one_mul, mul_assoc]

theorem exists_sph (v : Pl k) (a : Multiset ℂ) : ∃ W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, ∀ (S : Finset (Pl k)) (φ : AdelicBoundedContinuous k (m + 1)), IsUnramifiedCharacterOff (1 : k) S → v ∉ S → a.prod ≠ 0 →
    IsInvariantRationalUnipotentFromRow (m + 1) φ → Sat v φ a → (∀ x g, gv v g = 1 → co 1 0 φ (g * finitePlaceEmbedding v x) = W x * co 1 0 φ g) ∧ (co 1 0 φ 1 ≠ 0 → Spherical v a W ∧ ∀ κ ∈ KO v (m + 1), W κ = 1) := by
  by_cases ha : a.prod = 0
  · exact ⟨0, fun _ _ _ _ h => (h ha).elim⟩
  obtain ⟨ϖ, hϖ⟩ := RankinSelbergHolomorphy.unif_ex v
  obtain ⟨s, H⟩ := shintani_formula (m := m) hϖ ha
  choose l y κ hy hκ e using fun x => (everyPlace_iwa_holds k v (m + 1) ϖ hϖ x).exists
  refine ⟨fun x => psi (ev v (sup 0 (y x))) * (s (l x) / (√(q v) : ℂ) ^ twoRhoPairing (l x)), fun S φ un hv _ i sa => ?_⟩
  have E := fun x g hg => (congrArg (fun z => co 1 0 φ (g * finitePlaceEmbedding v z)) (e x)).trans ((H S φ g un hv i sa hg).2 _ _ _ (hκ x) (hy x))
  refine ⟨E, fun ne => ⟨fun ϖ' h' => ?_, fun o ho => mul_right_cancel₀ ne ?_⟩⟩
  · obtain ⟨s', H'⟩ := shintani_formula (m := m) h' ha
    obtain ⟨h1, h2⟩ := H' S φ 1 un hv i sa (map_one _)
    exact ⟨s', (h1 ne).1, (h1 ne).2, fun z j o ho hz => mul_right_cancel₀ ne ((E _ 1 (map_one _)).symm.trans (h2 z j o ho hz))⟩
  · exact (E o 1 (map_one _)).symm.trans ((rinv s_converseTheoremPreliminaries_St_base (sa.2.1 o ho) 1).trans (one_mul _).symm)

end GeneralLinearForms.Growth.WhittakerTestVectors
