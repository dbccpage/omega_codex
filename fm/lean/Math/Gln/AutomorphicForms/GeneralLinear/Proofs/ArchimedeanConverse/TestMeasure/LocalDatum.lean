import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureTypes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

structure Loc (v : Pl k) (r : ℝ) (J : Subgroup (GL (Fin m) (v.adicCompletion k))) (c : GL (Fin m) (v.adicCompletion k) → ℂ) : Prop where
  cpt : IsCompact (J : Set (GL (Fin m) (v.adicCompletion k)))
  mul : ∀ x ∈ J, ∀ y ∈ J, c (x * y) = c x * c y
  abs : ∀ x ∈ J, ‖c x‖ = 1
  nh : {x | x ∈ J ∧ c x = 1} ∈ 𝓝 (1 : GL (Fin m) (v.adicCompletion k))
  uni : ∀ y ∈ J, Uni y → c y = psi (ev v (sup 0 y))
  par : ∀ i, 0 < i → i ≤ m → ∃ (t : (v.adicCompletion k)ˣ) (c' : ℂ), c' ≠ 1 ∧ ‖t.val - 1‖ ≤ r ∧ ‖t.val - 1‖ < 1 ∧
    ∀ o ∈ KO v m, o⁻¹ * blockScalarDiagonal i t * o ∈ J ∧ c (o⁻¹ * blockScalarDiagonal i t * o) = c'

theorem kc_dia_of_norm_sub_one_le (v : Pl k) (i : ℕ) (t : (v.adicCompletion k)ˣ) {ε : ℝ} (h0 : 0 ≤ ε) (h : ‖t.val - 1‖ ≤ ε) : IsCongruentOneWithin v ε (blockScalarDiagonal i t : GL (Fin m) _) := by
  intro a b
  show ‖((diagonal fun a : Fin m => if a.val < i then t.val else 1) - 1) a b‖ ≤ ε
  rw [Matrix.sub_apply]
  by_cases e : a = b
  · subst e
    rw [diagonal_apply_eq, one_apply_eq]
    split_ifs
    · exact h
    · simpa using h0
  · rw [diagonal_apply_ne _ e, one_apply_ne e]; simpa using h0

theorem det_sub_one_le_mem_nhds_one (v : Pl k) {ε : ℝ} (h : 0 < ε) : {x : GL (Fin m) (v.adicCompletion k) | ‖(GeneralLinearGroup.det x).val - 1‖ ≤ ε} ∈ 𝓝 1 := by
  have hc : Continuous fun x : GL (Fin m) (v.adicCompletion k) => x.val.det := Units.continuous_val.matrix_det
  have := hc.continuousAt.preimage_mem_nhds (t := Metric.closedBall 1 ε) (x := 1) (by
    rw [Units.val_one, det_one]; exact Metric.closedBall_mem_nhds _ h)
  refine Filter.mem_of_superset this fun x hx => ?_
  have hx' : dist x.val.det 1 ≤ ε := hx
  rw [dist_eq_norm] at hx'
  exact hx'

theorem loc_of (B : St_base) (hf : St_f1) (ht : ExistsCharacterWithNontrivialPowers) (v : Pl k) {r : ℝ} (hr : 0 < r) (J : Subgroup (GL (Fin m) (v.adicCompletion k)))
    (χ : GL (Fin m) (v.adicCompletion k) → ℂ) (cpt : IsCompact (J : Set (GL (Fin m) (v.adicCompletion k))))
    (mul : ∀ x ∈ J, ∀ y ∈ J, χ (x * y) = χ x * χ y) (abs : ∀ x ∈ J, ‖χ x‖ = 1)
    (nh : {x | x ∈ J ∧ χ x = 1} ∈ 𝓝 (1 : GL (Fin m) (v.adicCompletion k))) (uni : ∀ y ∈ J, Uni y → χ y = psi (ev v (sup 0 y))) :
    ∃ θ : (v.adicCompletion k)ˣ →* ℂˣ, Loc v r J fun x => (θ (GeneralLinearGroup.det x) : ℂ) * χ x := by
  obtain ⟨ε₀, h0, h1, hK⟩ := (hf k v m).1 _ nh
  obtain ⟨K, hKm, -, -, hnor, -⟩ := (hf k v m).2.2 ε₀ h0 h1
  obtain ⟨θ, ha, ⟨ε', e0, he⟩, hp⟩ := ht k v (min r ε₀) m (lt_min hr h0)
  refine ⟨θ, cpt, fun x hx y hy => ?_, fun x hx => ?_, ?_, fun y hy hu => ?_, fun i i0 im => ?_⟩
  · simp only [map_mul, Units.val_mul, mul x hx y hy]; ring
  · rw [norm_mul, ha, abs x hx, one_mul]
  · refine Filter.mem_of_superset (Filter.inter_mem nh (det_sub_one_le_mem_nhds_one v e0)) fun x hx => ⟨hx.1.1, ?_⟩
    show (θ (GeneralLinearGroup.det x) : ℂ) * χ x = 1
    rw [he _ hx.2, hx.1.2, Units.val_one, one_mul]
  · have h2 : GeneralLinearGroup.det y = 1 := ((B.mat _ m).z0 y).2.2.2.2.2.2 hu
    simp only [h2, map_one, Units.val_one, one_mul, uni y hy hu]
  · obtain ⟨t, ht1, hne⟩ := hp i i0 im
    refine ⟨t, ((θ t ^ i : ℂˣ) : ℂ), fun e => hne (Units.ext e), ht1.trans (min_le_left _ _), (ht1.trans (min_le_right _ _)).trans_lt h1, fun o ho => ?_⟩
    have hd : blockScalarDiagonal i t ∈ K := (hKm _).2 (kc_dia_of_norm_sub_one_le v i t h0.le (ht1.trans (min_le_right _ _)))
    have h3 := hnor o⁻¹ ((KO v m).inv_mem ho) _ hd
    rw [inv_inv] at h3
    have h4 := hK _ ((hKm _).1 h3)
    refine ⟨h4.1, ?_⟩
    have h5 : GeneralLinearGroup.det (o⁻¹ * blockScalarDiagonal i t * o) = t ^ i := by
      rw [map_mul, map_mul, map_inv, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ B.mat im, mul_comm, mul_inv_cancel_left]
    simp only [h5, map_pow, h4.2, mul_one]

theorem loc_gen (B : St_base) (hf : St_f1) (ht : ExistsCharacterWithNontrivialPowers) (v : Pl k) {r : ℝ} (hr : 0 < r) :
    ∃ (J : Subgroup (GL (Fin m) (v.adicCompletion k))) (c : GL (Fin m) (v.adicCompletion k) → ℂ), Loc v r J c := by
  obtain ⟨K, hKm, hop, hKO, -, -⟩ := (hf k v m).2.2 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨θ, h⟩ := loc_of B hf ht v hr K (fun _ => 1)
    ((hf k v m).2.1.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hop) hKO) (fun _ _ _ _ => (one_mul 1).symm) (fun _ _ => norm_one)
    (by simpa using hop.mem_nhds K.one_mem) (fun y hy _ => by
      have hb := B.bas k
      have hi : sup 0 y ∈ v.adicCompletionIntegers k := by
        refine Subring.sum_mem _ fun a _ => Subring.sum_mem _ fun b _ => ?_
        split_ifs
        · exact ((hb.nrm v _).1).1 ((((B.cmp k m).ko v y).1 (hKO hy) a b).1)
        · exact Subring.zero_mem _
      have := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.psi_one B.bas B.psi v 1 (sup 0 y) (by rw [map_one, norm_one, one_mul]; exact ((hb.nrm v _).1).2 hi)
      rw [map_one, one_mul] at this
      exact this.symm)
  exact ⟨K, _, h⟩

end GeneralLinearForms.Proofs₂.TestMeasureTypes
