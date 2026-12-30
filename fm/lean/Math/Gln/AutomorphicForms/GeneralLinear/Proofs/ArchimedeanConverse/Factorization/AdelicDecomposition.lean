import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.PlaceSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.MirabolicCentreDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Twists.CentralIdele

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (mirabolic_of_components)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq)
open GeneralLinearForms.Proofs₂.ScalarLocalEmbedding (map_partialDiagonal det_partialDiagonal_fin_one map_det' partialDiagonal_unit_one)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem zl {R : Type} [CommRing R] {x : GL (Fin (m + 1)) R} (h : HasLastRowZeroOffDiagonal x) : x.val (Fin.last m) (Fin.last m) * x.inv (Fin.last m) (Fin.last m) = 1 := by
  have h1 : (x.val * x.inv) (Fin.last m) (Fin.last m) = 1 := by rw [x.val_inv]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)] at h1
  · exact h1
  · intro b _ hb
    rw [h b (Fin.val_lt_last hb), zero_mul]
  · simp

theorem loc (hm : St_mat) {R : Type} [CommRing R] {x : GL (Fin (m + 1)) R} (h : HasLastRowZeroOffDiagonal x) :
    ∃ (z : Rˣ) (y : GL (Fin (m + 1)) R) (a : GL (Fin m) R), Uni y ∧ x = blockScalarDiagonal (m + 1) z * (y * up m.le_succ a) := by
  set z : Rˣ := ⟨_, _, zl h, (mul_comm _ _).trans (zl h)⟩ with hz
  have hq : IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) z)⁻¹ * x) := by
    intro a b ha hb
    have ea : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
    subst ea
    show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then (z⁻¹ : Rˣ).val else 1) * x.val) (Fin.last m) b = _
    rw [Matrix.diagonal_mul, if_pos (by simp)]
    by_cases e : Fin.last m = b
    · rw [if_pos e, ← e]; exact (mul_comm _ _).trans (zl h)
    · rw [if_neg e, h b (Fin.val_lt_last (Ne.symm e)), mul_zero]
  obtain ⟨y, a, hy, e⟩ := ((hm R (m + 1)).qz m m.le_succ _).1 hq
  exact ⟨z, y, a, hy.1, by rw [← e]; group⟩

theorem archComponent_scalar (z : (Ad k)ˣ) : glInfiniteComponent (blockScalarDiagonal n z : G k n) = blockScalarDiagonal n (Units.map (pinf : Ad k →+* EE k).toMonoidHom z) := map_partialDiagonal _ _ _ _
theorem localComponent_scalar₄ (v : Pl k) (z : (Ad k)ˣ) : gv v (blockScalarDiagonal n z : G k n) = blockScalarDiagonal n (Units.map (pv v : Ad k →+* _).toMonoidHom z) := map_partialDiagonal _ _ _ _

theorem exists_idele_with_components (hc : St_cmp) (S : Finset (Pl k)) (e : (EE k)ˣ) (f : ∀ v : Pl k, (v.adicCompletion k)ˣ) :
    ∃ z : (Ad k)ˣ, Units.map (pinf : Ad k →+* EE k).toMonoidHom z = e ∧ ∀ v, Units.map (pv v : Ad k →+* _).toMonoidHom z = if v ∈ S then f v else 1 := by
  obtain ⟨ζ, h0, h1⟩ := (hc k 1).ex (blockScalarDiagonal 1 e) (fun v => if v ∈ S then blockScalarDiagonal 1 (f v) else 1) (by
    refine (S.finite_toSet.subset fun v hv => ?_)
    by_contra hn
    exact hv (by show (if v ∈ S then blockScalarDiagonal 1 (f v) else 1) ∈ KO v 1; rw [if_neg (fun h => hn (Finset.mem_coe.2 h))]; exact one_mem _))
  refine ⟨GeneralLinearGroup.det ζ, ?_, fun v => ?_⟩
  · rw [map_det']
    have : GeneralLinearGroup.map pinf ζ = blockScalarDiagonal 1 e := h0
    rw [this, det_partialDiagonal_fin_one]
  · rw [map_det']
    have : GeneralLinearGroup.map (pv v) ζ = if v ∈ S then blockScalarDiagonal 1 (f v) else 1 := h1 v
    rw [this]
    split_ifs
    · rw [det_partialDiagonal_fin_one]
    · rw [map_one]

theorem exists_iwasawa_decomposition_on_off (hc : St_cmp) (hm : St_mat) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) :
    ∃ (z : (Ad k)ˣ) (y : G k (m + 1)) (h : G k m) (x : GL (Fin m) (EE k)) (y' : G k (m + 1)), Uni y ∧ IsTrivialOffPlaces S h ∧ EisensteinSums.IsTrivialAtInfinityAndOn S y' ∧
      g = blockScalarDiagonal (m + 1) z * (y * (uh h * (uh (jE x) * y'))) := by
  obtain ⟨z0, y0, a0, hy0, e0⟩ := loc hm hg.1
  have hl : ∀ v : Pl k, ∃ (z : (v.adicCompletion k)ˣ) (y : GL (Fin (m + 1)) (v.adicCompletion k)) (a : GL (Fin m) (v.adicCompletion k)), Uni y ∧
      (v ∈ S → gv v g = blockScalarDiagonal (m + 1) z * (y * up m.le_succ a)) ∧ (v ∉ S → y = 1 ∧ a = 1) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨z, y, a, hy, e⟩ := loc hm (hg.2 v hv)
      exact ⟨z, y, a, hy, fun _ => e, fun h => absurd hv h⟩
    · exact ⟨1, 1, 1, ((hm _ _).z0 _).1.2 ((hm _ _).qs 0).1, fun h => absurd h hv, fun _ => ⟨rfl, rfl⟩⟩
  choose zf yf af hyf ef nf using hl
  have cof : ∀ {n : ℕ} (f : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k)), (∀ v ∉ S, f v = 1) → ∀ᶠ v in cofinite, f v ∈ KO v n := by
    intro n f hf
    refine (S.finite_toSet.subset fun v hv => ?_)
    by_contra hn
    exact hv (by show f v ∈ KO v n; rw [hf v (fun h => hn (Finset.mem_coe.2 h))]; exact one_mem _)
  obtain ⟨z, hz0, hz⟩ := exists_idele_with_components hc S z0 zf
  obtain ⟨y, hy0', hy⟩ := (hc k (m + 1)).ex y0 yf (cof _ fun v hv => (nf v hv).1)
  obtain ⟨h, hh0, hh⟩ := (hc k m).ex 1 af (cof _ fun v hv => (nf v hv).2)
  obtain ⟨y', hy'0, hy'⟩ := (hc k (m + 1)).ex 1 (fun v => if v ∈ S then 1 else gv v g) (by
    filter_upwards [(hc k (m + 1)).ae g] with v hv
    split_ifs
    · exact one_mem _
    · exact hv)
  refine ⟨z, y, h, a0, y', ?_, ⟨hh0, fun v hv => by rw [hh]; exact (nf v hv).2⟩, ⟨hy'0, fun v hv => by rw [hy', if_pos hv]⟩, ?_⟩
  · refine ((hm _ _).z0 _).1.2 (mirabolic_of_components ?_ fun v => ?_)
    · rw [hy0']; exact ((hm _ _).z0 _).1.1 hy0
    · rw [hy]; exact ((hm _ _).z0 _).1.1 (hyf v)
  · refine (hc k (m + 1)).ext _ _ ?_ fun v => ?_
    · simp only [map_mul]
      rw [archComponent_scalar, hz0, hy0', hy'0, archComponent_upperBlock_eq hm, archComponent_upperBlock_eq hm, hh0, ((hc k m).jE _).1, map_one, one_mul, mul_one]
      exact e0
    · simp only [map_mul]
      rw [localComponent_scalar₄, hz, hy, hy', localComponent_upperBlock hm, localComponent_upperBlock hm, hh, ((hc k m).jE _).2, map_one, one_mul]
      by_cases hv : v ∈ S
      · rw [if_pos hv, if_pos hv, mul_one]; exact ef v hv
      · rw [if_neg hv, if_neg hv, (nf v hv).1, (nf v hv).2, map_one, partialDiagonal_unit_one]; simp

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
