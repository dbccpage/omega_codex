import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.LocalEmbeddingContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ent_le (A : Matrix (Fin m) (Fin m) (EE k)) (i j : Fin m) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j, ‖A i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j, ‖A i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

variable (k m) in
def C0 : ℝ := 2 * ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + 1

theorem mem_boundedIntegralSet_of_near_one (c : St_cmp) {y : G k m} (h1 : ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2) (h2 : ∀ v, gv v y ∈ KO v m) :
    y ∈ (BoundedEntriesSet₂ (C0 k m) : Set (G k m)) := by
  have n1 := norm_nonneg (1 : Matrix (Fin m) (Fin m) (EE k))
  have hA : ‖(glInfiniteComponent y).val‖ ≤ C0 k m := by
    have : (glInfiniteComponent y).val = 1 + ((glInfiniteComponent y).val - 1) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    unfold C0; linarith
  have hB : ‖((glInfiniteComponent y)⁻¹).val‖ ≤ C0 k m := by
    have : ((glInfiniteComponent y)⁻¹).val = 1 - ((glInfiniteComponent y).val - 1) * ((glInfiniteComponent y)⁻¹).val := by
      rw [sub_mul, Units.mul_inv, one_mul]; abel
    have h3 : ‖((glInfiniteComponent y)⁻¹).val‖ ≤ ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + 1 / 2 * ‖((glInfiniteComponent y)⁻¹).val‖ := by
      conv_lhs => rw [this]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    unfold C0; linarith
  intro a b
  refine ⟨⟨(ent_le (glInfiniteComponent y).val a b).trans hA, fun v => (((c k m).ko v _).1 (h2 v) a b).1⟩,
    ⟨?_, fun v => (((c k m).ko v _).1 (h2 v) a b).2⟩⟩
  have : pinf (y.inv a b) = ((glInfiniteComponent y)⁻¹).val a b := by
    rw [← map_inv]; rfl
  rw [this]
  exact (ent_le _ a b).trans hB

def MixedLevelSubgroup (T : Finset (Pl k)) (u₀ : Pl k) (J : Subgroup (GL (Fin m) (u₀.adicCompletion k))) : Subgroup (G k m) where
  carrier := {h | glInfiniteComponent h = 1 ∧ gv u₀ h ∈ J ∧ (∀ u ∈ T, gv u h ∈ KO u m) ∧ ∀ u, u ≠ u₀ → u ∉ T → gv u h = 1}
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul], by rw [map_mul]; exact mul_mem ha.2.1 hb.2.1,
    fun u hu => by rw [map_mul]; exact mul_mem (ha.2.2.1 u hu) (hb.2.2.1 u hu),
    fun u h1 h2 => by rw [map_mul, ha.2.2.2 u h1 h2, hb.2.2.2 u h1 h2, one_mul]⟩
  one_mem' := ⟨map_one _, by rw [map_one]; exact one_mem _, fun u _ => by rw [map_one]; exact one_mem _,
    fun u _ _ => map_one _⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one], by rw [map_inv]; exact inv_mem ha.2.1,
    fun u hu => by rw [map_inv]; exact inv_mem (ha.2.2.1 u hu), fun u h1 h2 => by rw [map_inv, ha.2.2.2 u h1 h2, inv_one]⟩

def NN (C : AdelicGLComponentProperties k m) (S : Set (Pl k)) (M : (Ad k)ˣ) : Subgroup (G k m) where
  carrier := {h | Near S 0 M h}
  mul_mem' := fun ha hb => near_mul C ha hb
  one_mem' := near_one _ _
  inv_mem' := fun ha => near_inv C ha

theorem finite_mixedLevelSubgroup_quotient (K : AdelicBasicFactsHold) {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))}
    (hJ : IsCompact (J : Set (GL (Fin m) (u₀.adicCompletion k)))) (hT : T ⊆ S) (h0 : u₀ ∈ S) (h0' : u₀ ∉ T)
    (M : (Ad k)ˣ) : Finite (MixedLevelSubgroup T u₀ J ⧸ (NN (K.cmp k m) S M).subgroupOf (MixedLevelSubgroup T u₀ J)) := by
  have C := K.cmp k m
  refine fin_idx _ _ ((hJ.image (GeneralLinearForms.Proofs₂.LocalEmbeddingContinuity.jFin_cont (K.bas k) u₀)).mul
    (GeneralLinearForms.Proofs₂.IwasawaCompactSets.cpt (K.bas k) K.box (C0 k m))) (fun x hx => ?_) (C.opn (1 / 2) M (by norm_num))
    fun x hx hn => ?_
  · refine ⟨_, ⟨_, hx.2.1, rfl⟩, (finitePlaceEmbedding u₀ (gv u₀ x))⁻¹ * x, mem_boundedIntegralSet_of_near_one K.cmp ?_ fun v => ?_, by simp⟩
    · rw [map_mul, map_inv, (C.jF _ _).1, hx.1]; simp
    · rw [map_mul, map_inv]
      by_cases e : v = u₀
      · subst e; rw [(C.jF _ _).2.1, inv_mul_cancel]; exact one_mem _
      · rw [(C.jF _ _).2.2 v e, inv_one, one_mul]
        by_cases hv : v ∈ T
        · exact hx.2.2.1 v hv
        · rw [hx.2.2.2 v e hv]; exact one_mem _
  · refine ⟨by rw [hx.1]; simp, fun v hv => hx.2.2.2 v (fun e => hv (e ▸ h0)) fun e => hv (hT e), hn.2.2⟩

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
