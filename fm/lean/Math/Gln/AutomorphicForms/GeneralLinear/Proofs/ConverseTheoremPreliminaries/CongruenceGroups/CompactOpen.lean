import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.Neighbourhood

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_one_entry_le_one (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (EE k)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs
  · rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
  · simp

theorem box_of (hC : AdelicGLComponentProperties k n) {g : G k n} (h1 : glInfiniteComponent g = 1) (h2 : ∀ w, gv w g ∈ KO w n) (a b : Fin n) :
    g.val a b ∈ box (k := k) 1 := by
  refine ⟨?_, fun w => ?_⟩
  · have : pinf (g.val a b) = (glInfiniteComponent g).val a b := rfl
    rw [this, h1]; exact norm_one_entry_le_one a b
  · exact (((hC.ko w _).1 (h2 w)) a b).1

theorem isCompact_maximalCompact₉ (hB : St_base) (v : Pl k) : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := by
  have hC := hB.cmp k n
  have : (KO v n : Set (GL (Fin n) (v.adicCompletion k))) = gv v '' (BoundedEntriesSet₂ 1 : Set (G k n)) := by
    ext y
    constructor
    · intro hy
      have hj := hC.jF v y
      have hw : ∀ w, gv w (finitePlaceEmbedding v y) ∈ KO w n := fun w => by
        by_cases h : w = v
        · subst h; rw [hj.2.1]; exact hy
        · rw [hj.2.2 w h]; exact one_mem _
      refine ⟨finitePlaceEmbedding v y, fun a b => ⟨box_of hC hj.1 hw a b, ?_⟩, hj.2.1⟩
      exact box_of hC (g := (finitePlaceEmbedding v y)⁻¹) (by rw [map_inv, hj.1, inv_one])
        (fun w => by rw [map_inv]; exact inv_mem (hw w)) a b
    · rintro ⟨o, ho, rfl⟩
      exact (hB.om k n).ko 1 o ho v
  rw [this]
  exact ((hB.om k n).cpt 1).image (hC.cont.2.2 v)

theorem main : St_base → St_f1 := by
  intro hB k _ _ v n
  have hu : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hB.bas k).nrm v x).2.2 y).2
  refine ⟨fun U hU => gl_nhd hu U hU, isCompact_maximalCompact₉ hB v, fun ε h0 h1 => ?_⟩
  let J : Subgroup (GL (Fin n) (v.adicCompletion k)) :=
    { carrier := {x | IsCongruentToOne ε x}
      mul_mem' := fun hx hy => kg_mul_of_ultrametric hu h0.le h1.le hx hy
      one_mem' := kg_one_of_nonneg h0.le
      inv_mem' := fun hx => kg_inv_of_ultrametric hu h0.le h1 hx }
  refine ⟨J, fun x => Iff.rfl, Subgroup.isOpen_of_mem_nhds J (setOf_kg_mem_nhds_one h0), ?_, ?_, ?_⟩
  · exact fun x hx => ((hB.cmp k n).ko v x).2 fun a b => ⟨norm_entry_le_one_of_kg hu h1.le hx a b, inv_int hu h0.le h1 hx a b⟩
  · exact fun o ho x hx => kg_conj_of_integral hu h0.le (((hB.cmp k n).ko v o).1 ho) hx
  · intro x hx
    obtain ⟨u, b, hu1, hb, hU, e, hz⟩ := dec hu (hB.mat _ n) h0.le h1 n x hx
    exact ⟨u, hu1, b, hb, hU, e, fun a c hac => hz a c hac (by omega)⟩
end GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods
