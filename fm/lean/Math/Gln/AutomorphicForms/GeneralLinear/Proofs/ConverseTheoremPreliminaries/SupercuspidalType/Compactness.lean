import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.LocallyCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeSubgroupCompact
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k)

theorem isCompact_unit_closedBall_adicCompletion (hb : St_bas) : IsCompact {x : v.adicCompletion k | ‖x‖ ≤ 1} := by
  have h : {x : v.adicCompletion k | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := by
    ext x; exact ((hb k).nrm v x).1
  rw [h]
  exact isCompact_iff_compactSpace.2 (GeneralLinearForms.Proofs₂.AdeleRingTopology.cO v)

theorem isCompact_closedBall_norm_adicCompletion (hb : St_bas) (c : v.adicCompletion k) (hc : c ≠ 0) : IsCompact {x : v.adicCompletion k | ‖x‖ ≤ ‖c‖} := by
  have h : {x : v.adicCompletion k | ‖x‖ ≤ ‖c‖} = (fun x => c * x) '' {x | ‖x‖ ≤ 1} := by
    ext x
    have h0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    constructor
    · intro hx
      refine ⟨c⁻¹ * x, ?_, by field_simp⟩
      simp only [Set.mem_ofPred_eq, norm_mul, norm_inv] at hx ⊢
      rw [inv_mul_le_iff₀ h0]; simpa using hx
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_ofPred_eq, norm_mul] at hy ⊢
      exact mul_le_of_le_one_right h0.le hy
  rw [h]
  exact (isCompact_unit_closedBall_adicCompletion v hb).image (continuous_const.mul continuous_id)

variable (δ : (v.adicCompletion k)ˣ)

def Box (m : ℕ) : Set (Matrix (Fin m) (Fin m) (v.adicCompletion k)) := {x | ∀ a b : Fin m, ‖x a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val)}

theorem box_cpt (hb : St_bas) : IsCompact (Box v δ m) := by
  have h : Box v δ m = Set.pi Set.univ fun a : Fin m => Set.pi Set.univ fun b : Fin m =>
      {z : v.adicCompletion k | ‖z‖ ≤ ‖δ.val ^ ((b.val : ℤ) - a.val)‖} := by
    ext x
    exact ⟨fun h a _ b _ => by simpa [norm_zpow] using h a b, fun h a b => by simpa [norm_zpow] using h a trivial b trivial⟩
  rw [h]
  exact isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall_norm_adicCompletion v hb _ (zpow_ne_zero _ δ.ne_zero)

theorem val_mem_box_of_mem_typeSubgroup {u : v.adicCompletion k} {x : GL (Fin m) (v.adicCompletion k)} (h : InJ v δ u x) : x.val ∈ Box v δ m := by
  intro a b
  have := h.2 a b
  split_ifs at this with h1 h2
  · exact this
  · subst h2
    have e : x.val a a = (x.val a a - u) + u := by ring
    rw [sub_self, zpow_zero, e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this.le h.1.le)
  · exact this.le

theorem cont_ent (a b : Fin m) : Continuous fun x : GL (Fin m) (v.adicCompletion k) => x.val a b :=
  Units.continuous_val.matrix_elem a b

theorem open_le {X : Type} [TopologicalSpace X] (f : X → v.adicCompletion k) (hf : Continuous f) (r : ℝ) (hr : 0 < r) :
    IsOpen {x | ‖f x‖ ≤ r} := by
  have : {x | ‖f x‖ ≤ r} = f ⁻¹' Metric.closedBall 0 r := by ext x; simp
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage hf

theorem open_lt {X : Type} [TopologicalSpace X] (f : X → v.adicCompletion k) (hf : Continuous f) (r : ℝ) :
    IsOpen {x | ‖f x‖ < r} := isOpen_lt (continuous_norm.comp hf) continuous_const

theorem isOpen_typeSubgroup (u : v.adicCompletion k) : IsOpen {x : GL (Fin m) (v.adicCompletion k) | InJ v δ u x} := by
  unfold InJ
  refine isOpen_const.and ?_
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  split_ifs with h1 h2
  · exact open_le v _ (cont_ent v a b) _ (zpow_pos (norm_pos_iff.2 δ.ne_zero) _)
  · exact open_lt v _ ((cont_ent v a b).sub continuous_const) _
  · exact open_lt v _ (cont_ent v a b) _

theorem closedJ (h1 : St_ty1) : IsClosed {x : GL (Fin m) (v.adicCompletion k) | ∃ u, InJ v δ u x} := by
  obtain ⟨h11, -, h12⟩ := h1 k m v δ
  let J : Subgroup (GL (Fin m) (v.adicCompletion k)) :=
    { carrier := {x | ∃ u, InJ v δ u x}
      mul_mem' := by
        rintro x y ⟨u, hu⟩ ⟨u', hu'⟩
        exact ⟨_, (h12 u x hu).2.2 u' y hu'⟩
      one_mem' := ⟨1, h11⟩
      inv_mem' := by
        rintro x ⟨u, hu⟩
        exact ⟨_, (h12 u x hu).2.1⟩ }
  have ho : IsOpen (J : Set (GL (Fin m) (v.adicCompletion k))) := by
    have : (J : Set (GL (Fin m) (v.adicCompletion k))) = ⋃ u, {x | InJ v δ u x} := by
      ext x; simp [J]
    rw [this]
    exact isOpen_iUnion fun u => isOpen_typeSubgroup v δ u
  exact J.isClosed_of_isOpen ho

theorem isCompact_box_inter_inv_box (hb : St_bas) : IsCompact {x : GL (Fin m) (v.adicCompletion k) | x.val ∈ Box v δ m ∧ x⁻¹.val ∈ Box v δ m} := by
  have h2 : IsCompact (MulOpposite.unop ⁻¹' Box v δ m) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.2 (box_cpt v δ hb)
  have hK := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin m) (Fin m) (v.adicCompletion k))).isCompact_preimage
      ((box_cpt v δ hb).prod h2)
  exact hK

theorem cpt (hb : St_bas) (h1 : St_ty1) : IsCompact {x : GL (Fin m) (v.adicCompletion k) | ∃ u, InJ v δ u x} := by
  refine (isCompact_box_inter_inv_box v δ hb).of_isClosed_subset (closedJ v δ h1) ?_
  rintro x ⟨u, hu⟩
  exact ⟨val_mem_box_of_mem_typeSubgroup v δ hu, val_mem_box_of_mem_typeSubgroup v δ ((h1 k m v δ).2.2 u x hu).2.1⟩

end GeneralLinearForms.Proofs₂.TypeSubgroupCompact
