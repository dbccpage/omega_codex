import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.RelationPreservingAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.WeightOneCuspForm

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En
variable {X : Ctx p} {A : Arith X}

theorem conj_inl_apply₃ (s v : X.F) : kernelConj₂ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) v = s * v * s⁻¹ := by
  simp [kernelConj_eq_left_mul_action_mul_inv]

theorem mem_conj_subgroup_inl_iff₂ (s v : X.F) (W : Subgroup X.F) :
    v ∈ conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W ↔ s⁻¹ * v * s ∈ W := by
  rw [mem_conjugateSubgroup_iff₅, ← map_inv, conj_inl_apply₃, inv_inv]

theorem transport_inl_apply₂ (s : X.F) (w : X.F → ℂ_[p]) (v : X.F) :
    e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) w v = w (s⁻¹ * v * s) := by
  rw [e3_tr, ← map_inv, conj_inl_apply₃, inv_inv, galois_image_inl_eq_one, e3_chi_one, one_mul, e3_smul_one]

theorem form_transport_inl_mul (T : Pre0 A) {W : Subgroup X.F} {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHomomorphisms A W) (s : X.F) {y : X.F}
    (hy : y ∈ W) : conjugateSubgroup₄ (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) W = conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W ∧
      formOfWeightFunction₂ T (conjugateSubgroup₄ (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) W) (e3_tr (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) u) =
      formOfWeightFunction₂ T (conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W) (e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) u) := by
  have hc : conjugateSubgroup₄ (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) W = conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W := by
    ext v
    rw [mem_conj_subgroup_inl_iff₂, mem_conj_subgroup_inl_iff₂, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y by group]
    constructor
    · intro h
      have := W.mul_mem (W.mul_mem hy h) (W.inv_mem hy)
      simpa [mul_assoc] using this
    · intro h
      exact W.mul_mem (W.mul_mem (W.inv_mem hy) h) hy
  refine ⟨hc, ?_⟩
  rw [hc]
  refine formOfWeightFunction_congr₂ T fun v hv => ?_
  replace hv : s⁻¹ * v * s ∈ W := (mem_conj_subgroup_inl_iff₂ s v W).mp hv
  rw [transport_inl_apply₂, transport_inl_apply₂, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y⁻¹⁻¹ by group,
    S8.weightOne_apply_conj hu (W.inv_mem hy) hv]

theorem preservesFormRelations_mul₂ (T : Pre0 A) {W : Subgroup X.F} {s y : X.F} (h : preservesFormRelations₂ T W s) (hy : y ∈ W) :
    preservesFormRelations₂ T W (s * y) := by
  intro m w hw k P hP
  have : (fun j => formOfWeightFunction₂ T (conjugateSubgroup₄ (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) W)
      (e3_tr (SemidirectProduct.inl (s * y) : ArithSemidirectProduct₂ A) (w j))) = fun j => formOfWeightFunction₂ T
      (conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W) (e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) (w j)) :=
    funext fun j => (form_transport_inl_mul T (hw j) s hy).2
  rw [this]
  exact h m w hw k P hP

theorem isClosed_preservesFormRelations₂ (T : Pre0 A) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) :
    IsClosed {s | preservesFormRelations₂ T W s} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_)
  have h1 : (fun x => s⁻¹ * x) ⁻¹' (W : Set X.F) ∈ 𝓝 s :=
    (continuous_const_mul s⁻¹).continuousAt.preimage_mem_nhds (by
      show (W : Set X.F) ∈ 𝓝 (s⁻¹ * s)
      rw [inv_mul_cancel]; exact hW.mem_nhds W.one_mem)
  refine Filter.mem_of_superset h1 fun x hx hr => hs ?_
  have := preservesFormRelations_mul₂ T hr (W.inv_mem hx)
  simpa using this

theorem preservesFormRelations_mono₂ (H : towerEnlargementHypotheses X A) (T : Pre A) {W W' : Subgroup X.F} (hW : IsOpen (W : Set X.F))
    (hW' : IsOpen (W' : Set X.F)) (hle : W' ≤ W) {s : X.F} (h : preservesFormRelations₂ T.toPre0 W' s) : preservesFormRelations₂ T.toPre0 W s := by
  intro m w hw k P hP
  have hc : conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W' ≤ conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W :=
    fun v hv => by rw [mem_conj_subgroup_inl_iff₂] at hv ⊢; exact hle hv
  have e1 : (fun j => formOfWeightFunction₂ T.toPre0 W' (w j)) = fun j => formOfWeightFunction₂ T.toPre0 W (w j) :=
    funext fun j => (e3_res H.gal H.om T hW hW' hle (hw j)).2
  have e2 : (fun j => formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W')
      (e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) (w j))) = fun j => formOfWeightFunction₂ T.toPre0
      (conjugateSubgroup₄ (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) W) (e3_tr (SemidirectProduct.inl s : ArithSemidirectProduct₂ A) (w j)) := funext fun j => by
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl s) hW (hw j)
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem H.conj T (SemidirectProduct.inl s) hW' (e3_res H.gal H.om T hW hW' hle (hw j)).1
    exact (e3_res H.gal H.om T o1 o2 hc c1).2
  have h1 := h m w (fun j => (e3_res H.gal H.om T hW hW' hle (hw j)).1) k P hP
  rwa [e1, e2] at h1

theorem mem_D_of_preservesFormRelations₂ (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (hM : Mx T.toPre0 ⊤) {s : X.F}
    (h : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → preservesFormRelations₂ T.toPre0 W s) : s ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := exists_good_action_of_preservesFormRelations H T hT s fun N hN => ⟨N, hN, le_rfl, h N hN⟩
  exact hM s (Subgroup.mem_top s) ψ ((branchPoint_good_iff_good₂ H T _ ψ).mpr hψ)

theorem exists_eq_mul_of_preservesFormRelations (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (hM : Mx T.toPre0 ⊤) {W0 : Subgroup X.F}
    (hW0 : IsOpen (W0 : Set X.F)) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W : Subgroup X.F,
      IsOpen (W : Set X.F) → W ≤ N → ∀ s, preservesFormRelations₂ T.toPre0 W s → ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w := by
  set Q : Set X.F := {s | ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.mpr fun s ⟨d, hd, w, hw, hs⟩ => by
    have h1 : (fun x => d⁻¹ * x) ⁻¹' (W0 : Set X.F) ∈ 𝓝 s :=
      (continuous_const_mul d⁻¹).continuousAt.preimage_mem_nhds (by
        show (W0 : Set X.F) ∈ 𝓝 (d⁻¹ * s)
        rw [hs, inv_mul_cancel_left]; exact hW0.mem_nhds hw)
    exact Filter.mem_of_superset h1 fun x hx => ⟨d, hd, _, hx, by group⟩
  let ι := {W : Subgroup X.F // IsOpen (W : Set X.F)}
  have : Nonempty ι := ⟨⟨⊤, isOpen_univ⟩⟩
  obtain ⟨⟨N, hN⟩, hNe⟩ := (hQ.isClosed_compl.isCompact).elim_directed_family_closed
    (fun i : ι => {s | preservesFormRelations₂ T.toPre0 i.1 s}) (fun i => isClosed_preservesFormRelations₂ T.toPre0 i.2) (Set.disjoint_iff_inter_eq_empty.2 <| by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hs, h⟩
      exact hs ⟨s, mem_D_of_preservesFormRelations₂ H T hT hM fun W hW => Set.mem_iInter.mp h ⟨W, hW⟩, 1, W0.one_mem, (mul_one s).symm⟩) (fun i j =>
      ⟨⟨i.1 ⊓ j.1, i.2.inter j.2⟩, fun s hs => preservesFormRelations_mono₂ H T i.2 (i.2.inter j.2) inf_le_left hs,
        fun s hs => preservesFormRelations_mono₂ H T j.2 (i.2.inter j.2) inf_le_right hs⟩)
  refine ⟨N, hN, fun W hW hWN s hs => ?_⟩
  by_contra hn
  have : s ∈ Qᶜ ∩ {s | preservesFormRelations₂ T.toPre0 N s} := ⟨hn, preservesFormRelations_mono₂ H T hN hW hWN hs⟩
  rw [hNe.inter_eq] at this
  exact this

end
end AbsoluteGrothendieck.W82.Ls
