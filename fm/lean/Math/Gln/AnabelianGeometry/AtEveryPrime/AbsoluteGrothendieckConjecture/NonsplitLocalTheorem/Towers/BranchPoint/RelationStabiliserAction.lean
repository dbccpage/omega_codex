import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.RelationStabiliserAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementRamification

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.W82.En
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def preservesFormRelations₃AtEveryPrime (T : Pre0AtEveryPrime A) (W : Subgroup X.F) (s : X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]), (∀ j, w j ∈ WeightOneHoms₄AtEveryPrime A W) → ∀ (k : ℕ) (P : MvPolynomial (Fin m) (Qb p)),
    P.IsHomogeneous k → (MvPolynomial.aeval (fun j => characterForm₂AtEveryPrime T W (w j)) P = 0 ↔
      MvPolynomial.aeval (fun j => characterForm₂AtEveryPrime T (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W)
        (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) (w j))) P = 0)

theorem exists_towerAction_of_sameY_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (f : GroupCrossedProductAtEveryPrime A) (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK)
    (hφs : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (crossedGaloisElemAtEveryPrime f⁻¹ s))
    (hφOm : ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v' = f⁻¹ * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (f⁻¹).right * (((f⁻¹).right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄AtEveryPrime A V' ↔ w ∈ WeightOneHoms₄AtEveryPrime A V) ∧ ∀ g, T'.IsDifferentialFormOf₂ V' w' (φ g) ↔ T.IsDifferentialFormOf₂ V w g)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0AtEveryPrime W) :
    ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime H.gal H.om T T' hT hgood
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₄AtEveryPrime A V,
      characterForm₂AtEveryPrime T'.toPre0AtEveryPrime V u = φ (characterForm₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hV hu
    have h := hφOm (crossedConjSubgroupAtEveryPrime f V) V (e3_tr_atEveryPrime f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (crossedConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f u) v v' hv
      rwa [crossedConjSubgroup_inv_crossedConjSubgroup_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    exact characterForm_eq_atEveryPrime H.gal H.om T' hV hu ((h.2.2 _).2 (characterForm_spec_atEveryPrime H.gal H.om T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (crossedGaloisElemAtEveryPrime f⁻¹ (crossedGaloisElemAtEveryPrime f s))
    rw [crossedGaloisElem_inv_atEveryPrime]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', characterFormRatio₂AtEveryPrime, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

theorem galoisPart_inl₅_atEveryPrime (s : X.F) : crossedGaloisElemAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) = 1 := by simp [crossedGaloisElemAtEveryPrime]

theorem exists_towerAction_of_preservesFormRelations_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (s : X.F)
    (h : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧
      preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W s) : ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s) ψ := by
  set f : GroupCrossedProductAtEveryPrime A := CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s
  obtain ⟨T', φ, hφs, -, -, -, hφOm, -, -⟩ := H.conj X A T f⁻¹
  have hφ1 : ∀ c : Qb p, φ (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T'.KK c := fun c => by
    rw [hφs]
    have : ((f⁻¹.right : A.G1) : padicAbsGaloisGroup p) = 1 := by simp [f]
    rw [this]; rfl
  refine exists_towerAction_of_sameY_atEveryPrime H T hT f T' φ hφs hφOm fun N hN => ?_
  obtain ⟨W, hW, hWN, hR⟩ := h N hN
  refine ⟨W, hW, hWN, fun m w g g' hj k P hP => ?_⟩
  have hg : g = fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime W (w j) :=
    funext fun j => (characterForm_eq_atEveryPrime H.gal H.om T hW (hj j).1 (hj j).2.1).symm
  have hg' : g' = fun j => φ (characterForm₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime f W) (e3_tr_atEveryPrime f (w j))) := funext fun j => by
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T f hW (hj j).1
    have h1 := hφOm (crossedConjSubgroupAtEveryPrime f W) W (e3_tr_atEveryPrime f (w j)) (w j) hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (crossedConjSubgroupAtEveryPrime f W) (e3_tr_atEveryPrime f (w j)) v v' hv
      rwa [crossedConjSubgroup_inv_crossedConjSubgroup_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    have h2 := (h1.2.2 _).2 (characterForm_spec_atEveryPrime H.gal H.om T hV0 hu0)
    have := e3_fd_atEveryPrime H.gal T'.toPre0AtEveryPrime hW
    exact (((H.om X A T' W hW).1 (w j) (hj j).1).1.unique (hj j).2.2 h2)
  rw [hg, hg', aeval_comp_eq_map_aeval φ hφ1]
  exact (hR m w (fun j => (hj j).1) k P hP).trans φ.map_eq_zero_iff.symm

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ls

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.W82.En
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem conjAction_inl_eq_mul_mul_inv_atEveryPrime (s v : X.F) : crossedConjAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) v = s * v * s⁻¹ := by
  simp [crossedConj_eq_atEveryPrime]

theorem mem_conjSubgroup_inl_iff_atEveryPrime (s v : X.F) (W : Subgroup X.F) :
    v ∈ crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W ↔ s⁻¹ * v * s ∈ W := by
  rw [mem_crossedConjSubgroup_atEveryPrime, ← map_inv, conjAction_inl_eq_mul_mul_inv_atEveryPrime, inv_inv]

theorem translate_inl_apply_atEveryPrime (s : X.F) (w : X.F → ℂ_[p]) (v : X.F) :
    e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) w v = w (s⁻¹ * v * s) := by
  rw [e3_tr_atEveryPrime, ← map_inv, conjAction_inl_eq_mul_mul_inv_atEveryPrime, inv_inv, galoisPart_inl₅_atEveryPrime, e3_chi_one, one_mul, e3_smul_one]

theorem form_translate_inl_mul_of_mem_atEveryPrime (T : Pre0AtEveryPrime A) {W : Subgroup X.F} {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₄AtEveryPrime A W) (s : X.F) {y : X.F}
    (hy : y ∈ W) : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) W = crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W ∧
      characterForm₂AtEveryPrime T (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) W) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) u) =
      characterForm₂AtEveryPrime T (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) u) := by
  have hc : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) W = crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W := by
    ext v
    rw [mem_conjSubgroup_inl_iff_atEveryPrime, mem_conjSubgroup_inl_iff_atEveryPrime, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y by group]
    constructor
    · intro h
      have := W.mul_mem (W.mul_mem hy h) (W.inv_mem hy)
      simpa [mul_assoc] using this
    · intro h
      exact W.mul_mem (W.mul_mem (W.inv_mem hy) h) hy
  refine ⟨hc, ?_⟩
  rw [hc]
  refine characterForm_congr_atEveryPrime T fun v hv => ?_
  replace hv : s⁻¹ * v * s ∈ W := (mem_conjSubgroup_inl_iff_atEveryPrime s v W).mp hv
  rw [translate_inl_apply_atEveryPrime, translate_inl_apply_atEveryPrime, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y⁻¹⁻¹ by group,
    S8.WK_apply_conj_atEveryPrime hu (W.inv_mem hy) hv]

theorem preservesFormRelations_mul₃_atEveryPrime (T : Pre0AtEveryPrime A) {W : Subgroup X.F} {s y : X.F} (h : preservesFormRelations₃AtEveryPrime T W s) (hy : y ∈ W) :
    preservesFormRelations₃AtEveryPrime T W (s * y) := by
  intro m w hw k P hP
  have : (fun j => characterForm₂AtEveryPrime T (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) W)
      (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (s * y) : GroupCrossedProductAtEveryPrime A) (w j))) = fun j => characterForm₂AtEveryPrime T
      (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) (w j)) :=
    funext fun j => (form_translate_inl_mul_of_mem_atEveryPrime T (hw j) s hy).2
  rw [this]
  exact h m w hw k P hP

theorem isClosed_preservesFormRelations₃_atEveryPrime (T : Pre0AtEveryPrime A) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) :
    IsClosed {s | preservesFormRelations₃AtEveryPrime T W s} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_)
  have h1 : (fun x => s⁻¹ * x) ⁻¹' (W : Set X.F) ∈ 𝓝 s :=
    (continuous_const_mul s⁻¹).continuousAt.preimage_mem_nhds (by
      show (W : Set X.F) ∈ 𝓝 (s⁻¹ * s)
      rw [inv_mul_cancel]; exact hW.mem_nhds W.one_mem)
  refine Filter.mem_of_superset h1 fun x hx hr => hs ?_
  have := preservesFormRelations_mul₃_atEveryPrime T hr (W.inv_mem hx)
  simpa using this

theorem preservesFormRelations_mono₃_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) {W W' : Subgroup X.F} (hW : IsOpen (W : Set X.F))
    (hW' : IsOpen (W' : Set X.F)) (hle : W' ≤ W) {s : X.F} (h : preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W' s) : preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W s := by
  intro m w hw k P hP
  have hc : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W' ≤ crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W :=
    fun v hv => by rw [mem_conjSubgroup_inl_iff_atEveryPrime] at hv ⊢; exact hle hv
  have e1 : (fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime W' (w j)) = fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime W (w j) :=
    funext fun j => (e3_res_atEveryPrime H.gal H.om T hW hW' hle (hw j)).2
  have e2 : (fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W')
      (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) (w j))) = fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime
      (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) W) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s : GroupCrossedProductAtEveryPrime A) (w j)) := funext fun j => by
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s) hW (hw j)
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s) hW' (e3_res_atEveryPrime H.gal H.om T hW hW' hle (hw j)).1
    exact (e3_res_atEveryPrime H.gal H.om T o1 o2 hc c1).2
  have h1 := h m w (fun j => (e3_res_atEveryPrime H.gal H.om T hW hW' hle (hw j)).1) k P hP
  rwa [e1, e2] at h1

theorem mem_D_of_preservesFormRelations₃_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hM : MxAtEveryPrime T.toPre0AtEveryPrime ⊤) {s : X.F}
    (h : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W s) : s ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := exists_towerAction_of_preservesFormRelations_atEveryPrime H T hT s fun N hN => ⟨N, hN, le_rfl, h N hN⟩
  exact hM s (Subgroup.mem_top s) ψ ((good_iff_towerAction_atEveryPrime H T _ ψ).mpr hψ)

theorem exists_eq_mul_of_preservesFormRelations₂_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hM : MxAtEveryPrime T.toPre0AtEveryPrime ⊤) {W0 : Subgroup X.F}
    (hW0 : IsOpen (W0 : Set X.F)) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W : Subgroup X.F,
      IsOpen (W : Set X.F) → W ≤ N → ∀ s, preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W s → ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w := by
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
    (fun i : ι => {s | preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime i.1 s}) (fun i => isClosed_preservesFormRelations₃_atEveryPrime T.toPre0AtEveryPrime i.2) (Set.disjoint_iff_inter_eq_empty.2 <| by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hs, h⟩
      exact hs ⟨s, mem_D_of_preservesFormRelations₃_atEveryPrime H T hT hM fun W hW => Set.mem_iInter.mp h ⟨W, hW⟩, 1, W0.one_mem, (mul_one s).symm⟩) (fun i j =>
      ⟨⟨i.1 ⊓ j.1, i.2.inter j.2⟩, fun s hs => preservesFormRelations_mono₃_atEveryPrime H T i.2 (i.2.inter j.2) inf_le_left hs,
        fun s hs => preservesFormRelations_mono₃_atEveryPrime H T j.2 (i.2.inter j.2) inf_le_right hs⟩)
  refine ⟨N, hN, fun W hW hWN s hs => ?_⟩
  by_contra hn
  have : s ∈ Qᶜ ∩ {s | preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime N s} := ⟨hn, preservesFormRelations_mono₃_atEveryPrime H T hN hW hWN hs⟩
  rw [hNe.inter_eq] at this
  exact this

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ls

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.W82.En
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem formRatio_restrict₂_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {u u' : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₄AtEveryPrime A V) (hu' : u' ∈ WeightOneHoms₄AtEveryPrime A V) :
    characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V' u u' = characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u' := by
  rw [characterFormRatio₂AtEveryPrime, characterFormRatio₂AtEveryPrime, (e3_res_atEveryPrime H.gal H.om T hV hV' hle hu).2, (e3_res_atEveryPrime H.gal H.om T hV hV' hle hu').2]

theorem points_agree_on_curve_up_to_a_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {W0 W : Subgroup X.F} (hW0 : IsOpen (W0 : Set X.F))
    (hW : IsOpen (W : Set X.F)) (hWW0 : W ≤ W0) {d y : X.F} (hd : d ∈ T.D) (hy : y ∈ W0)
    (hcV : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) W = W) {CC : Type} [Field CC] (io io' : T.KK →+* CC)
    (hQ : ∀ s, io (algebraMap (Qb p) T.KK s) = io' (algebraMap (Qb p) T.KK s))
    (hr : ∀ u ∈ WeightOneHoms₄AtEveryPrime A W, ∀ u' ∈ WeightOneHoms₄AtEveryPrime A W, io (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime W u u') =
      io' (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime W (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u)
        (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u'))) :
    ∀ z ∈ T.KY W0, io z = io' (T.a d z) := by
  let δ : T.E := ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := a_eq_act_inl₄_atEveryPrime T.toPre0AtEveryPrime hd
  let S : IntermediateField (Qb p) T.KK := (RingHom.eqLocusField io (io'.comp (T.act δ : T.KK →+* T.KK))).toIntermediateField
    fun s => by
      change io _ = io' (T.act δ _)
      rw [act_algebraMap_const_atEveryPrime T.toPre0AtEveryPrime δ (by simp [δ]) s]; exact hQ s
  have hS : T.KY W0 ≤ S := by
    rw [imageCurveField_eq_adjoin_atEveryPrime H.gal H.om T hW0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, hu, u', hu', rfl⟩
    change io _ = io' (T.act δ _)
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y)) hW0 hu
    obtain ⟨-, c1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y)) hW0 hu'
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y)) hW (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu).1
    have hc : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) W ≤ crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) W0 :=
      fun v hv => (mem_conjSubgroup_inl_iff_atEveryPrime _ v W0).mpr (hWW0 ((mem_conjSubgroup_inl_iff_atEveryPrime _ v W).mp hv))
    have k1 := formRatio_restrict₂_atEveryPrime H T o1 o2 hc c1 c1'
    rw [hcV] at k1
    have k3 : characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) W0)
        (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u') =
        characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d : GroupCrossedProductAtEveryPrime A) W0) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d : GroupCrossedProductAtEveryPrime A) u)
          (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d : GroupCrossedProductAtEveryPrime A) u') := by
      rw [characterFormRatio₂AtEveryPrime, characterFormRatio₂AtEveryPrime, (form_translate_inl_mul_of_mem_atEveryPrime T.toPre0AtEveryPrime hu d hy).2, (form_translate_inl_mul_of_mem_atEveryPrime T.toPre0AtEveryPrime hu' d hy).2]
    have k2 := (towerAction_act_atEveryPrime H T hT δ).2 W0 hW0 u hu u' hu'
    refine (congrArg io (formRatio_restrict₂_atEveryPrime H T hW0 hW hWW0 hu hu').symm).trans ?_
    rw [hr u (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu).1 u'
      (e3_res_atEveryPrime H.gal H.om T hW0 hW hWW0 hu').1, k1, k3]
    exact congrArg io' k2.symm
  intro z hz
  rw [hδ]
  exact hS hz

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ls

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.W82.En AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem om_conjugateTower_iff_atEveryPrime {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₃AtEveryPrime T T' f φ) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hn : ∀ v, f * v * f⁻¹ ∈ W ↔ v ∈ W) (w : X.F → ℂ_[p]) :
    (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A) w ∈ WeightOneHoms₄AtEveryPrime A W ↔ w ∈ WeightOneHoms₄AtEveryPrime A W) ∧
      ∀ γ, T'.IsDifferentialFormOf₂ W (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A) w) (φ γ) ↔ T.IsDifferentialFormOf₂ W w γ := by
  have h := hc.2.2.2.2 W W w (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A) w) hW fun v => ⟨hn v, by
    rw [translate_inl_apply_atEveryPrime]; congr 1; group⟩
  exact ⟨h.2.1, h.2.2⟩

theorem relation_stabiliser_action_one_atEveryPrime (h : InAtEveryPrime p) (H : enlargementHypotheses₂AtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V W0 N0 : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hW0 : IsOpen (W0 : Set X.F)) (hW0V : W0 ≤ V) (hMW0 : ∀ z ∈ T.M V, z ∈ T.KY W0)
    (hN0 : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → W ≤ N0 → ∀ s, preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime W s →
      ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w)
    (M : ModAtEveryPrime X) (hf : M.IsFull) (hWN : M.V ≤ N0) (hWW0 : M.V ≤ W0) (hnorm : ∀ v ∈ V, ∀ w ∈ M.V, v * w * v⁻¹ ∈ M.V)
    {T1 T2 : PreAtEveryPrime A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK} (hf1 : f1 ∈ V) (hf2 : f2 ∈ V)
    (hc1 : IsConjugateTower₃AtEveryPrime T T1 f1 φ1) (hc2 : IsConjugateTower₃AtEveryPrime T T2 f2 φ2) {n : ℕ} (G : GaussField₂ p n) (io1 : T1.KK →+* G.CC) (io2 : T2.KK →+* G.CC)
    (q1 q2 : G.De → X.F) (hP1 : IsPtAtEveryPrime T1.toPre0AtEveryPrime M.V G io1 q1) (hP2 : IsPtAtEveryPrime T2.toPre0AtEveryPrime M.V G io2 q2)
    (hE : G.hy (fun δ => M.ab (q1 δ)) = G.hy (fun δ => M.ab (q2 δ)))
    (hne : ∃ w ∈ WeightOneHoms₄AtEveryPrime A M.V, ∃ g, T1.IsDifferentialFormOf₂ M.V w g ∧ g ≠ 0) :
    ∃ d ∈ T.D ⊓ V, ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a)) := by
  have hW := M.ex.1
  obtain ⟨α, β, hα, hab⟩ := exists_common_factors_of_same_class_atEveryPrime h.h h.span h.finL M hf G T1 T2 io1 io2 q1 q2 hP1 hP2 hE
  have hn : ∀ {f}, f ∈ V → ∀ v, f * v * f⁻¹ ∈ M.V ↔ v ∈ M.V := fun {f} hf v => ⟨fun hv => by
    simpa [mul_assoc] using hnorm _ (V.inv_mem hf) _ hv, fun hv => hnorm f hf v hv⟩
  set t := f2⁻¹ * f1 with htdef
  have htV : t ∈ V := V.mul_mem (V.inv_mem hf2) hf1
  let io : T.KK →+* G.CC := io1.comp (φ1 : T.KK →+* T1.KK)
  let io' : T.KK →+* G.CC := io2.comp (φ2 : T.KK →+* T2.KK)
  have hio : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime G io := fun s => by
    change io1 (φ1 _) = _; rw [hc1.1]; exact hP1.1 s
  have hio' : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime G io' := fun s => by
    change io2 (φ2 _) = _; rw [hc2.1]; exact hP2.1 s
  have htr : ∀ u : X.F → ℂ_[p], e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u) =
      e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f1 : GroupCrossedProductAtEveryPrime A) u := fun u => by
    rw [← e3_tr_mul_atEveryPrime, ← map_mul, htdef, mul_inv_cancel_left]
  have hrel : ∀ u ∈ WeightOneHoms₄AtEveryPrime A M.V, e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u ∈ WeightOneHoms₄AtEveryPrime A M.V ∧
      io (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V u) * α = io' (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u)) * β := by
    intro u hu
    have k1 := om_conjugateTower_iff_atEveryPrime hc1 hW (hn hf1) u
    have k2 := om_conjugateTower_iff_atEveryPrime hc2 hW (hn hf2) (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u)
    rw [htr] at k2
    have hu' := k2.1.mp (k1.1.mpr hu)
    refine ⟨hu', hab _ _ _ (k1.1.mpr hu) ((k1.2 _).mpr (characterForm_spec_atEveryPrime H.gal H.om T hW hu)) ((k2.2 _).mpr
      (characterForm_spec_atEveryPrime H.gal H.om T hW hu'))⟩
  have hβ : β ≠ 0 := by
    obtain ⟨w, hw, g, hg, hg0⟩ := hne
    intro hb
    have k := hab w g _ hw hg (characterForm_spec_atEveryPrime H.gal H.om T2 hW hw)
    rw [hb, mul_zero] at k
    exact hg0 ((map_eq_zero io1).mp ((mul_eq_zero.mp k).resolve_right hα))
  have hcV : crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) M.V = M.V := by
    ext v; rw [mem_conjSubgroup_inl_iff_atEveryPrime]; simpa using hn (V.inv_mem htV) v
  have hR : preservesFormRelations₃AtEveryPrime T.toPre0AtEveryPrime M.V t := by
    intro m w hw k P hP
    rw [hcV]
    have key : α ^ k * io (MvPolynomial.aeval (fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (w j)) P) =
        β ^ k * io' (MvPolynomial.aeval (fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) (w j))) P) := by
      rw [embedding_aeval_eq_eval₂_atEveryPrime T.toPre0AtEveryPrime G io hio, embedding_aeval_eq_eval₂_atEveryPrime T.toPre0AtEveryPrime G io' hio', ← eval2_const_mul_of_isHomogeneous _ hP, ← eval2_const_mul_of_isHomogeneous _ hP]
      congr 1
      funext j
      rw [mul_comm α, mul_comm β]
      exact (hrel _ (hw j)).2
    constructor
    · intro h0
      rw [h0, map_zero, mul_zero] at key
      exact (map_eq_zero io').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hβ))
    · intro h0
      rw [h0, map_zero, mul_zero] at key
      exact (map_eq_zero io).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hα))
  obtain ⟨d, hd, y, hy, hty⟩ := hN0 M.V hW hWN t hR
  have hdV : d ∈ V := by
    have : d = t * y⁻¹ := by rw [hty, mul_inv_cancel_right]
    rw [this]; exact V.mul_mem htV (V.inv_mem (hW0V hy))
  have hr : ∀ u ∈ WeightOneHoms₄AtEveryPrime A M.V, ∀ u' ∈ WeightOneHoms₄AtEveryPrime A M.V, io (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime M.V u u') =
      io' (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u)
        (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * y) : GroupCrossedProductAtEveryPrime A) u')) := by
    intro u hu u' hu'
    rw [← hty, characterFormRatio₂AtEveryPrime, characterFormRatio₂AtEveryPrime, map_div₀, map_div₀]
    have a1 := (hrel u hu).2
    have a2 := (hrel u' hu').2
    by_cases hb : io (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V u') = 0
    · rw [hb, zero_mul] at a2
      have : io' (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u')) = 0 :=
        (mul_eq_zero.mp a2.symm).resolve_right hβ
      rw [hb, this, div_zero, div_zero]
    · have hb' : io' (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u')) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at a2; exact hb ((mul_eq_zero.mp a2).resolve_right hα)
      rw [div_eq_div_iff hb hb']
      apply mul_left_cancel₀ (mul_ne_zero hα hβ)
      linear_combination (β * io' (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u'))) * a1 -
        (io' (characterForm₂AtEveryPrime T.toPre0AtEveryPrime M.V (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl t : GroupCrossedProductAtEveryPrime A) u)) * β) * a2
  have hag := points_agree_on_curve_up_to_a_atEveryPrime H T hT hW0 hW hWW0 hd hy (by rw [← hty]; exact hcV) io io'
    (fun s => (hio s).trans (hio' s).symm) hr
  have : IsGalois (T.M V) T.KK := (h.h.gal X A T.toPre0AtEveryPrime V hV).2.1
  obtain ⟨σ, hσ⟩ := galois_exists_algEquiv_of_embeddings_agree₂ (F := T.M V) io io' fun a => by
    change io (a : T.KK) = io' (a : T.KK)
    rw [hag _ (hMW0 _ a.2)]
    congr 1
    exact (a.2 : ∀ d ∈ T.D ⊓ V, T.a d (a : T.KK) = a) d ⟨hd, hdV⟩
  obtain ⟨d2, ⟨hd2, hσd⟩, -⟩ := (h.h.gal X A T.toPre0AtEveryPrime V hV).2.2.1 σ
  refine ⟨d2, hd2, fun a => ?_⟩
  change io' a = io (T.a d2 a)
  rw [← hσ, hσd]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ls

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem eq_conj_of_zeros_differ_by_a_atEveryPrime (T : PreAtEveryPrime A) {T1 T2 : PreAtEveryPrime A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK}
    (hc1 : IsConjugateTower₃AtEveryPrime T T1 f1 φ1) (hc2 : IsConjugateTower₃AtEveryPrime T T2 f2 φ2) {CC : Type} [Field CC] (io1 : T1.KK →+* CC) (io2 : T2.KK →+* CC)
    {d : X.F} (hd : d ∈ T.D) (hio : ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a))) (σ : RingAut CC) (e1 : T1.E) (e2 : T2.E)
    (h1 : ∀ a, σ (io1 a) = io1 (T1.act e1 a)) (h2 : ∀ a, σ (io2 a) = io2 (T2.act e2 a)) :
    (e2 : GroupCrossedProductAtEveryPrime A) = (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (f2 * d⁻¹ * f1⁻¹) : GroupCrossedProductAtEveryPrime A) * (e1 : GroupCrossedProductAtEveryPrime A) *
      (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (f2 * d⁻¹ * f1⁻¹) : GroupCrossedProductAtEveryPrime A)⁻¹ := by
  have kk : ∀ (f : X.F) (x : GroupCrossedProductAtEveryPrime A), (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A) * ((CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A)⁻¹ * x *
      CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f) * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f : GroupCrossedProductAtEveryPrime A)⁻¹ = x := fun f x => by group
  have k1 := kk f1 e1
  have k2 := kk f2 e2
  let ε1 : T.E := ⟨_, (hc1.2.2.1 _).mp (k1 ▸ e1.2)⟩
  let ε2 : T.E := ⟨_, (hc2.2.2.1 _).mp (k2 ▸ e2.2)⟩
  have a1 : ∀ z, T1.act e1 (φ1 z) = φ1 (T.act ε1 z) := hc1.2.2.2.1 ε1 e1 k1.symm
  have a2 : ∀ z, T2.act e2 (φ2 z) = φ2 (T.act ε2 z) := hc2.2.2.2.1 ε2 e2 k2.symm
  let δ : T.E := ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := a_eq_act_inl₄_atEveryPrime T.toPre0AtEveryPrime hd
  have b1 : ∀ z, T.act ε1 (T.act δ z) = T.act δ (T.act ε2 z) := fun z => φ1.injective (io1.injective (by
    calc io1 (φ1 (T.act ε1 (T.act δ z))) = σ (io1 (φ1 (T.a d z))) := by rw [hδ, ← a1, h1]
    _ = σ (io2 (φ2 z)) := by rw [hio]
    _ = io1 (φ1 (T.a d (T.act ε2 z))) := by rw [h2, a2, hio]
    _ = io1 (φ1 (T.act δ (T.act ε2 z))) := by rw [hδ]))
  have b2 : ε1 * δ = δ * ε2 := T.faith (RingEquiv.ext fun z => by
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]; exact b1 z)
  have b3 := congrArg Subtype.val b2
  simp only [Subgroup.coe_mul] at b3
  have b4 : (↑ε2 : GroupCrossedProductAtEveryPrime A) = (↑δ : GroupCrossedProductAtEveryPrime A)⁻¹ * ↑ε1 * ↑δ := by
    calc (↑ε2 : GroupCrossedProductAtEveryPrime A) = (↑δ : GroupCrossedProductAtEveryPrime A)⁻¹ * ((↑δ : GroupCrossedProductAtEveryPrime A) * ↑ε2) := by group
    _ = _ := by rw [← b3]; group
  have b5 : (e2 : GroupCrossedProductAtEveryPrime A) = (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A) * ↑ε2 * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A)⁻¹ := by
    change _ = (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A) * ((CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A)⁻¹ * (e2 : GroupCrossedProductAtEveryPrime A) *
      CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2) * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f2 : GroupCrossedProductAtEveryPrime A)⁻¹
    group
  have b6 : (↑ε1 : GroupCrossedProductAtEveryPrime A) = (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f1 : GroupCrossedProductAtEveryPrime A)⁻¹ * (e1 : GroupCrossedProductAtEveryPrime A) * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f1 := rfl
  have b7 : (↑δ : GroupCrossedProductAtEveryPrime A) = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d := rfl
  rw [b5, b4, b6, b7]
  simp only [map_mul, map_inv]
  group

theorem left_inl_conj₂_atEveryPrime (m : X.F) (e1 : GroupCrossedProductAtEveryPrime A) (u : X.H0) (hu : ((e1.right : A.G1) : padicAbsGaloisGroup p) = ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl m * e1 * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl m)⁻¹ : GroupCrossedProductAtEveryPrime A).left = m * e1.left * (X.ρ u m)⁻¹ := by
  rw [← A.res u e1.right hu]
  simp [map_inv]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ls

end
