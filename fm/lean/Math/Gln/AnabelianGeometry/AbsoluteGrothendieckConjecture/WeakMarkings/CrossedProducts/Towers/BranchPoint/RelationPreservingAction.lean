import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.EnlargementRamification
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.SequenceTransport
import Gln.ForMathlib.Compatibility.Lemmas

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3 AbsoluteGrothendieck.WeakMarkings.U.W82.En
variable {X : Ctx p} {A : Arith X}

def preservesFormRelations (T : Pre0 A) (W : Subgroup X.F) (s : X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]), (∀ j, w j ∈ WeightOneHoms₃ A W) → ∀ (k : ℕ) (P : MvPolynomial (Fin m) (Qb p)),
    P.IsHomogeneous k → (MvPolynomial.aeval (fun j => formOfWeightFunction T W (w j)) P = 0 ↔
      MvPolynomial.aeval (fun j => formOfWeightFunction T (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W)
        (e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) (w j))) P = 0)

theorem exists_good_of_sameY_cofinal (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (f : CrossedProductGroup A) (T' : Pre A) (φ : T.KK ≃+* T'.KK)
    (hφs : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (galoisComponent f⁻¹ s))
    (hφOm : ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', CrossedProductTowers.CrossedProductGroup.inl v' = f⁻¹ * CrossedProductTowers.CrossedProductGroup.inl v * f⁻¹⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (f⁻¹).right * (((f⁻¹).right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₃ A V' ↔ w ∈ WeightOneHoms₃ A V) ∧ ∀ g, T'.IsFormOfHom₃ V' w' (φ g) ↔ T.IsFormOfHom₃ V w g)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.HasSameCurveAtLevel T'.toPre0 W) :
    ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 f ψ := by
  obtain ⟨θ, hθs, hθ⟩ := e3_theta H.gal H.om T T' hT hgood
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₃ A V,
      formOfWeightFunction T'.toPre0 V u = φ (formOfWeightFunction T.toPre0 (conjugateSubgroup₃ f V) (e3_tr f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem H.conj T f hV hu
    have h := hφOm (conjugateSubgroup₃ f V) V (e3_tr f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (conjugateSubgroup₃ f V) (e3_tr f u) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup, e3_tr_inv] at k)
    exact formOfWeightFunction_eq H.gal H.om T' hV hu ((h.2.2 _).2 (formOfWeightFunction_spec H.gal H.om T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (galoisComponent f⁻¹ (galoisComponent f s))
    rw [galoisComponent_inv₃]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', weightFormRatio, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

theorem galois_part_inl (s : X.F) : galoisComponent (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) = 1 := by simp [galoisComponent]

theorem exists_good_inl_of_preservesFormRelations (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (s : X.F)
    (h : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧
      preservesFormRelations T.toPre0 W s) : ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 (CrossedProductTowers.CrossedProductGroup.inl s) ψ := by
  set f : CrossedProductGroup A := CrossedProductTowers.CrossedProductGroup.inl s
  obtain ⟨T', φ, hφs, -, -, -, hφOm, -, -⟩ := H.conj X A T f⁻¹
  have hφ1 : ∀ c : Qb p, φ (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T'.KK c := fun c => by
    rw [hφs]
    have : ((f⁻¹.right : A.G1) : padicAbsGaloisGroup p) = 1 := by simp [f]
    rw [this]; rfl
  refine exists_good_of_sameY_cofinal H T hT f T' φ hφs hφOm fun N hN => ?_
  obtain ⟨W, hW, hWN, hR⟩ := h N hN
  refine ⟨W, hW, hWN, fun m w g g' hj k P hP => ?_⟩
  have hg : g = fun j => formOfWeightFunction T.toPre0 W (w j) :=
    funext fun j => (formOfWeightFunction_eq H.gal H.om T hW (hj j).1 (hj j).2.1).symm
  have hg' : g' = fun j => φ (formOfWeightFunction T.toPre0 (conjugateSubgroup₃ f W) (e3_tr f (w j))) := funext fun j => by
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem H.conj T f hW (hj j).1
    have h1 := hφOm (conjugateSubgroup₃ f W) W (e3_tr f (w j)) (w j) hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (conjugateSubgroup₃ f W) (e3_tr f (w j)) v v' hv
      rwa [conjugateSubgroup_inv_conjugateSubgroup, e3_tr_inv] at k)
    have h2 := (h1.2.2 _).2 (formOfWeightFunction_spec H.gal H.om T hV0 hu0)
    have := e3_fd H.gal T'.toPre0 hW
    exact (((H.om X A T' W hW).1 (w j) (hj j).1).1.unique (hj j).2.2 h2)
  rw [hg, hg', aeval_comp_eq_map_aeval φ hφ1]
  exact (hR m w (fun j => (hj j).1) k P hP).trans φ.map_eq_zero_iff.symm

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3 AbsoluteGrothendieck.WeakMarkings.U.W82.En
variable {X : Ctx p} {A : Arith X}

theorem conj_inl_eq_mul_mul_inv (s v : X.F) : conjOnKernel₂ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) v = s * v * s⁻¹ := by
  simp [conjOnKernel_eq₂]

theorem mem_conj_subgroup_inl_iff (s v : X.F) (W : Subgroup X.F) :
    v ∈ conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W ↔ s⁻¹ * v * s ∈ W := by
  rw [mem_conjugateSubgroup_iff₄, ← map_inv, conj_inl_eq_mul_mul_inv, inv_inv]

theorem transport_inl_apply (s : X.F) (w : X.F → ℂ_[p]) (v : X.F) :
    e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) w v = w (s⁻¹ * v * s) := by
  rw [e3_tr, ← map_inv, conj_inl_eq_mul_mul_inv, inv_inv, galois_part_inl, e3_chi_one, one_mul, e3_smul_one]

theorem form_transport_inl_mul_of_mem (T : Pre0 A) {W : Subgroup X.F} {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₃ A W) (s : X.F) {y : X.F}
    (hy : y ∈ W) : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) W = conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W ∧
      formOfWeightFunction T (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) W) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) u) =
      formOfWeightFunction T (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) u) := by
  have hc : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) W = conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W := by
    ext v
    rw [mem_conj_subgroup_inl_iff, mem_conj_subgroup_inl_iff, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y by group]
    constructor
    · intro h
      have := W.mul_mem (W.mul_mem hy h) (W.inv_mem hy)
      simpa [mul_assoc] using this
    · intro h
      exact W.mul_mem (W.mul_mem (W.inv_mem hy) h) hy
  refine ⟨hc, ?_⟩
  rw [hc]
  refine formOfWeightFunction_congr T fun v hv => ?_
  replace hv : s⁻¹ * v * s ∈ W := (mem_conj_subgroup_inl_iff s v W).mp hv
  rw [transport_inl_apply, transport_inl_apply, mul_inv_rev, show y⁻¹ * s⁻¹ * v * (s * y) = y⁻¹ * (s⁻¹ * v * s) * y⁻¹⁻¹ by group,
    S8.weight_one_conj hu (W.inv_mem hy) hv]

theorem preservesFormRelations_mul (T : Pre0 A) {W : Subgroup X.F} {s y : X.F} (h : preservesFormRelations T W s) (hy : y ∈ W) :
    preservesFormRelations T W (s * y) := by
  intro m w hw k P hP
  have : (fun j => formOfWeightFunction T (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) W)
      (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (s * y) : CrossedProductGroup A) (w j))) = fun j => formOfWeightFunction T
      (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) (w j)) :=
    funext fun j => (form_transport_inl_mul_of_mem T (hw j) s hy).2
  rw [this]
  exact h m w hw k P hP

theorem isClosed_preservesFormRelations (T : Pre0 A) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) :
    IsClosed {s | preservesFormRelations T W s} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_)
  have h1 : (fun x => s⁻¹ * x) ⁻¹' (W : Set X.F) ∈ 𝓝 s :=
    (continuous_const_mul s⁻¹).continuousAt.preimage_mem_nhds (by
      show (W : Set X.F) ∈ 𝓝 (s⁻¹ * s)
      rw [inv_mul_cancel]; exact hW.mem_nhds W.one_mem)
  refine Filter.mem_of_superset h1 fun x hx hr => hs ?_
  have := preservesFormRelations_mul T hr (W.inv_mem hx)
  simpa using this

theorem preservesFormRelations_mono (H : enlargementHypotheses X A) (T : Pre A) {W W' : Subgroup X.F} (hW : IsOpen (W : Set X.F))
    (hW' : IsOpen (W' : Set X.F)) (hle : W' ≤ W) {s : X.F} (h : preservesFormRelations T.toPre0 W' s) : preservesFormRelations T.toPre0 W s := by
  intro m w hw k P hP
  have hc : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W' ≤ conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W :=
    fun v hv => by rw [mem_conj_subgroup_inl_iff] at hv ⊢; exact hle hv
  have e1 : (fun j => formOfWeightFunction T.toPre0 W' (w j)) = fun j => formOfWeightFunction T.toPre0 W (w j) :=
    funext fun j => (e3_res H.gal H.om T hW hW' hle (hw j)).2
  have e2 : (fun j => formOfWeightFunction T.toPre0 (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W')
      (e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) (w j))) = fun j => formOfWeightFunction T.toPre0
      (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) W) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl s : CrossedProductGroup A) (w j)) := funext fun j => by
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.CrossedProductGroup.inl s) hW (hw j)
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.CrossedProductGroup.inl s) hW' (e3_res H.gal H.om T hW hW' hle (hw j)).1
    exact (e3_res H.gal H.om T o1 o2 hc c1).2
  have h1 := h m w (fun j => (e3_res H.gal H.om T hW hW' hle (hw j)).1) k P hP
  rwa [e1, e2] at h1

theorem mem_D_of_preservesFormRelations (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (hM : Mx T.toPre0 ⊤) {s : X.F}
    (h : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → preservesFormRelations T.toPre0 W s) : s ∈ T.D := by
  obtain ⟨ψ, hψ⟩ := exists_good_inl_of_preservesFormRelations H T hT s fun N hN => ⟨N, hN, le_rfl, h N hN⟩
  exact hM s (Subgroup.mem_top s) ψ ((branchPoint_good_iff_good H T _ ψ).mpr hψ)

theorem exists_eq_D_mul_of_preservesFormRelations (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) (hM : Mx T.toPre0 ⊤) {W0 : Subgroup X.F}
    (hW0 : IsOpen (W0 : Set X.F)) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W : Subgroup X.F,
      IsOpen (W : Set X.F) → W ≤ N → ∀ s, preservesFormRelations T.toPre0 W s → ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w := by
  set Q : Set X.F := {s | ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.mpr fun s ⟨d, hd, w, hw, hs⟩ => by
    have h1 : (fun x => d⁻¹ * x) ⁻¹' (W0 : Set X.F) ∈ 𝓝 s :=
      (continuous_const_mul d⁻¹).continuousAt.preimage_mem_nhds (by
        show (W0 : Set X.F) ∈ 𝓝 (d⁻¹ * s)
        rw [hs, inv_mul_cancel_left]; exact hW0.mem_nhds hw)
    exact Filter.mem_of_superset h1 fun x hx => ⟨d, hd, _, hx, by group⟩
  let ι := {W : Subgroup X.F // IsOpen (W : Set X.F)}
  have : Nonempty ι := ⟨⟨⊤, isOpen_univ⟩⟩
  obtain ⟨⟨N, hN⟩, hNe⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (hQ.isClosed_compl.isCompact)
    (fun i : ι => {s | preservesFormRelations T.toPre0 i.1 s}) (fun i => isClosed_preservesFormRelations T.toPre0 i.2) (by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hs, h⟩
      exact hs ⟨s, mem_D_of_preservesFormRelations H T hT hM fun W hW => Set.mem_iInter.mp h ⟨W, hW⟩, 1, W0.one_mem, (mul_one s).symm⟩) (fun i j =>
      ⟨⟨i.1 ⊓ j.1, i.2.inter j.2⟩, fun s hs => preservesFormRelations_mono H T i.2 (i.2.inter j.2) inf_le_left hs,
        fun s hs => preservesFormRelations_mono H T j.2 (i.2.inter j.2) inf_le_right hs⟩)
  refine ⟨N, hN, fun W hW hWN s hs => ?_⟩
  by_contra hn
  have : s ∈ Qᶜ ∩ {s | preservesFormRelations T.toPre0 N s} := ⟨hn, preservesFormRelations_mono H T hN hW hWN hs⟩
  rw [hNe] at this
  exact this

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3 AbsoluteGrothendieck.WeakMarkings.U.W82.En
variable {X : Ctx p} {A : Arith X}

theorem form_ratio_restrict (H : enlargementHypotheses X A) (T : Pre A) {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {u u' : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₃ A V) (hu' : u' ∈ WeightOneHoms₃ A V) :
    weightFormRatio T.toPre0 V' u u' = weightFormRatio T.toPre0 V u u' := by
  rw [weightFormRatio, weightFormRatio, (e3_res H.gal H.om T hV hV' hle hu).2, (e3_res H.gal H.om T hV hV' hle hu').2]

theorem eq_comp_a_on_curve_field (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {W0 W : Subgroup X.F} (hW0 : IsOpen (W0 : Set X.F))
    (hW : IsOpen (W : Set X.F)) (hWW0 : W ≤ W0) {d y : X.F} (hd : d ∈ T.D) (hy : y ∈ W0)
    (hcV : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) W = W) {CC : Type} [Field CC] (io io' : T.KK →+* CC)
    (hQ : ∀ s, io (algebraMap (Qb p) T.KK s) = io' (algebraMap (Qb p) T.KK s))
    (hr : ∀ u ∈ WeightOneHoms₃ A W, ∀ u' ∈ WeightOneHoms₃ A W, io (weightFormRatio T.toPre0 W u u') =
      io' (weightFormRatio T.toPre0 W (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u)
        (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u'))) :
    ∀ z ∈ T.KY W0, io z = io' (T.a d z) := by
  let δ : T.E := ⟨CrossedProductTowers.CrossedProductGroup.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := extendedAction_eq_act_of_mem_geomGroup T.toPre0 hd
  let S : IntermediateField (Qb p) T.KK := (RingHom.eqLocusField io (io'.comp (T.act δ : T.KK →+* T.KK))).toIntermediateField
    fun s => by
      change io _ = io' (T.act δ _)
      rw [act_algebraMap_of_right_eq_one T.toPre0 δ (by simp [δ]) s]; exact hQ s
  have hS : T.KY W0 ≤ S := by
    rw [curve_field_eq_adjoin_ratios H.gal H.om T hW0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, hu, u', hu', rfl⟩
    change io _ = io' (T.act δ _)
    obtain ⟨o1, c1⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.CrossedProductGroup.inl (d * y)) hW0 hu
    obtain ⟨-, c1'⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.CrossedProductGroup.inl (d * y)) hW0 hu'
    obtain ⟨o2, -⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.CrossedProductGroup.inl (d * y)) hW (e3_res H.gal H.om T hW0 hW hWW0 hu).1
    have hc : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) W ≤ conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) W0 :=
      fun v hv => (mem_conj_subgroup_inl_iff _ v W0).mpr (hWW0 ((mem_conj_subgroup_inl_iff _ v W).mp hv))
    have k1 := form_ratio_restrict H T o1 o2 hc c1 c1'
    rw [hcV] at k1
    have k3 : weightFormRatio T.toPre0 (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) W0)
        (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u') =
        weightFormRatio T.toPre0 (conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl d : CrossedProductGroup A) W0) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl d : CrossedProductGroup A) u)
          (e3_tr (CrossedProductTowers.CrossedProductGroup.inl d : CrossedProductGroup A) u') := by
      rw [weightFormRatio, weightFormRatio, (form_transport_inl_mul_of_mem T.toPre0 hu d hy).2, (form_transport_inl_mul_of_mem T.toPre0 hu' d hy).2]
    have k2 := (good_act₂ H T hT δ).2 W0 hW0 u hu u' hu'
    refine (congrArg io (form_ratio_restrict H T hW0 hW hWW0 hu hu').symm).trans ?_
    rw [hr u (e3_res H.gal H.om T hW0 hW hWW0 hu).1 u'
      (e3_res H.gal H.om T hW0 hW hWW0 hu').1, k1, k3]
    exact congrArg io' k2.symm
  intro z hz
  rw [hδ]
  exact hS hz

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3 AbsoluteGrothendieck.WeakMarkings.U.W82.En AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.S8
variable {X : Ctx p} {A : Arith X}

theorem om_transport_iff_conjugateTower {T T' : Pre A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower T T' f φ) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hn : ∀ v, f * v * f⁻¹ ∈ W ↔ v ∈ W) (w : X.F → ℂ_[p]) :
    (e3_tr (CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A) w ∈ WeightOneHoms₃ A W ↔ w ∈ WeightOneHoms₃ A W) ∧
      ∀ γ, T'.IsFormOfHom₃ W (e3_tr (CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A) w) (φ γ) ↔ T.IsFormOfHom₃ W w γ := by
  have h := hc.2.2.2.2 W W w (e3_tr (CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A) w) hW fun v => ⟨hn v, by
    rw [transport_inl_apply]; congr 1; group⟩
  exact ⟨h.2.1, h.2.2⟩

theorem exists_carry_points_of_same_class (h : In p) (H : enlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {V W0 N0 : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hW0 : IsOpen (W0 : Set X.F)) (hW0V : W0 ≤ V) (hMW0 : ∀ z ∈ T.M V, z ∈ T.KY W0)
    (hN0 : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → W ≤ N0 → ∀ s, preservesFormRelations T.toPre0 W s →
      ∃ d ∈ T.D, ∃ w ∈ W0, s = d * w)
    (M : Mod X) (hf : M.IsFull) (hWN : M.V ≤ N0) (hWW0 : M.V ≤ W0) (hnorm : ∀ v ∈ V, ∀ w ∈ M.V, v * w * v⁻¹ ∈ M.V)
    {T1 T2 : Pre A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK} (hf1 : f1 ∈ V) (hf2 : f2 ∈ V)
    (hc1 : IsConjugateTower T T1 f1 φ1) (hc2 : IsConjugateTower T T2 f2 φ2) {n : ℕ} (G : GaussField₂ p n) (io1 : T1.KK →+* G.CC) (io2 : T2.KK →+* G.CC)
    (q1 q2 : G.De → X.F) (hP1 : IsPt T1.toPre0 M.V G io1 q1) (hP2 : IsPt T2.toPre0 M.V G io2 q2)
    (hE : G.hy (fun δ => M.ab (q1 δ)) = G.hy (fun δ => M.ab (q2 δ)))
    (hne : ∃ w ∈ WeightOneHoms₃ A M.V, ∃ g, T1.IsFormOfHom₃ M.V w g ∧ g ≠ 0) :
    ∃ d ∈ T.D ⊓ V, ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a)) := by
  have hW := M.ex.1
  obtain ⟨α, β, hα, hab⟩ := exists_factors_pullback_of_same_class h.h h.span h.finL M hf G T1 T2 io1 io2 q1 q2 hP1 hP2 hE
  have hn : ∀ {f}, f ∈ V → ∀ v, f * v * f⁻¹ ∈ M.V ↔ v ∈ M.V := fun {f} hf v => ⟨fun hv => by
    simpa [mul_assoc] using hnorm _ (V.inv_mem hf) _ hv, fun hv => hnorm f hf v hv⟩
  set t := f2⁻¹ * f1 with htdef
  have htV : t ∈ V := V.mul_mem (V.inv_mem hf2) hf1
  let io : T.KK →+* G.CC := io1.comp (φ1 : T.KK →+* T1.KK)
  let io' : T.KK →+* G.CC := io2.comp (φ2 : T.KK →+* T2.KK)
  have hio : IsEmbeddingOverPadicClosure₃ T.toPre0 G io := fun s => by
    change io1 (φ1 _) = _; rw [hc1.1]; exact hP1.1 s
  have hio' : IsEmbeddingOverPadicClosure₃ T.toPre0 G io' := fun s => by
    change io2 (φ2 _) = _; rw [hc2.1]; exact hP2.1 s
  have htr : ∀ u : X.F → ℂ_[p], e3_tr (CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u) =
      e3_tr (CrossedProductTowers.CrossedProductGroup.inl f1 : CrossedProductGroup A) u := fun u => by
    rw [← e3_tr_mul, ← map_mul, htdef, mul_inv_cancel_left]
  have hrel : ∀ u ∈ WeightOneHoms₃ A M.V, e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u ∈ WeightOneHoms₃ A M.V ∧
      io (formOfWeightFunction T.toPre0 M.V u) * α = io' (formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u)) * β := by
    intro u hu
    have k1 := om_transport_iff_conjugateTower hc1 hW (hn hf1) u
    have k2 := om_transport_iff_conjugateTower hc2 hW (hn hf2) (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u)
    rw [htr] at k2
    have hu' := k2.1.mp (k1.1.mpr hu)
    refine ⟨hu', hab _ _ _ (k1.1.mpr hu) ((k1.2 _).mpr (formOfWeightFunction_spec H.gal H.om T hW hu)) ((k2.2 _).mpr
      (formOfWeightFunction_spec H.gal H.om T hW hu'))⟩
  have hβ : β ≠ 0 := by
    obtain ⟨w, hw, g, hg, hg0⟩ := hne
    intro hb
    have k := hab w g _ hw hg (formOfWeightFunction_spec H.gal H.om T2 hW hw)
    rw [hb, mul_zero] at k
    exact hg0 ((map_eq_zero io1).mp ((mul_eq_zero.mp k).resolve_right hα))
  have hcV : conjugateSubgroup₃ (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) M.V = M.V := by
    ext v; rw [mem_conj_subgroup_inl_iff]; simpa using hn (V.inv_mem htV) v
  have hR : preservesFormRelations T.toPre0 M.V t := by
    intro m w hw k P hP
    rw [hcV]
    have key : α ^ k * io (MvPolynomial.aeval (fun j => formOfWeightFunction T.toPre0 M.V (w j)) P) =
        β ^ k * io' (MvPolynomial.aeval (fun j => formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) (w j))) P) := by
      rw [embedding_aeval_eq_eval T.toPre0 G io hio, embedding_aeval_eq_eval T.toPre0 G io' hio', ← eval2_const_mul_of_isHomogeneous _ hP, ← eval2_const_mul_of_isHomogeneous _ hP]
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
  have hr : ∀ u ∈ WeightOneHoms₃ A M.V, ∀ u' ∈ WeightOneHoms₃ A M.V, io (weightFormRatio T.toPre0 M.V u u') =
      io' (weightFormRatio T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u)
        (e3_tr (CrossedProductTowers.CrossedProductGroup.inl (d * y) : CrossedProductGroup A) u')) := by
    intro u hu u' hu'
    rw [← hty, weightFormRatio, weightFormRatio, map_div₀, map_div₀]
    have a1 := (hrel u hu).2
    have a2 := (hrel u' hu').2
    by_cases hb : io (formOfWeightFunction T.toPre0 M.V u') = 0
    · rw [hb, zero_mul] at a2
      have : io' (formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u')) = 0 :=
        (mul_eq_zero.mp a2.symm).resolve_right hβ
      rw [hb, this, div_zero, div_zero]
    · have hb' : io' (formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u')) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at a2; exact hb ((mul_eq_zero.mp a2).resolve_right hα)
      rw [div_eq_div_iff hb hb']
      apply mul_left_cancel₀ (mul_ne_zero hα hβ)
      linear_combination (β * io' (formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u'))) * a1 -
        (io' (formOfWeightFunction T.toPre0 M.V (e3_tr (CrossedProductTowers.CrossedProductGroup.inl t : CrossedProductGroup A) u)) * β) * a2
  have hag := eq_comp_a_on_curve_field H T hT hW0 hW hWW0 hd hy (by rw [← hty]; exact hcV) io io'
    (fun s => (hio s).trans (hio' s).symm) hr
  have : IsGalois (T.M V) T.KK := (h.h.gal X A T.toPre0 V hV).2.1
  obtain ⟨σ, hσ⟩ := galois_exists_algEquiv_of_embeddings_agree₂ (F := T.M V) io io' fun a => by
    change io (a : T.KK) = io' (a : T.KK)
    rw [hag _ (hMW0 _ a.2)]
    congr 1
    exact (a.2 : ∀ d ∈ T.D ⊓ V, T.a d (a : T.KK) = a) d ⟨hd, hdV⟩
  obtain ⟨d2, ⟨hd2, hσd⟩, -⟩ := (h.h.gal X A T.toPre0 V hV).2.2.1 σ
  refine ⟨d2, hd2, fun a => ?_⟩
  change io' a = io (T.a d2 a)
  rw [← hσ, hσd]

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem eq_conj_inl_of_zeros_differ_by_a (T : Pre A) {T1 T2 : Pre A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK}
    (hc1 : IsConjugateTower T T1 f1 φ1) (hc2 : IsConjugateTower T T2 f2 φ2) {CC : Type} [Field CC] (io1 : T1.KK →+* CC) (io2 : T2.KK →+* CC)
    {d : X.F} (hd : d ∈ T.D) (hio : ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a))) (σ : RingAut CC) (e1 : T1.E) (e2 : T2.E)
    (h1 : ∀ a, σ (io1 a) = io1 (T1.act e1 a)) (h2 : ∀ a, σ (io2 a) = io2 (T2.act e2 a)) :
    (e2 : CrossedProductGroup A) = (CrossedProductTowers.CrossedProductGroup.inl (f2 * d⁻¹ * f1⁻¹) : CrossedProductGroup A) * (e1 : CrossedProductGroup A) *
      (CrossedProductTowers.CrossedProductGroup.inl (f2 * d⁻¹ * f1⁻¹) : CrossedProductGroup A)⁻¹ := by
  have kk : ∀ (f : X.F) (x : CrossedProductGroup A), (CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A) * ((CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A)⁻¹ * x *
      CrossedProductTowers.CrossedProductGroup.inl f) * (CrossedProductTowers.CrossedProductGroup.inl f : CrossedProductGroup A)⁻¹ = x := fun f x => by group
  have k1 := kk f1 e1
  have k2 := kk f2 e2
  let ε1 : T.E := ⟨_, (hc1.2.2.1 _).mp (k1 ▸ e1.2)⟩
  let ε2 : T.E := ⟨_, (hc2.2.2.1 _).mp (k2 ▸ e2.2)⟩
  have a1 : ∀ z, T1.act e1 (φ1 z) = φ1 (T.act ε1 z) := hc1.2.2.2.1 ε1 e1 k1.symm
  have a2 : ∀ z, T2.act e2 (φ2 z) = φ2 (T.act ε2 z) := hc2.2.2.2.1 ε2 e2 k2.symm
  let δ : T.E := ⟨CrossedProductTowers.CrossedProductGroup.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := extendedAction_eq_act_of_mem_geomGroup T.toPre0 hd
  have b1 : ∀ z, T.act ε1 (T.act δ z) = T.act δ (T.act ε2 z) := fun z => φ1.injective (io1.injective (by
    calc io1 (φ1 (T.act ε1 (T.act δ z))) = σ (io1 (φ1 (T.a d z))) := by rw [hδ, ← a1, h1]
    _ = σ (io2 (φ2 z)) := by rw [hio]
    _ = io1 (φ1 (T.a d (T.act ε2 z))) := by rw [h2, a2, hio]
    _ = io1 (φ1 (T.act δ (T.act ε2 z))) := by rw [hδ]))
  have b2 : ε1 * δ = δ * ε2 := T.faith (RingEquiv.ext fun z => by
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]; exact b1 z)
  have b3 := congrArg Subtype.val b2
  simp only [Subgroup.coe_mul] at b3
  have b4 : (↑ε2 : CrossedProductGroup A) = (↑δ : CrossedProductGroup A)⁻¹ * ↑ε1 * ↑δ := by
    calc (↑ε2 : CrossedProductGroup A) = (↑δ : CrossedProductGroup A)⁻¹ * ((↑δ : CrossedProductGroup A) * ↑ε2) := by group
    _ = _ := by rw [← b3]; group
  have b5 : (e2 : CrossedProductGroup A) = (CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A) * ↑ε2 * (CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A)⁻¹ := by
    change _ = (CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A) * ((CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A)⁻¹ * (e2 : CrossedProductGroup A) *
      CrossedProductTowers.CrossedProductGroup.inl f2) * (CrossedProductTowers.CrossedProductGroup.inl f2 : CrossedProductGroup A)⁻¹
    group
  have b6 : (↑ε1 : CrossedProductGroup A) = (CrossedProductTowers.CrossedProductGroup.inl f1 : CrossedProductGroup A)⁻¹ * (e1 : CrossedProductGroup A) * CrossedProductTowers.CrossedProductGroup.inl f1 := rfl
  have b7 : (↑δ : CrossedProductGroup A) = CrossedProductTowers.CrossedProductGroup.inl d := rfl
  rw [b5, b4, b6, b7]
  simp only [map_mul, map_inv]
  group

theorem left_inl_conj (m : X.F) (e1 : CrossedProductGroup A) (u : X.H0) (hu : ((e1.right : A.G1) : padicAbsGaloisGroup p) = ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    (CrossedProductTowers.CrossedProductGroup.inl m * e1 * (CrossedProductTowers.CrossedProductGroup.inl m)⁻¹ : CrossedProductGroup A).left = m * e1.left * (X.ρ u m)⁻¹ := by
  rw [← A.res u e1.right hu]
  simp [map_inv]

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Ls
end
