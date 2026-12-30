import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.ConjugateTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CoordinateChange

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}
variable {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A)

def placeToConjugateAtEveryPrime (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugateAtEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omSAtEveryPrime f c)
    rw [show algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) (omSAtEveryPrime f c) =
      (algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem mem_conjBarePretower_geomGroup_iff_atEveryPrime (d : X.F) : d ∈ (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).D ↔ (omKAtEveryPrime A f).symm d ∈ T.D := by
  show CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E
  rw [mem_conjActingGroup_iff_atEveryPrime, inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime]

theorem extendedAction_eq_act_of_inl_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem extendedAction_eq_self_of_inl_not_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_extendedAction_atEveryPrime (d : X.F) (z : T.KK) : (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := by
  by_cases h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f
  · have h' : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((omKAtEveryPrime A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime, ← mem_conjActingGroup_iff_atEveryPrime]; exact h
    have e1 : ((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm_atEveryPrime]
      exact inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime A f d
    exact (extendedAction_eq_act_of_inl_mem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (extendedAction_eq_act_of_inl_mem_atEveryPrime h' z).symm)
  · have h' : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((omKAtEveryPrime A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime, ← mem_conjActingGroup_iff_atEveryPrime]; exact h
    exact (extendedAction_eq_self_of_inl_not_mem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans (extendedAction_eq_self_of_inl_not_mem_atEveryPrime h' z).symm

theorem conjSubgroupAction_place_mem_orbit_atEveryPrime : ∃ S : Finset (Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) (e : omEAtEveryPrime T.toPre0AtEveryPrime f), (e : CrossedProductGroupAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omEAtEveryPrime T.toPre0AtEveryPrime f,
      (d : CrossedProductGroupAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugateAtEveryPrime T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he1]
  have k2 : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugateAtEveryPrime T f O) _ k1 k2 he3
  refine ⟨placeToConjugateAtEveryPrime T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply_atEveryPrime]; simp [hd1]
  · have e2 := conjSubgroupAction_iso_atEveryPrime T.toPre0AtEveryPrime f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A)

theorem conjSubgroup_eq_inl_conj_left_atEveryPrime (e : omEAtEveryPrime T.toPre0AtEveryPrime f) (he : (e : CrossedProductGroupAtEveryPrime A).right = 1) :
    (e : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (omKAtEveryPrime A f (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A).left) := by
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he]
  have k2 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A) =
      CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A).left :=
    CrossedProductTowers.CrossedProductGroupAtEveryPrime.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_kernelConjAut_atEveryPrime, ← k2, conjSubgroupEquiv_symm_atEveryPrime]
  group

theorem conjSubgroupAction_stabiliser_mem_cusp_group_atEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) : ∃ (c : Fin X.n) (t : X.F),
    ∀ e : omEAtEveryPrime T.toPre0AtEveryPrime f, (e : CrossedProductGroupAtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f e z ∈ O.1) →
      (e : CrossedProductGroupAtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfConjugateAtEveryPrime T f O)
  obtain ⟨e0, he0, he1, he2⟩ := A.marked c
  obtain ⟨t1, ht1⟩ := he2 f.right
  refine ⟨c, omKAtEveryPrime A f t * f.left * t1, fun e he hst => ?_⟩
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : CrossedProductGroupAtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he]
  have k2 := ht _ k1 hst
  rw [conjSubgroup_eq_inl_conj_left_atEveryPrime T f e he, CrossedProductTowers.CrossedProductGroupAtEveryPrime.left_inl]
  have k4 := continuous_hom_map_mem_procyclic_atEveryPrime (omKAtEveryPrime A f).toMonoidHom (continuous_kernelConjAut_atEveryPrime A f) _ _ k2
  have k5 : (omKAtEveryPrime A f).toMonoidHom (t * X.x c * t⁻¹) = (omKAtEveryPrime A f t * f.left * t1) *
      e0 (Multiplicative.ofAdd ((A.u f.right : ℤ_[p]ˣ) : ℤ_[p])) *
      (omKAtEveryPrime A f t * f.left * t1)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, kernelConjAut_apply_atEveryPrime, map_mul, map_inv, ht1]
    group
  rw [k5] at k4
  have k6 := continuous_hom_map_mem_procyclic_atEveryPrime (MulAut.conj (omKAtEveryPrime A f t * f.left * t1)).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _ (padicHom_mem_procyclic_apply_one_atEveryPrime e0 he0
      ((A.u f.right : ℤ_[p]ˣ) : ℤ_[p]))
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, he1] at k6
  exact mem_procyclic_trans₃_atEveryPrime _ _ _ k6 k4

def conjugatePretower₂AtEveryPrime : PreAtEveryPrime A where
  toPre0AtEveryPrime := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f
  ram := conjSubgroupAction_place_mem_orbit_atEveryPrime T f
  cusp := conjSubgroupAction_stabiliser_mem_cusp_group_atEveryPrime T f

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

def ConjugateCharacterRelAtEveryPrime (f : CrossedProductGroupAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omKAtEveryPrime A f v ∈ V' ↔ v ∈ V) ∧ w' (omKAtEveryPrime A f v) = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w v

theorem mem_weightOneHoms_of_conjugateCharacterRel₄_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) : w' ∈ WeightOneHoms₃AtEveryPrime A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omSAtEveryPrime f))
    refine ContinuousOn.congr (f := fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_kernelConjAut_symm_atEveryPrime A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · obtain ⟨W, hW, hW1⟩ := om_openSubgroupConj_atEveryPrime A f⁻¹ V hVo
    refine ⟨U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omKAtEveryPrime A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * (omSAtEveryPrime f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omSAtEveryPrime] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : (f⁻¹ * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inr u * f⁻¹⁻¹).left ∈ V := hW1 u hu.2
    have key0 : (omKAtEveryPrime A f).symm (A.ρ1 u v') =
        omKAtEveryPrime A (f⁻¹ * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inr u * f⁻¹⁻¹) ((omKAtEveryPrime A f).symm v') := by
      apply CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_injective (A := A)
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime, ← conj_inl_eq_inl_kernelConjAut_atEveryPrime, ← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime, CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_aut]
      group
    have hr : (f⁻¹ * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inr u * f⁻¹⁻¹).right = f.right⁻¹ * u * f.right := by simp
    have key : (omKAtEveryPrime A f).symm (A.ρ1 u v') = (f⁻¹ * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inr u * f⁻¹⁻¹).left *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omKAtEveryPrime A f).symm v') * ((f⁻¹ * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inr u * f⁻¹⁻¹).left)⁻¹ := by
      rw [key0, kernelConjAut_apply_atEveryPrime, hr]
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_conj_eq₃_atEveryPrime V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omSAtEveryPrime f)⁻¹ * u * omSAtEveryPrime f := by simp [omSAtEveryPrime]
      rw [e2, chi_inv_mul_mul_conj, show omSAtEveryPrime f * ((omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * omSAtEveryPrime f) = u * omSAtEveryPrime f by group]
      ring

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem conjConstantsAut_inv_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) : omSAtEveryPrime f⁻¹ = (omSAtEveryPrime f)⁻¹ := by simp [omSAtEveryPrime]

theorem conjAut_inv_apply_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) (x : X.F) : omKAtEveryPrime A f⁻¹ x = (omKAtEveryPrime A f).symm x := by
  apply CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_injective (A := A)
  rw [← conj_inl_eq_inl_kernelConjAut_atEveryPrime, inv_inv, inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime]

theorem conjugateCharacterRel_inv₅_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') :
    ConjugateCharacterRelAtEveryPrime A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omKAtEveryPrime A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [conjAut_inv_apply_atEveryPrime, conjConstantsAut_inv_atEveryPrime, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel₅_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omKAtEveryPrime A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omKAtEveryPrime A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConjAut_symm_atEveryPrime A f)

theorem mem_weightOneHoms_iff_of_conjugateCharacterRel₄_atEveryPrime (f : CrossedProductGroupAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ WeightOneHoms₃AtEveryPrime A V' ↔ w ∈ WeightOneHoms₃AtEveryPrime A V :=
  ⟨mem_weightOneHoms_of_conjugateCharacterRel₄_atEveryPrime A f⁻¹ V' V w' w (conjugateCharacterRel_inv₅_atEveryPrime A f V V' w w' hr) (isOpen_of_conjugateCharacterRel₅_atEveryPrime A f V V' w w' hr hV),
    mem_weightOneHoms_of_conjugateCharacterRel₄_atEveryPrime A f V V' w w' hr hV⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A)

theorem conjugatePretower_coordinate₂_atEveryPrime : ((conjugatePretower₂AtEveryPrime T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_conjAut_symm₂_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omKAtEveryPrime A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omKAtEveryPrime A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConjAut_symm_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omKAtEveryPrime A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omKAtEveryPrime A f v) :=
  ⟨hl.1.comp (continuous_kernelConjAut_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjugatePretower_extendedAction_atEveryPrime (d : X.F) (z : T.KK) : (conjugatePretower₂AtEveryPrime T f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := conjBarePretower_extendedAction_atEveryPrime T f d z

theorem isDifferential_conjugatePretower_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : T.IsFormOfHom₃ V w g) : (conjugatePretower₂AtEveryPrime T f).IsFormOfHom₃ V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • c i, fun v' => P ((omKAtEveryPrime A f).symm v'),
    fun i => isHom_comp_conjAut_symm₂_atEveryPrime f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretower₂AtEveryPrime T f).KK) (iF' := (conjugatePretower₂AtEveryPrime T f).iF) (iK' := (conjugatePretower₂AtEveryPrime T f).iK) hE hN (omSAtEveryPrime f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretower₂AtEveryPrime T f).x (conjugatePretower_coordinate₂_atEveryPrime T f).symm T.a (conjugatePretower₂AtEveryPrime T f).a (T.D ⊓ V) ((conjugatePretower₂AtEveryPrime T f).D ⊓ V') (omKAtEveryPrime A f).symm
      (fun d hd => ⟨(mem_conjBarePretower_geomGroup_iff_atEveryPrime T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_extendedAction_atEveryPrime T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem isDifferential_of_conjugatePretower_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : (conjugatePretower₂AtEveryPrime T f).IsFormOfHom₃ V' w' g) : T.IsFormOfHom₃ V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omSAtEveryPrime f)⁻¹ * (omSAtEveryPrime f)⁻¹ • c i, fun v => P (omKAtEveryPrime A f v),
    fun i => om_isHomComp_atEveryPrime f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretower₂AtEveryPrime T f).KK) (KK' := T.KK) (iF := (conjugatePretower₂AtEveryPrime T f).iF) (iK := (conjugatePretower₂AtEveryPrime T f).iK) hE hN (omSAtEveryPrime f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretower₂AtEveryPrime T f).x T.x (conjugatePretower_coordinate₂_atEveryPrime T f) (conjugatePretower₂AtEveryPrime T f).a T.a ((conjugatePretower₂AtEveryPrime T f).D ⊓ V') (T.D ⊓ V) (omKAtEveryPrime A f)
      (fun d hd => ⟨(mem_conjBarePretower_geomGroup_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_extendedAction_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugatePretower_tower₂_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A)
    (hT : T.Tower) : (conjugatePretower₂AtEveryPrime T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omKAtEveryPrime A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRelAtEveryPrime A f V V' w fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') :=
    fun w v => ⟨by
      show (omKAtEveryPrime A f).symm (omKAtEveryPrime A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm (omKAtEveryPrime A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel₅_atEveryPrime A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjugatePretower₂AtEveryPrime T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (mem_weightOneHoms_iff_of_conjugateCharacterRel₄_atEveryPrime A f V V' w _ (hr w) hV).2 hw, isDifferential_conjugatePretower_atEveryPrime T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omSAtEveryPrime f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjugate_tower_branch_property_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : CrossedProductGroupAtEveryPrime A) (hT : T.Br) : (conjugatePretower₂AtEveryPrime T f).Br := by
  obtain ⟨O, d, hd, h1, h2⟩ := hT
  refine ⟨placeToConjugateAtEveryPrime T f O, omKAtEveryPrime A f d, fun h => hd ((omKAtEveryPrime A f).injective (h.trans (map_one _).symm)),
    (mem_conjBarePretower_geomGroup_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact h1), fun z => (h2 z).trans ?_⟩
  exact iff_of_eq (congrArg (fun y => y ∈ O.1) ((conjugatePretower_extendedAction_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
    (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)

theorem conj_main_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatementAtEveryPrime p := by
  intro X A T f
  refine ⟨conjugatePretower₂AtEveryPrime T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjugatePretower₂AtEveryPrime T f).KK), fun s => ?_, (conjugatePretower_coordinate₂_atEveryPrime T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjugatePretower_tower₂_atEveryPrime hE hN T f, conjugate_tower_branch_property_atEveryPrime T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ _
    rw [mem_conjActingGroup_iff_atEveryPrime, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm_atEveryPrime T.toPre0AtEveryPrime f e'
    have h2 : f⁻¹ * (e' : CrossedProductGroupAtEveryPrime A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRelAtEveryPrime A f V V' w w' := fun v => hrel v (omKAtEveryPrime A f v) (conj_inl_eq_inl_kernelConjAut_atEveryPrime A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel₅_atEveryPrime A f V V' w w' hr hV, mem_weightOneHoms_iff_of_conjugateCharacterRel₄_atEveryPrime A f V V' w w' hr hV,
      fun g => ⟨isDifferential_of_conjugatePretower_atEveryPrime T f hE hN V V' w w' hr g, isDifferential_conjugatePretower_atEveryPrime T f hE hN V V' w w' hr g⟩⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem logFormPullback_sums_eq_at_embedding_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g g' : Fin m → T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g') :
    ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC), (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK),
      LinearIndependent (Qb p) g → ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∑ i, G.io (a i) * io (g i) = ∑ i, G.io (a' i) * io (g' i) := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, hEv⟩ := (hP X A T).1 V hV
  obtain ⟨h1, h2⟩ := (hP X A T).2 n G io hs hx
  obtain ⟨k, hk⟩ := (h2 L x0 F hL D hxL hD).1
  refine ⟨n, G, io, h1, mul_right_cancel₀ hk ?_⟩
  rw [← (H n G io q L x0 F hL D hs hx hxL hD hEv).2 k, ← (H' n G io q L x0 F hL D hs hx hxL hD hEv).2 k]

theorem logFormPullbackAt_function_unique₃_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {g g' : T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g])
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g']) : g = g' := by
  obtain ⟨n, G, io, -, h⟩ := logFormPullback_sums_eq_at_embedding_atEveryPrime hP T hV H H'
  exact io.injective (by simpa using h)

theorem logFormPullbackAt_coeff_unique₄_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g)
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g) : a = a' := by
  obtain ⟨n, G, io, h1, h⟩ := logFormPullback_sums_eq_at_embedding_atEveryPrime hP T hV H H'
  exact sub_eq_zero.1 (h1 m (a - a') g hg (by simp [sub_mul, Finset.sum_sub_distrib, h]))

theorem derivation_eq_zero_of_coordinate_eq_zero₃_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) (Dx δ : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1)
    (h0 : δ T.x = 0) (z : T.KK) : δ z = 0 := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, -⟩ := (hP X A T).1 ⊤ isOpen_univ
  have h2 := ((hP X A T).2 n G io hs hx).2
  obtain ⟨L', x1, F', hL', D', hLL, hB, hD', -⟩ := (h2 L x0 F hL D hxL hD).2.1 {z}
  obtain ⟨⟨k, hk⟩, -, -, hch⟩ := h2 L' x1 F' hL' D' (hLL hxL) hD'
  have hz := hB z (Finset.mem_singleton_self z)
  have e := (hch Dx h1 z hz k).symm.trans (hch (Dx + δ) (by simp [h1, h0]) z hz k)
  simpa using io.injective (mul_right_cancel₀ hk e)

theorem derivation_act_coordinate_ne_zero₃_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) (Dx : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1) (e : T.E) :
    Dx (T.act e T.x) ≠ 0 := by
  let φ : T.KK ≃+* T.KK := T.act e
  have hφ : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK ((omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A)).symm s)) = algebraMap (Qb p) T.KK s :=
    fun s => (T.semi e _).trans (congrArg _ ((omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A)).apply_symm_apply s))
  let l : T.KK →ₗ[Qb p] T.KK :=
    { toFun := fun z => φ (Dx (φ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun s z => by
        rw [Algebra.smul_def, map_mul, ← hφ s, φ.symm_apply_apply, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hφ, RingHom.id_apply, Algebra.smul_def] }
  let D' : Derivation (Qb p) T.KK T.KK := Derivation.mk' l fun a b => by simp [l]
  have h2 : D' (φ T.x) = 1 := by simp [D', l, h1]
  have h3 := derivation_eq_zero_of_coordinate_eq_zero₃_atEveryPrime hP T Dx (D' - D' T.x • Dx) h1 (by simp [h1]) (φ T.x)
  intro h
  have h4 : Dx (φ T.x) = 0 := h
  simp [h2, h4] at h3

theorem conjAut_symm_mem_geomGroup_iff_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (d : X.F) : (omKAtEveryPrime A e).symm d ∈ T.D ↔ d ∈ T.D := by
  show CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E ↔ CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E
  rw [← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime, T.E.mul_mem_cancel_right e.2, T.E.mul_mem_cancel_left (T.E.inv_mem e.2)]

theorem extendedAction_act_comm_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (d : X.F) (z : T.KK) :
    T.a d (T.act e z) = T.act e (T.a ((omKAtEveryPrime A e).symm d) z) := by
  by_cases h : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E
  · have h' : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((omKAtEveryPrime A e).symm d) ∈ T.E := (conjAut_symm_mem_geomGroup_iff_atEveryPrime T e d).2 h
    rw [extendedAction_eq_act_of_inl_mem_atEveryPrime h, extendedAction_eq_act_of_inl_mem_atEveryPrime h', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← inv_conj_inl_eq_inl_kernelConjAut_symm_atEveryPrime]; group
  · rw [extendedAction_eq_self_of_inl_not_mem_atEveryPrime h, extendedAction_eq_self_of_inl_not_mem_atEveryPrime fun h' => h ((conjAut_symm_mem_geomGroup_iff_atEveryPrime T e d).1 h')]

theorem om_logFormPullbackAt_E_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (T : Pre0AtEveryPrime A) (e : T.E) {V V' : Subgroup X.F}
    (hV : ∀ v ∈ V', (omKAtEveryPrime A e).symm v ∈ V) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → T.KK} (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) :
    LogFormPullbackAt p (T.act e T.x) T.a (T.D ⊓ V' : Subgroup X.F) (fun i => chi p (omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A)) * omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) • c i)
      (fun d => P ((omKAtEveryPrime A e).symm d)) (fun i => omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) • a i) fun i => T.act e (g i) :=
  logFormPullbackAt_semilinear_transport hE hN (omSAtEveryPrime (e : CrossedProductGroupAtEveryPrime A)) (T.act e) (T.semi e) T.x T.a T.a (T.D ⊓ V : Subgroup X.F)
    (T.D ⊓ V' : Subgroup X.F) (omKAtEveryPrime A e).symm
    (fun d hd => ⟨(conjAut_symm_mem_geomGroup_iff_atEveryPrime T e d).2 hd.1, hV d hd.2⟩) (extendedAction_act_comm_atEveryPrime T e) c P a g H

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM

end
