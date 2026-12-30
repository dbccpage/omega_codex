import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupLocal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenter
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenterBlowup
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLex
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSmoothCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

noncomputable abbrev monomialStepTriple (T : MarkedTriple.{u}) : MarkedTriple.{u} :=
  @MarkedTriple.mk T.base T.instField
    (blowup (centerIdeal T.ideal T.mult T.boundary))
    (blowup.proj (centerIdeal T.ideal T.mult T.boundary) ≫ T.structMap)
    (twist (T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)))
      ((centerIdeal T.ideal T.mult T.boundary).comap
        (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (transformedBoundary (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
      (centerIdeal T.ideal T.mult T.boundary) T.boundary)

private theorem foldr_mul_ofFn_eq_finset_prod {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem comap_prod_idealSheafData {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.comap_mul_res, ih, Fin.prod_univ_succ]

private theorem prod_comap_ι_transformedBoundary {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (transformedBoundary π Z L).length,
        (((transformedBoundary π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((strictTransform π Z (L.get i)).comap W.ι) ^ a i)
          * ((exceptionalIdeal π Z).comap W.ι) ^ d := by
  classical
  have hlen : (transformedBoundary π Z L).length = L.length + 1 := transformedBoundary_length π Z L
  have hg1 : ∀ j : Fin L.length,
      (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = strictTransform π Z (L.get j) := by
    intro j
    simp [transformedBoundary, List.get_eq_getElem, j.isLt]
  have hg2 : (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = exceptionalIdeal π Z := by
    simp [transformedBoundary, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (transformedBoundary π Z L).length =>
        (((transformedBoundary π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((transformedBoundary π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((strictTransform π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem isMonomialNear_transformedBoundary_of_controlled (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (hblow : IsBlowup π Z)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap))
    (hsnc : CoordinatesDef1 T.structMap Z T.boundary)
    (hZco : (↑Z.support : Set ↥T.scheme) ⊆ coSupport T.ideal T.mult)
    (hZsupp : (↑Z.support : Set ↥T.scheme) = ⋃₀ optimalComponents T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (hJ : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ coSupport J T.mult) :
    MonomialStep.IsMonomialNear (transformedBoundary π Z T.boundary) J x' := by
  classical
  have hmemcompl : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have hzc : π x' ∈ coSupport T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact hZco (by exact Scheme.IdealSheafData.mem_support_comap.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ orderAt J x' := (mem_coSupport_iff _ _ _).1 hx'
      have h2 : orderAt J x' ≤ orderAt (T.ideal.comap π) x' := by
        have hmul := add_orderAt_le_orderAt_mul ((Z.comap π) ^ T.mult) J x'
        rw [hJ] at hmul
        exact le_trans le_add_self hmul
      have h3 : orderAt (T.ideal.comap π) x' = orderAt T.ideal (π x') := by
        refine hGeom.orderAt_comap_off_exceptional T hT.valid _ π Z hblow x' ?_ T.ideal
        rw [exceptionalIdeal_eq]
        exact hxe
      exact (mem_coSupport_iff _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, hzU, a, hmon⟩ := hT.monomialNear (π x') hzc
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (strictTransform π Z (T.boundary.get i)).comap V.ι *
            (exceptionalIdeal π Z).comap V.ι ^ ε := by
    intro i
    exact hGeom.blowup_total_transform T hT.valid Z hsm hsnc
      _ π hblow (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose Vf ef hxV hef01 hefiff hefeq using hbt
  set e := ∑ i : Fin T.boundary.length, ef i * a i with hedef
  have hme : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have hzZ : π x' ∈ Z.support := Scheme.IdealSheafData.mem_support_comap.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ optimalComponents T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ optimalComponents T.ideal T.mult T.boundary := by
          rw [← hZsupp]; exact hzZ
        exact hmem
      have hCc : C ∈ components T.boundary (chosenIndices T.ideal T.mult T.boundary) :=
        optimalComponents_subset_components _ _ _ hC
      have hord : orderAlong T.ideal C
          = ((∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        orderAlong_eq_sum_of_monomial hGeom hT hCc hzC U hzU a hmon
      have hCmax : orderAlong T.ideal C = maxOrder T.ideal T.mult T.boundary :=
        ((mem_optimalComponents_iff T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ maxOrder T.ideal T.mult T.boundary := by
        have hne : minLevel T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            coSupport_eq_empty_of_minLevel_eq_zero hGeom hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact hzc
          exact this.elim
        exact (maxOrder_spec hGeom hT hne).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← hord, hCmax]; exact hmax
        exact_mod_cast hcast
      have hef1 : ∀ j ∈ chosenIndices T.ideal T.mult T.boundary, ef j = 1 := by
        intro j hj
        refine (hefiff j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [hZsupp] at hy1
        obtain ⟨C', hC', hyC'⟩ := hy1
        exact (subset_support_iff_mem_of_mem_components hGeom hT
          (optimalComponents_subset_components _ _ _ hC') j).2 hj hyC'
      calc T.mult ≤ ∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ chosenIndices T.ideal T.mult T.boundary, ef j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hef1 j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have hzZ : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.mem_support_comap.2 hc)
      have hef1 : ∀ i : Fin T.boundary.length, ef i = 1 := by
        intro i
        refine (hefiff i).2 ⟨Z.support.compl, (hmemcompl (π x')).2 hzZ, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (hmemcompl y).1 hy.2
        exact absurd hy.1 hy2
      have hordz : orderAt T.ideal (π x')
          = ((∑ j ∈ supportIndices T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        orderAt_eq_sum_supportIndices hGeom hT (π x') U hzU a hmon
      have h1 : (T.mult : ℕ∞) ≤ orderAt T.ideal (π x') := (mem_coSupport_iff _ _ _).1 hzc
      have hsum : T.mult ≤ ∑ j ∈ supportIndices T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ supportIndices T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← hordz]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ supportIndices T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hef1 j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((Vf i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (Vf i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with hWdef
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), hzU⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have hbi : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (strictTransform π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ ef i := by
    intro i
    have hle : W ≤ Vf i := fun y hy => Set.mem_iInter.1 hy.1 i
    have hcongr := congrArg (fun A => A.comap (X'.homOfLE hle)) (hefeq i)
    simpa [Scheme.IdealSheafData.comap_mul_res, Scheme.IdealSheafData.comap_pow,
      ← restrictIdeal_eq_comap_homOfLE_restrictIdeal, exceptionalIdeal_eq] using hcongr
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [foldr_mul_ofFn_eq_finset_prod] at hmon
  have hmonW : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [hmon]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := comap_prod_idealSheafData _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.comap_pow, hg]
  have hprod : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((strictTransform π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [hmonW]
    have hterm : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((strictTransform π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (ef i * a i)) := by
      intro i
      rw [hbi i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hcart : IsEffectiveCartier ((Z.comap π).comap W.ι) := by
    have h0 : IsEffectiveCartier (Z.comap π) := by
      have hc := isEffectiveCartier_exceptionalIdeal hblow
      rwa [exceptionalIdeal_eq] at hc
    exact h0.comap_of_isOpenImmersion W.ι
  have hcomapJ : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul_res, hJ]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((strictTransform π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((strictTransform π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hme]
  have hfinal : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((strictTransform π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine eq_of_isEffectiveCartier_pow_mul_eq_mul hcart T.mult ?_
    rw [hcomapJ, hrw, hprod]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [foldr_mul_ofFn_eq_finset_prod,
    prod_comap_ι_transformedBoundary π Z T.boundary W a (e - T.mult), exceptionalIdeal_eq]
  exact hfinal

theorem isLocallyMonomialTriple_monomialStepTriple (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    MonomialStep.IsLocallyMonomialTriple (monomialStepTriple T) := by
  refine ⟨?_, ?_⟩
  · have key := hGeom.level_valid T hT.valid
      (MarkedBlowupData.oneStep T.structMap T.ideal T.mult T.boundary
        (centerIdeal T.ideal T.mult T.boundary)
        (centerIdeal_smooth hGeom hT h) (monomial_lemma1 hGeom hT h)
        (support_centerIdeal_subset_coSupport hGeom hT h)
        (exists_controlledTransform_centerIdeal hGeom hT h)).toMarkedSeq 1
      (by rw [MarkedBlowupData.toMarkedSeq_length]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine isMonomialNear_transformedBoundary_of_controlled hGeom hT
      (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
      (centerIdeal T.ideal T.mult T.boundary)
      (blowup.isBlowup_proj _)
      (centerIdeal_smooth hGeom hT h)
      (monomial_lemma1 hGeom hT h)
      (support_centerIdeal_subset_coSupport hGeom hT h)
      (by
        rw [support_centerIdeal hGeom hT h, centerSet_eq_sUnion_optimalComponents])
      (twist (T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)))
        ((centerIdeal T.ideal T.mult T.boundary).comap
          (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) T.mult)
      (pow_mul_twist _ _ _ (exists_controlledTransform_centerIdeal hGeom hT h))
      x' hx'

private theorem schemeDim_obj_one_le_dim (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (d : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    schemeDim (d.obj 1) ≤ T.dim := by
  have key := hGeom.level_schemeDim_le T hT.valid d.toMarkedSeq 1
    (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hlen)
  rwa [MarkedBlowupData.toMarkedSeq_obj] at key

theorem schemeDim_monomialStepTriple_le (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    schemeDim (monomialStepTriple T).scheme ≤ T.dim :=
  schemeDim_obj_one_le_dim hGeom hT
    (MarkedBlowupData.oneStep T.structMap T.ideal T.mult T.boundary
      (centerIdeal T.ideal T.mult T.boundary)
      (centerIdeal_smooth hGeom hT h) (monomial_lemma1 hGeom hT h)
      (support_centerIdeal_subset_coSupport hGeom hT h)
      (exists_controlledTransform_centerIdeal hGeom hT h))
    (Nat.le_refl 1)

private theorem orderAt_eq_orderAt_off_exceptional (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : IsBlowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    orderAt I' x' = orderAt T.ideal (π x') := by
  have h1 : stalkIdeal (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((mem_support_iff_stalkIdeal_ne_top _ _).2 hc)
  have h2 : stalkIdeal (T.ideal.comap π) x' = stalkIdeal I' x' := by
    rw [← hI', stalkIdeal_mul, stalkIdeal_pow, h1, one_pow, one_mul]
  have h3 : orderAt I' x' = orderAt (T.ideal.comap π) x' :=
    orderAt_eq_of_stalkIdeal_eq h2.symm
  rw [h3]
  exact hGeom.orderAt_comap_off_exceptional T hT.valid _ π Z hπ x'
    (by rw [exceptionalIdeal_eq]; exact hx') T.ideal

private theorem get_transformedBoundary_oldIndex_eq {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (oldIndex π Z L j) = strictTransform π Z (L.get j) := by
  simp [transformedBoundary, List.get_eq_getElem, oldIndex_val, j.isLt]

private theorem get_transformedBoundary_newIndex_eq {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (newIndex π Z L) = Z.comap π := by
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformedBoundary_length π Z L
  have hg2 : (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = exceptionalIdeal π Z := by
    simp [transformedBoundary, List.get_eq_getElem]
  have hfin : newIndex π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [newIndex_val]
  rw [hfin, hg2, exceptionalIdeal_eq]

private theorem injective_oldIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (oldIndex π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (transformedBoundary π Z L).length => (z : ℕ)) hij
  simpa [oldIndex_val] using h

private theorem strictMono_oldIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (oldIndex π Z L) := by
  intro i j hij
  rw [Fin.lt_def, oldIndex_val, oldIndex_val]
  exact hij

private theorem sortedPositions_image_oldIndex_eq {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    MonomialStep.sortedPositions (Finset.image (oldIndex π Z L) S)
      = MonomialStep.sortedPositions S := by
  rw [MonomialStep.sortedPositions_image_of_strictMono (oldIndex π Z L)
    (strictMono_oldIndex π Z L) S]
  simp only [oldIndex_val]
  rfl

private theorem image_oldIndex_oldPart_eq {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) :
    Finset.image (oldIndex π Z L) (oldPart π Z L J') = J'.erase (newIndex π Z L) := by
  classical
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformedBoundary_length π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (mem_oldPart_iff π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((oldIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) = L.length := by
      rw [hc, newIndex_val]
    rw [oldIndex_val] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact hne (Fin.val_injective (by rw [hc, newIndex_val]))
    have hlt : (i : ℕ) < L.length := by omega
    have hid : oldIndex π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [oldIndex_val])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, hid⟩
    exact (mem_oldPart_iff π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [hid]; exact hmem)

private theorem sum_lt_mult_of_card_lt_minLevel (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hmon : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < minLevel T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have hxsupp : x ∈ (↑(interIdeal T.boundary S).support : Set ↥T.scheme) :=
    mem_support_interIdeal T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := exists_mem_components_of_mem_support_interIdeal T.boundary S x hxsupp
  have hord : orderAlong T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC hxC U hxU a hmon
  have hcand : IsCandidate T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [hord]; exact_mod_cast hc⟩
  have hone : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (minLevel_spec T.ideal T.mult T.boundary ⟨S.card, hone, S, C, hcand⟩).2.2
    S.card hone S C hcand
  omega

private theorem exists_mem_components_orderAlong_eq (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (hZ : Z = componentsIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)
      (optimalComponents T.ideal T.mult T.boundary)
      (isOpen_preimage_sUnion_optimalComponents hGeom hT))
    (hπ : IsBlowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (transformedBoundary π Z T.boundary).length))
    (hnew : newIndex π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ components (transformedBoundary π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ components T.boundary (oldPart π Z T.boundary J') ∧
        C ∉ optimalComponents T.ideal T.mult T.boundary ∧
        orderAlong I' C' = orderAlong T.ideal C := by
  classical
  have himg := (image_oldIndex_oldPart_eq π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst hZ
  obtain ⟨hoff, C, hC, hCnot, -, hgen⟩ :=
    hGeom.transformed_components T hT.valid (chosenIndices T.ideal T.mult T.boundary)
      (optimalComponents T.ideal T.mult T.boundary)
      (optimalComponents_subset_components _ _ _)
      (isOpen_preimage_sUnion_optimalComponents hGeom hT) X' π hπ
      (oldPart π _ T.boundary J') C' (by rw [himg]; exact hC')
      (irreducible_of_mem_components hC').genericPoint
      (isGenericPoint_genericPoint_of_mem_components hC')
  refine ⟨C, hC, hCnot, ?_⟩
  have hπgen : π (irreducible_of_mem_components hC').genericPoint
      = (irreducible_of_mem_components hC).genericPoint :=
    hgen _ (isGenericPoint_genericPoint_of_mem_components hC)
  rw [orderAlong_eq_orderAt_genericPoint I' hC', orderAlong_eq_orderAt_genericPoint T.ideal hC,
    ← hπgen]
  refine orderAt_eq_orderAt_off_exceptional hGeom hT π _ hπ I' hI' _ ?_
  rw [exceptionalIdeal_eq] at hoff
  exact hoff

private theorem minLevel_le_card_succ_of_mem_newIndex (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) (h : minLevel T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : IsBlowup π (centerIdeal T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((centerIdeal T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialStep.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (J' : Finset (Fin (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : newIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ components (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
      T.boundary) J')
    (hord : (T.mult : ℕ∞) ≤ orderAlong I' C') :
    minLevel T.ideal T.mult T.boundary
        ≤ (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card
          < minLevel T.ideal T.mult T.boundary →
        orderAlong I' C' < maxOrder T.ideal T.mult T.boundary) := by
  classical
  have hgenC' : IsGenericPoint (irreducible_of_mem_components hC').genericPoint C' :=
    isGenericPoint_genericPoint_of_mem_components hC'
  have hξmem : (irreducible_of_mem_components hC').genericPoint ∈ C' := by
    have h0 : (irreducible_of_mem_components hC').genericPoint ∈
        closure ({(irreducible_of_mem_components hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [hgenC'] at h0
  have hdiv : ∀ i : Fin (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (hGeom.components_subset_divisor_iff (blowupTriple T π q I') hT'.valid J' C' hC' i).2 hi
  have hξE : (irreducible_of_mem_components hC').genericPoint ∈
      ((centerIdeal T.ideal T.mult T.boundary).comap π).support := by
    have h1 := hdiv _ hnew
    rw [get_transformedBoundary_newIndex_eq] at h1
    exact h1 hξmem
  have hπξ : π (irreducible_of_mem_components hC').genericPoint ∈
      (centerIdeal T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.mem_support_comap.1 hξE
  have hπξset : π (irreducible_of_mem_components hC').genericPoint ∈
      (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hπξ
  rw [support_centerIdeal hGeom hT h, centerSet_eq_sUnion_optimalComponents] at hπξset
  obtain ⟨C₀, hC₀opt, hmem₀⟩ := hπξset
  have hcoS : π (irreducible_of_mem_components hC').genericPoint ∈ coSupport T.ideal T.mult :=
    support_centerIdeal_subset_coSupport hGeom hT h hπξ
  obtain ⟨U, hU, a, hmon⟩ := hT.monomialNear _ hcoS
  have hkey := orderAlong_transform_on_exceptional_general hGeom hT h π q hπ I' hI' hT' hnew hC'
    U hU a hmon hC₀opt hmem₀
  have hC₀comp : C₀ ∈ components T.boundary (chosenIndices T.ideal T.mult T.boundary) :=
    optimalComponents_subset_components _ _ _ hC₀opt
  have hordC₀ : orderAlong T.ideal C₀
      = ((∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC₀comp hmem₀ U hU a hmon
  have hmaxC₀ : orderAlong T.ideal C₀ = maxOrder T.ideal T.mult T.boundary :=
    ((mem_optimalComponents_iff _ _ _ C₀).1 hC₀opt).2
  rw [hordC₀] at hkey
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ oldPart π (centerIdeal T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ chosenIndices T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at hkey
  have hltop : orderAlong I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (S2 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← hkey]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + S2 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hltop)
  have hnm : n + T.mult = S1 + S2 := by
    have hc2 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + S2 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact hkey
    exact_mod_cast hc2
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact hord
    exact_mod_cast hc3
  by_cases hk : (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card
      < minLevel T.ideal T.mult T.boundary
  · have holdsub : ∀ j ∈ oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J',
        π (irreducible_of_mem_components hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := hdiv _ ((mem_oldPart_iff _ _ _ _ j).1 hj)
      rw [get_transformedBoundary_oldIndex_eq] at h1
      have h2 : (irreducible_of_mem_components hC').genericPoint ∈
          (strictTransform π (centerIdeal T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 hξmem
      have h3 : (irreducible_of_mem_components hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (totalTransform_le_strictTransform π _ _) h2
      exact Scheme.IdealSheafData.mem_support_comap.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact sum_lt_mult_of_card_lt_minLevel hGeom hT hU a hmon _ holdsub hk
    have hcardch : (chosenIndices T.ideal T.mult T.boundary).card
        = minLevel T.ideal T.mult T.boundary := card_chosenIndices hGeom hT h
    have hchsub : ∀ j ∈ chosenIndices T.ideal T.mult T.boundary,
        π (irreducible_of_mem_components hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (subset_support_iff_mem_of_mem_components hGeom hT hC₀comp j).2 hj hmem₀
    obtain ⟨j₀, hj₀ch, hj₀old⟩ : ∃ j₀ ∈ chosenIndices T.ideal T.mult T.boundary,
        j₀ ∉ oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : chosenIndices T.ideal T.mult T.boundary
          ⊆ oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have herase : (∑ j ∈ (chosenIndices T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine sum_lt_mult_of_card_lt_minLevel hGeom hT hU a hmon _
        (fun j hj => hchsub j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem hj₀ch
      omega
    have hsplit : (∑ j ∈ (chosenIndices T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = S2 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ hj₀ch
    have hSge : T.mult ≤ ∑ j ∈ insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert hj₀old, ← hS1]
      omega
    have hmemsupp : π (irreducible_of_mem_components hC').genericPoint ∈
        (↑(interIdeal T.boundary (insert j₀ (oldPart π
          (centerIdeal T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine mem_support_interIdeal T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact hchsub _ hj₀ch
      · exact holdsub _ hj2
    obtain ⟨C, hxC, hCcomp⟩ :=
      exists_mem_components_of_mem_support_interIdeal T.boundary _ _ hmemsupp
    have hordC : orderAlong T.ideal C
        = ((∑ j ∈ insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      orderAlong_eq_sum_of_monomial hGeom hT hCcomp hxC U hU a hmon
    have hcand : IsCandidate T.ideal T.mult T.boundary
        (insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, hCcomp, by rw [hordC]; exact_mod_cast hSge⟩
    have hone : 1 ≤ (insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have hminle := (minLevel_spec T.ideal T.mult T.boundary ⟨_, hone, _, _, hcand⟩).2.2
      _ hone _ _ hcand
    have hcardS : (insert j₀ (oldPart π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← hmaxC₀, hordC₀, ← hS2]
    have hlt : n < S2 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem minLevel_lt_or_maxOrder_lt_of_blowup (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) (h : minLevel T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hZp : centerIdeal T.ideal T.mult T.boundary =
      componentsIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)
        (optimalComponents T.ideal T.mult T.boundary)
        (isOpen_preimage_sUnion_optimalComponents hGeom hT))
    (hπ : IsBlowup π (centerIdeal T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((centerIdeal T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialStep.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (h' : minLevel I' T.mult
      (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    minLevel T.ideal T.mult T.boundary
        < minLevel I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ∨
      (minLevel T.ideal T.mult T.boundary
          = minLevel I' T.mult
            (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ∧
        (maxOrder I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
            < maxOrder T.ideal T.mult T.boundary ∨
          (maxOrder T.ideal T.mult T.boundary
              = maxOrder I' T.mult
                (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (MonomialStep.sortedPositions (chosenIndices T.ideal T.mult T.boundary))
              (MonomialStep.sortedPositions
                (chosenIndices I' T.mult
                  (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (transformedBoundary π
        (centerIdeal T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ components (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ orderAlong I' C' → 1 ≤ J'.card →
      minLevel T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem hordJ hone
    by_cases hnew : newIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := minLevel_le_card_succ_of_mem_newIndex hGeom hT h π q hπ I' hI' hT' J' hnew hmem
        hordJ
      have hcarde := Finset.card_erase_of_mem hnew
      have himg := image_oldIndex_oldPart_eq π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary J'
      have hcimg : (Finset.image (oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
            (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J')).card
          = (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
      rw [himg] at hcimg
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, hordeq⟩ :=
        exists_mem_components_orderAlong_eq hGeom hT π (centerIdeal T.ideal T.mult T.boundary)
          hZp hπ I' hI' J' hnew hmem
      have himg := (image_oldIndex_oldPart_eq π (centerIdeal T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have hcimg : (Finset.image (oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
            (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J')).card
          = (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
      rw [himg] at hcimg
      have hcand : IsCandidate T.ideal T.mult T.boundary
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J').card
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← hordeq]; exact hordJ⟩
      have hone' : 1 ≤ (oldPart π (centerIdeal T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (minLevel_spec T.ideal T.mult T.boundary ⟨_, hone', _, _, hcand⟩).2.2
        _ hone' _ _ hcand
      omega
  obtain ⟨J₁, C₁, hcand₁⟩ := exists_isCandidate_minLevel I' T.mult
    (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) h'
  have hsplit₁ : J₁.card = minLevel I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ components (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ orderAlong I' C₁ := hcand₁
  obtain ⟨hcard₁, hmem₁, hord₁⟩ := hsplit₁
  have hone₁ : 1 ≤ J₁.card := by
    rw [hcard₁]
    exact Nat.pos_of_ne_zero h'
  have hAle : minLevel T.ideal T.mult T.boundary
      ≤ minLevel I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) := by
    rw [← hcard₁]
    exact hA J₁ C₁ hmem₁ hord₁ hone₁
  rcases lt_or_eq_of_le hAle with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have hbest' : ∃ C : Set ↥X',
      IsCandidate I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
          (minLevel I' T.mult
            (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))
          (chosenIndices I' T.mult
            (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)) C ∧
        orderAlong I' C = maxOrder I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) :=
    (chosenIndices_optimal hGeom hT' h').1
  obtain ⟨C', hcand', hordC'⟩ := hbest'
  have hsplit' : (chosenIndices I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)).card
        = minLevel I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ components (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
        (chosenIndices I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ orderAlong I' C' := hcand'
  obtain ⟨hcardc', hmemc', hordc'⟩ := hsplit'
  by_cases hnew : newIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary ∈
      chosenIndices I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := minLevel_le_card_succ_of_mem_newIndex hGeom hT h π q hπ I' hI' hT' _ hnew hmemc'
      hordc'
    have hcarde := Finset.card_erase_of_mem hnew
    have himg := image_oldIndex_oldPart_eq π (centerIdeal T.ideal T.mult T.boundary) T.boundary
      (chosenIndices I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))
    have hcimg : (Finset.image (oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
    rw [himg] at hcimg
    have hmin' : minLevel I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (chosenIndices I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [hcardc']
      exact Nat.pos_of_ne_zero hmin'
    have hlt2 : (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
        (chosenIndices I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))).card
        < minLevel T.ideal T.mult T.boundary := by omega
    rw [← hordC']
    exact hx.2 hlt2
  · obtain ⟨C, hC, hCnot, hordeq⟩ :=
      exists_mem_components_orderAlong_eq hGeom hT π (centerIdeal T.ideal T.mult T.boundary)
        hZp hπ I' hI' _ hnew hmemc'
    have himgc := (image_oldIndex_oldPart_eq π (centerIdeal T.ideal T.mult T.boundary) T.boundary
      (chosenIndices I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have hcimg : (Finset.image (oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_oldIndex π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
    rw [himgc] at hcimg
    have hcardJ : (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
        (chosenIndices I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))).card
        = minLevel T.ideal T.mult T.boundary := by
      rw [← hcimg, hcardc']
      exact heq.symm
    have hmC : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
      rw [← hordeq]
      exact hordc'
    have hcandJ : IsCandidate T.ideal T.mult T.boundary
        (minLevel T.ideal T.mult T.boundary)
        (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
          (chosenIndices I' T.mult
            (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨hcardJ, hC, hmC⟩
    have hvle : maxOrder I' T.mult
        (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary)
        ≤ maxOrder T.ideal T.mult T.boundary := by
      rw [← hordC', hordeq]
      exact (maxOrder_spec hGeom hT h).2.1 _ _ hcandJ
    rcases lt_or_eq_of_le hvle with hv | hv
    · exact Or.inl hv
    refine Or.inr ⟨hv.symm, ?_⟩
    have hordC2 : orderAlong T.ideal C = maxOrder T.ideal T.mult T.boundary := by
      rw [← hordeq, hordC', hv]
    have hbestJ : IsBest T.ideal T.mult T.boundary
        (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
          (chosenIndices I' T.mult
            (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, hcandJ, hordC2⟩
    have hnotlex := (chosenIndices_optimal hGeom hT h).2 _ hbestJ
    have hsp : MonomialStep.sortedPositions (chosenIndices I' T.mult
          (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))
        = MonomialStep.sortedPositions
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← himgc]
      exact sortedPositions_image_oldIndex_eq π (centerIdeal T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (MonomialStep.sortedPositions (chosenIndices T.ideal T.mult T.boundary))
        (MonomialStep.sortedPositions
          (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))))
      with hlex | hlexeq | hlex
    · rw [hsp]
      exact hlex
    · exfalso
      have hJeq : oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
            (chosenIndices I' T.mult
              (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary) T.boundary))
          = chosenIndices T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialStep.sortedPositions
              (oldPart π (centerIdeal T.ideal T.mult T.boundary) T.boundary
                (chosenIndices I' T.mult
                  (transformedBoundary π (centerIdeal T.ideal T.mult T.boundary)
                    T.boundary))) := (MonomialStep.mem_sortedPositions _ _).2 ⟨j, hj, rfl⟩
          rw [← hlexeq] at h1
          obtain ⟨j2, hj2, hvv⟩ := (MonomialStep.mem_sortedPositions _ _).1 h1
          have hje : j2 = j := Fin.val_injective hvv
          rwa [hje] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialStep.sortedPositions
              (chosenIndices T.ideal T.mult T.boundary) :=
            (MonomialStep.mem_sortedPositions _ _).2 ⟨j, hj, rfl⟩
          rw [hlexeq] at h1
          obtain ⟨j2, hj2, hvv⟩ := (MonomialStep.mem_sortedPositions _ _).1 h1
          have hje : j2 = j := Fin.val_injective hvv
          rwa [hje] at hj2
      apply hCnot
      refine (mem_optimalComponents_iff _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, hordC2⟩
      · exact card_chosenIndices hGeom hT h
      · rw [← hJeq]
        exact hC
      · exact hmC
    · exact absurd hlex hnotlex

theorem minLevel_monomialStepTriple_eq_zero_or_key_lt (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
        (monomialStepTriple T).boundary = 0 ∨
      MonomialStep.Key.Lt (MonomialStep.key T.ideal T.mult T.boundary)
        (MonomialStep.key (monomialStepTriple T).ideal (monomialStepTriple T).mult
          (monomialStepTriple T).boundary) := by
  classical
  by_cases h' : minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
      (monomialStepTriple T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : MonomialStep.IsLocallyMonomialTriple
      (blowupTriple T (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
        (blowup.proj (centerIdeal T.ideal T.mult T.boundary) ≫ T.structMap)
        (twist (T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)))
          ((centerIdeal T.ideal T.mult T.boundary).comap
            (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) T.mult)) :=
    isLocallyMonomialTriple_monomialStepTriple hGeom hT h
  have hI' : ((centerIdeal T.ideal T.mult T.boundary).comap
        (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) ^ T.mult *
      twist (T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)))
        ((centerIdeal T.ideal T.mult T.boundary).comap
          (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)) :=
    pow_mul_twist _ _ _ (exists_controlledTransform_centerIdeal hGeom hT h)
  exact minLevel_lt_or_maxOrder_lt_of_blowup hGeom hT h
    (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
    (blowup.proj (centerIdeal T.ideal T.mult T.boundary) ≫ T.structMap)
    (centerIdeal_eq_componentsIdeal hGeom hT h) (blowup.isBlowup_proj _) _ hI' hT' h'

noncomputable def monomialMaxCandidates (T : MarkedTriple.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary) p.1 p.2 ∧
        orderAlong T.ideal p.2 = maxOrder T.ideal T.mult T.boundary}.ncard

noncomputable def monomialInvariant (D : ℕ) (T : MarkedTriple.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - minLevel T.ideal T.mult T.boundary,
    toLex ((maxOrder T.ideal T.mult T.boundary).toNat, monomialMaxCandidates T))

private theorem toNat_lt_toNat_of_lt {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem monomialInvariant_lt_of_lt_lex {D : ℕ} {T1 T2 : MarkedTriple.{u}}
    (hstep :
      D - minLevel T1.ideal T1.mult T1.boundary
          < D - minLevel T2.ideal T2.mult T2.boundary ∨
        (D - minLevel T1.ideal T1.mult T1.boundary
            = D - minLevel T2.ideal T2.mult T2.boundary ∧
          ((maxOrder T1.ideal T1.mult T1.boundary).toNat
              < (maxOrder T2.ideal T2.mult T2.boundary).toNat ∨
            ((maxOrder T1.ideal T1.mult T1.boundary).toNat
                = (maxOrder T2.ideal T2.mult T2.boundary).toNat ∧
              monomialMaxCandidates T1 < monomialMaxCandidates T2)))) :
    monomialInvariant D T1 < monomialInvariant D T2 := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen hstep

theorem monomialInvariant_lt (hGeom : MonomialGeomInputs.{u}) {D : ℕ} {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0)
    (hD : schemeDim T.scheme ≤ D)
    (h' : minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
      (monomialStepTriple T).boundary ≠ 0) :
    monomialInvariant D (monomialStepTriple T) < monomialInvariant D T := by
  classical
  have hTstep : MonomialStep.IsLocallyMonomialTriple (monomialStepTriple T) :=
    isLocallyMonomialTriple_monomialStepTriple hGeom hT h
  have hkey0 := (minLevel_monomialStepTriple_eq_zero_or_key_lt hGeom hT h).resolve_left h'
  have hkeyU :
      minLevel T.ideal T.mult T.boundary
          < minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
              (monomialStepTriple T).boundary ∨
        (minLevel T.ideal T.mult T.boundary
            = minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
                (monomialStepTriple T).boundary ∧
          (maxOrder (monomialStepTriple T).ideal (monomialStepTriple T).mult
                (monomialStepTriple T).boundary
              < maxOrder T.ideal T.mult T.boundary ∨
            (maxOrder T.ideal T.mult T.boundary
                = maxOrder (monomialStepTriple T).ideal (monomialStepTriple T).mult
                    (monomialStepTriple T).boundary ∧
              List.Lex (· < ·)
                (MonomialStep.sortedPositions (chosenIndices T.ideal T.mult T.boundary))
                (MonomialStep.sortedPositions
                  (chosenIndices (monomialStepTriple T).ideal (monomialStepTriple T).mult
                    (monomialStepTriple T).boundary))))) := hkey0
  refine monomialInvariant_lt_of_lt_lex ?_
  rcases hkeyU with hrank | ⟨hrank, hrest⟩
  · left
    obtain ⟨J, C, hcand⟩ :=
      exists_isCandidate_minLevel (monomialStepTriple T).ideal (monomialStepTriple T).mult
        (monomialStepTriple T).boundary h'
    unfold IsCandidate at hcand
    obtain ⟨hcard, hCmem, -⟩ := hcand
    have hlt : J.card < schemeDim (monomialStepTriple T).scheme :=
      hGeom.card_lt_dim (monomialStepTriple T) hTstep.valid J ⟨C, hCmem⟩
    have hdim : schemeDim (monomialStepTriple T).scheme ≤ D :=
      le_trans (schemeDim_monomialStepTriple_le hGeom hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases hrest with hval | ⟨hval, hpos⟩
    · left
      exact toNat_lt_toNat_of_lt hval (maxOrder_spec hGeom hT h).2.2.2.ne
    · right
      refine ⟨by rw [hval], ?_⟩
      exact maxCandidatePairs_ncard_lt_of_blowup hGeom hT h
        (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
        (blowup.proj (centerIdeal T.ideal T.mult T.boundary) ≫ T.structMap)
        (blowup.isBlowup_proj _)
        (twist (T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)))
          ((centerIdeal T.ideal T.mult T.boundary).comap
            (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) T.mult)
        (pow_mul_twist _ _ _ (exists_controlledTransform_centerIdeal hGeom hT h))
        hTstep h' hrank.symm hval.symm

private theorem exists_flat_blowup_of_flat {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (hZ : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap g) L) L')
    (hdiv : ∃ J : (blowup Z).IdealSheafData,
      (Z.comap (blowup.proj Z)) ^ m * J = I.comap (blowup.proj Z))
    (hdiv' : ∃ J : (blowup Z').IdealSheafData,
      (Z'.comap (blowup.proj Z')) ^ m * J = (I.comap g).comap (blowup.proj Z'))
    (hBC : IsBlowup (CategoryTheory.Limits.pullback.snd (blowup.proj Z) g) (Z.comap g)) :
    ∃ φ : blowup Z' ⟶ blowup Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ blowup.proj Z = blowup.proj Z' ≫ g ∧
        twist ((I.comap g).comap (blowup.proj Z')) (Z'.comap (blowup.proj Z')) m =
            (twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m).comap φ ∧
          MarkedTriple.BoundaryEquiv
            (List.map (fun D => D.comap φ) (transformedBoundary (blowup.proj Z) Z L))
            (transformedBoundary (blowup.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (blowup Z) :=
    isNoetherian_of_isBlowup (blowup.isBlowup_proj Z)
  have : AlgebraicGeometry.IsNoetherian (blowup Z') :=
    isNoetherian_of_isBlowup (blowup.isBlowup_proj Z')
  have hblow' : IsBlowup (blowup.proj Z') (Z.comap g) := by
    rw [← hZ]
    exact blowup.isBlowup_proj Z'
  obtain ⟨e, hsnd⟩ := hblow'.exists_iso hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : blowup Z' ⟶ blowup Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (blowup.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ blowup.proj Z = blowup.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (blowup.proj Z') (blowup.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (blowup.proj Z)).comap φ = Z'.comap (blowup.proj Z') := by
    have h1 : (Z.comap (blowup.proj Z)).comap φ = (Z.comap g).comap (blowup.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← hZ]
  have hI : (I.comap (blowup.proj Z)).comap φ = (I.comap g).comap (blowup.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (blowup.proj Z)) ^ m *
        twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m = I.comap (blowup.proj Z) :=
      pow_mul_twist _ _ _ hdiv
    have hc2 : (Z'.comap (blowup.proj Z')) ^ m *
        twist ((I.comap g).comap (blowup.proj Z')) (Z'.comap (blowup.proj Z')) m =
          (I.comap g).comap (blowup.proj Z') := pow_mul_twist _ _ _ hdiv'
    have hc3 : (Z'.comap (blowup.proj Z')) ^ m *
        (twist (I.comap (blowup.proj Z)) (Z.comap (blowup.proj Z)) m).comap φ =
          (I.comap g).comap (blowup.proj Z') := by
      have h4 := congrArg (fun J : (blowup Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.comap_mul_res, Scheme.IdealSheafData.comap_pow, hF, hI]
        using h4
    exact (((blowup.isBlowup_proj Z').isEffectiveCartier_comap).pow m).eq_of_mul_eq_mul
      (hc2.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (strictTransform (blowup.proj Z) Z D).comap φ =
        strictTransform (blowup.proj Z') Z' (D.comap g) := by
      intro D
      have hD := comap_strictTransform_of_flat_of_isLocallyNoetherian (blowup.proj Z) g
        (blowup.proj Z') φ hsq Z D (blowup.isBlowup_proj Z)
      rw [← hZ] at hD
      exact hD
    have hexc : (exceptionalIdeal (blowup.proj Z) Z).comap φ =
        exceptionalIdeal (blowup.proj Z') Z' := by
      rw [exceptionalIdeal_eq, exceptionalIdeal_eq]
      exact hF
    have htop : strictTransform (blowup.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := totalTransform_le_strictTransform (blowup.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have hmap : List.map (fun D => D.comap φ) (List.map (strictTransform (blowup.proj Z) Z) L) =
        List.map (strictTransform (blowup.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [transformedBoundary, List.map_append, List.map_cons, List.map_nil, hmap, hexc]
    exact MonomialStep.boundaryEquiv_append
      (MarkedTriple.BoundaryEquiv.map (strictTransform (blowup.proj Z') Z') htop hL)
      (MonomialStep.boundaryEquiv_refl _)

theorem monomialStepTriple_flat_pullbackGen (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.pullbackGen Y k' q g).scheme.IdealSheafData}
    (hE' : MarkedTriple.BoundaryEquiv (T.pullbackGen Y k' q g).boundary E')
    (hT' : MonomialStep.IsLocallyMonomialTriple ((T.pullbackGen Y k' q g).withBoundary E'))
    (h' : minLevel ((T.pullbackGen Y k' q g).withBoundary E').ideal
        ((T.pullbackGen Y k' q g).withBoundary E').mult
        ((T.pullbackGen Y k' q g).withBoundary E').boundary ≠ 0)
    (hpkg : MonomialStep.TransportPackage T Y k' q g)
    (hminEq : minLevel (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = minLevel T.ideal T.mult T.boundary)
    (hmaxEq : maxOrder (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary = maxOrder T.ideal T.mult T.boundary)
    (hchosen : chosenIndices (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
        (T.pullbackGen Y k' q g).boundary =
      Finset.image (MonomialStep.genIndex T Y k' q g)
        (chosenIndices T.ideal T.mult T.boundary)) :
    ∃ g' : (monomialStepTriple ((T.pullbackGen Y k' q g).withBoundary E')).scheme ⟶
        (monomialStepTriple T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ blowup.proj (centerIdeal T.ideal T.mult T.boundary) =
            blowup.proj (centerIdeal ((T.pullbackGen Y k' q g).withBoundary E').ideal
              ((T.pullbackGen Y k' q g).withBoundary E').mult
              ((T.pullbackGen Y k' q g).withBoundary E').boundary) ≫ g ∧
          (monomialStepTriple ((T.pullbackGen Y k' q g).withBoundary E')).ideal =
              (monomialStepTriple T).ideal.comap g' ∧
            MarkedTriple.BoundaryEquiv
              ((monomialStepTriple T).pullbackGen
                  (monomialStepTriple ((T.pullbackGen Y k' q g).withBoundary E')).scheme k'
                  (monomialStepTriple ((T.pullbackGen Y k' q g).withBoundary E')).structMap
                  g').boundary
              (monomialStepTriple ((T.pullbackGen Y k' q g).withBoundary E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.isNoetherian
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.isNoetherian
  have hTp : MonomialStep.IsLocallyMonomialTriple (T.pullbackGen Y k' q g) :=
    MonomialStep.isLocallyMonomialTriple_withBoundary hGeom
      ((T.pullbackGen Y k' q g).withBoundary E') hT' (T.pullbackGen Y k' q g).boundary hE'.symm
  have descentField1 : centerIdeal (T.pullbackGen Y k' q g).ideal (T.pullbackGen Y k' q g).mult
      (T.pullbackGen Y k' q g).boundary = (centerIdeal T.ideal T.mult T.boundary).comap g :=
    MonomialStep.centerIdeal_pullbackGen_eq_comap hGeom T Y k' q g hT hTp hpkg hminEq hmaxEq
      hchosen
  have hZ : centerIdeal ((T.pullbackGen Y k' q g).withBoundary E').ideal
      ((T.pullbackGen Y k' q g).withBoundary E').mult
      ((T.pullbackGen Y k' q g).withBoundary E').boundary =
      (centerIdeal T.ideal T.mult T.boundary).comap g :=
    ((MonomialStep.centerIdeal_eq_of_boundaryEquiv (T.pullbackGen Y k' q g).ideal
      (T.pullbackGen Y k' q g).mult hE').symm).trans descentField1
  have hL : MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap g) T.boundary) E' := hE'
  have hBC : IsBlowup (CategoryTheory.Limits.pullback.snd
      (blowup.proj (centerIdeal T.ideal T.mult T.boundary)) g)
      ((centerIdeal T.ideal T.mult T.boundary).comap g) :=
    (blowup.isBlowup_proj (centerIdeal T.ideal T.mult T.boundary)).pullback_snd_of_flat g
  obtain ⟨φ, hflat, hcomm, hideal, hbd⟩ :=
    exists_flat_blowup_of_flat g (centerIdeal T.ideal T.mult T.boundary)
      (centerIdeal ((T.pullbackGen Y k' q g).withBoundary E').ideal
        ((T.pullbackGen Y k' q g).withBoundary E').mult
        ((T.pullbackGen Y k' q g).withBoundary E').boundary) hZ T.ideal T.mult T.boundary E' hL
      (exists_controlledTransform_centerIdeal hGeom hT h)
      (exists_controlledTransform_centerIdeal hGeom hT' h') hBC
  exact ⟨φ, hflat, hcomm, hideal, hbd⟩

end Hironaka

end
