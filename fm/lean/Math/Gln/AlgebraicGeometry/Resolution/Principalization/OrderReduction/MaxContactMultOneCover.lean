import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothDivisorChart
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContact
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.DivisorRedIndependence
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem tuned_eq_self_of_mult_eq_one (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    tuned k pp I m = I := by
  subst hm
  exact tuned_one k pp I

private theorem markedTriple_mk_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    MarkedTriple.mk k X p I m E = MarkedTriple.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem emptyMarkedData_proj_comp_structMap (S : MarkedTriple.{u}) :
    (emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap
      = S.structMap :=
  Category.id_comp S.structMap

private theorem structMap_callTriple_emptyMarkedData (S : MarkedTriple.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (extra : List ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).obj
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (MaxContactStep.callTriple S (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft
      extra keep).structMap = S.structMap := by
  rw [MaxContactStep.callTriple_structMap]
  exact emptyMarkedData_proj_comp_structMap S

private theorem ideal_callTriple_emptyMarkedData (S : MarkedTriple.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (hsm : AlgebraicGeometry.Smooth
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (extra : List ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).obj
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (MaxContactStep.callTriple S (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := hsm
  rw [CallStep.ideal_callTriple]
  exact Eq.trans
    (tuned_eq_self_of_mult_eq_one S.base
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap)
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).ideal
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length) S.mult h1)
    (emptyMarkedData_ideal S.structMap S.ideal S.mult S.boundary
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length)

private theorem mult_callTriple_emptyMarkedData (S : MarkedTriple.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (extra : List ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).obj
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (MaxContactStep.callTriple S (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [MaxContactStep.callTriple_mult, h1]
  exact tuneExp_one

private theorem boundary_callTriple_emptyMarkedData (S : MarkedTriple.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (extra : List ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).obj
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length).IdealSheafData) :
    (MaxContactStep.callTriple S (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (emptyMarkedData S.structMap S.ideal S.mult S.boundary).boundary
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length = S.boundary :=
    emptyMarkedData_boundary S.structMap S.ideal S.mult S.boundary
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length
  have hdrop : List.drop S.boundary.length
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).boundary
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [MaxContactStep.callTriple_boundary, hdrop]
  exact List.append_nil extra

private theorem equiv_toSeq_of_emptyMarkedData_concat {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : MarkedBlowupData
      ((emptyMarkedData p I m E).proj (emptyMarkedData p I m E).toBlowupData.length ≫ p)
      ((emptyMarkedData p I m E).ideal (emptyMarkedData p I m E).toBlowupData.length) m
      ((emptyMarkedData p I m E).boundary (emptyMarkedData p I m E).toBlowupData.length))
    (hinv : IsoInvariance.{u}) :
    ((emptyMarkedData p I m E).concat t hinv).toSeq.Equiv t.toSeq := by
  have hmain := MarkedBlowupData.empty_concat_equiv p I m E t hinv
  have e1 := MarkedBlowupData.toMarkedSeq_toBlowupSeq ((emptyMarkedData p I m E).concat t hinv)
  have e2 := MarkedBlowupData.toMarkedSeq_toBlowupSeq t
  rw [e1, e2] at hmain
  exact hmain

private theorem derivIdealSheaf_eq_top_of_orderAt_le_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (hord : ∀ x : ↥P, orderAt A x ≤ ((1 : ℕ) : ℕ∞)) :
    derivIdealSheaf k p A = ⊤ := by
  have hempty : coSupport A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ orderAt A x := (mem_coSupport_iff A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (hord x)
    have h21' : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := coSupport_derivIdealSheafIter k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : coSupport (derivIdealSheafIter k p 1 A) 1 = ∅ := h
  have hiter : derivIdealSheaf k p A = derivIdealSheafIter k p 1 A := rfl
  rw [hiter]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ coSupport (derivIdealSheafIter k p 1 A) 1 :=
    (mem_coSupport_one_iff _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem isMaxContactInvariant_of_mult_eq_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (hord : ∀ x : ↥P, orderAt A x ≤ ((1 : ℕ) : ℕ∞)) :
    IsMaxContactInvariant k p A m := by
  subst hm
  unfold Hironaka.IsMaxContactInvariant
  rw [derivIdealSheaf_eq_top_of_orderAt_le_one k p A hord]
  have hmc : maxContactIdeal k p A 1 = A := rfl
  rw [hmc]
  simp

private theorem coordIdeal_comp_map_eq_comap {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : EtaleChart p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ affineSpaceStruct k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : EtaleChart q V n).coordIdeal S = (c.coordIdeal S).comap φ := by
  rw [EtaleChart.coordIdeal_eq, EtaleChart.coordIdeal_eq]
  show (coordSubspaceIdeal k n S).comap (φ ≫ c.map)
      = ((coordSubspaceIdeal k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem isAdmissibleHypersurface_one_of_chart {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (comp_eq_chart : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : EtaleChart p U n) (j : Fin n),
        x ∈ U ∧ restrictIdeal D U = c.coordIdeal ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    IsAdmissibleHypersurface k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, hcoord⟩ := comp_eq_chart x hx
    obtain ⟨V, hVaff, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, hVaff, hxV, Or.inr ⟨n, c.restrict hVU, j, ?_, ?_⟩⟩
    · exact restrictIdeal_coordIdeal_of_le hVU c D ({j} : Finset (Fin n)) hcoord
    · rw [isMaxContactCoord_one_iff,
        ← restrictIdeal_coordIdeal_of_le hVU c D ({j} : Finset (Fin n)) hcoord,
        restrictIdeal_eq, restrictIdeal_eq]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, hVaff, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV hyD
      exact (hVW hyV) hyD
    have htop : restrictIdeal D V = ⊤ :=
      (Hironaka.restrictIdeal_eq_top_iff_forall_notMem_support _ _).mpr
        (fun y hyV hyD => Set.disjoint_left.mp hdisj hyD hyV)
    refine ⟨V, hVaff, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (one_le_orderAt_iff_mem_support D y).1
        (le_trans ((one_le_orderAt_iff_mem_support A y).2 ((mem_coSupport_one_iff A y).1 hy))
          (orderAt_le_of_le hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem IsAdmissibleHypersurface.comap_of_openImmersionAtSource {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : IsAdmissibleHypersurface k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : MaxContactFunctor.IsOpenImmersionAtSource g) :
    IsAdmissibleHypersurface k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, hxU₀, hoi⟩ := hg x'
  have := hoi
  obtain ⟨U, _, hxU, hcase⟩ := hH (g.base x')
  have hxpre : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, hVaff, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨hxU₀, hxpre⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have hVU₀ : V ≤ U₀ := le_trans hVW inf_le_left
  have hVpre : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE hVpre ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have hoiV : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE hVU₀ ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact hoiV
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have hcomapres : ∀ J : P.IdealSheafData,
      restrictIdeal (J.comap g) V = (restrictIdeal J U).comap φ := by
    intro J
    rw [restrictIdeal_eq, restrictIdeal_eq, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, hVaff, hxV, ?_⟩
  rcases hcase with ⟨hdisj, htop⟩ | ⟨n, c, j, hcoord, hmc⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [coSupport_comap k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (hVpre hyV)
    · rw [hcomapres H, htop]
      simp
  · have := c.isEtale
    have hcs : (φ ≫ c.map) ≫ affineSpaceStruct k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.comp_struct, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [hcomapres H, hcoord, coordIdeal_comp_map_eq_comap c φ hcs he]
    · rw [isMaxContactCoord_one_iff, coordIdeal_comp_map_eq_comap c φ hcs he, hcomapres A]
      exact Scheme.IdealSheafData.comap_mono _ ((isMaxContactCoord_one_iff k p A c j).1 hmc)

private theorem dBalanced_of_callTriple_emptyMarkedData_eq (hstar : StarFacts.{u})
    (S : MarkedTriple.{u}) (hSV : S.Valid)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).proj
        (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length ≫ S.structMap))
    (L : List ((emptyMarkedData S.structMap S.ideal S.mult S.boundary).obj
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : MarkedTriple.{u})
    (hDeq : MaxContactStep.callTriple S
      (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft L keep = D)
    (hVD : D.Valid) :
    ∀ hft2 : AlgebraicGeometry.LocallyOfFiniteType D.structMap, D.DBalanced hft2 := by
  subst hDeq
  intro hft2
  exact CallStep.dBalanced_callTriple hstar S hSV hSV.one_le_mult hord
    (emptyMarkedData S.structMap S.ideal S.mult S.boundary) hft L keep hVD

private theorem equiv_of_admissible_singleton_boundary (hin : OrderRed.CorrectnessInputs.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A0 B : Principalization.{u})
    (hspec0 : IsDivisorRedSpec P 0 A0 B) (S : MarkedTriple.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType S.structMap]
    (hSV : S.Valid) (hP : P S.dim)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (hbd : S.boundary = [H₁])
    (hD : ∀ hft2 : AlgebraicGeometry.LocallyOfFiniteType S.structMap, S.DBalanced hft2)
    (hV₂ : (S.withBoundary [H₂]).Valid)
    (hH₁ : IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H₁)
    (hH₂ : IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H₂) :
    (A0 S).toBlowupSeq.Equiv (A0 (S.withBoundary [H₂])).toBlowupSeq := by
  have hMC : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsMaxContactInvariant S.base S.structMap S.ideal S.mult := by
    intro _i
    refine isMaxContactInvariant_of_mult_eq_one S.base S.structMap S.ideal S.mult hm1 ?_
    intro x
    have hx := hord x
    rw [hm1] at hx
    exact hx
  exact DivisorRedIndep.equiv_of_admissible_head hin P hmono A0 B hspec0 S hSV hP hord hD hMC
    [] H₁ H₂ hbd hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace MaxContactStep

private theorem isStrictPullbackSeq_coverSeq_of_concat_eq (hstar : StarFacts.{u})
    (hin : OrderRed.CorrectnessInputs.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (hbd : T.boundary = []) (hmult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsAdmissibleHypersurface T.base T.structMap T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid)
    (s : MarkedBlowupData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
      (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
    (hs : s = emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
      (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (coverTriple T h.valid).structMap))
    (hVc : (callTriple (coverTriple T h.valid) s hft
      [MaxContactBody.finalTracked s (coverContact T h.valid)]
      (coverTriple T h.valid).boundary.length).Valid)
    (hmk : (BlowupData.ofSeq (A 0 (callTriple (coverTriple T h.valid) s hft
        [MaxContactBody.finalTracked s (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length)).toBlowupSeq).IsMarked
      (s.proj s.length ≫ (coverTriple T h.valid).structMap) (s.ideal s.length)
      (coverTriple T h.valid).mult (s.boundary s.length))
    (heq : coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)
      = s.concat ((BlowupData.ofSeq (A 0 (callTriple (coverTriple T h.valid) s hft
          [MaxContactBody.finalTracked s (coverContact T h.valid)]
          (coverTriple T h.valid).boundary.length)).toBlowupSeq).toMarkedData
        (s.proj s.length ≫ (coverTriple T h.valid).structMap) (s.ideal s.length)
        (coverTriple T h.valid).mult (s.boundary s.length) hmk) hinv) :
    IsStrictPullbackSeq (coverMap T h.valid)
      (coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSeq := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have hVcover : (coverTriple T h.valid).Valid :=
    MaxContactStepTwo.valid_coverTriple hstar P T h
  have hftC : AlgebraicGeometry.LocallyOfFiniteType (coverTriple T h.valid).structMap :=
    hVcover.locallyOfFiniteType
  have hsmC : AlgebraicGeometry.Smooth (coverTriple T h.valid).structMap := hVcover.smooth
  have hczC : CharZero (coverTriple T h.valid).base := hVcover.charZero
  have hczPB : CharZero
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).base := h.valid.charZero
  have hsmPB : AlgebraicGeometry.Smooth
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).structMap := hVcover.smooth
  have hftPB : AlgebraicGeometry.LocallyOfFiniteType
      ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).structMap := hVcover.locallyOfFiniteType
  have hOcover := MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P T h
  have hsm : AlgebraicGeometry.Smooth
      ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).proj
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length ≫
        (coverTriple T h.valid).structMap) :=
    MaxContactStepTwo.smooth_proj_comp hstar (coverTriple T h.valid) hVcover
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length le_rfl
  have := hsm
  have htunedIdeal : tunedIdeal T h.valid = T.ideal :=
    tuned_eq_self_of_mult_eq_one T.base T.structMap T.ideal T.mult hmult
  have hcoverMult : (coverTriple T h.valid).mult = 1 := by
    rw [coverTriple_mult]
    show Hironaka.tuneExp T.mult = 1
    rw [hmult]
    exact tuneExp_one
  have hcoverIdeal : (coverTriple T h.valid).ideal = T.ideal.comap (coverMap T h.valid) := by
    rw [coverTriple_ideal, htunedIdeal]
  have hqc : AlgebraicGeometry.QuasiCompact (coverTriple T h.valid).structMap :=
    hVcover.quasiCompact
  have hsurj : AlgebraicGeometry.Surjective (coverMap T h.valid) :=
    surjective_coverMap T h.valid (hstar.exists_goodCover T h.valid h.orderLE)
  have hftE : AlgebraicGeometry.LocallyOfFiniteType
      ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).proj
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length ≫ T.structMap) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.structMap :=
      h.valid.locallyOfFiniteType
    rw [emptyMarkedData_proj_comp_structMap T]
    exact hx
  have hsmE : AlgebraicGeometry.Smooth
      ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).proj
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length ≫ T.structMap) := by
    have hx : AlgebraicGeometry.Smooth T.structMap := h.valid.smooth
    rw [emptyMarkedData_proj_comp_structMap T]
    exact hx
  have hdrop0 : List.drop 0
      ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).boundary
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (emptyMarkedData_boundary T.structMap T.ideal T.mult T.boundary
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) hbd).trans rfl)
  have hbdE : (callTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hftE
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [callTriple_boundary, hdrop0]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have hEqT : callTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hftE
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e] :=
    markedTriple_mk_congr
      (structMap_callTriple_emptyMarkedData T hftE [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (ideal_callTriple_emptyMarkedData T h.valid.charZero hmult hftE hsmE
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((mult_callTriple_emptyMarkedData T hmult hftE
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans hmult.symm)
      hbdE
  have hDT := dBalanced_of_callTriple_emptyMarkedData_eq hstar T h.valid h.orderLE hftE
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]) hEqT hV
  have hpb := DivisorRedIndep.valid_and_strictPullback_of_etale hin P hmono (A 0) B (hspec 0)
    (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.dim_prop h.orderLE hDT
    (Nat.succ_pos 0) (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
    (coverMap T h.valid) (etale_coverMap_of_valid T h.valid) hqc
    (coverTriple_structMap T h.valid).symm (fun x _ => hsurj.1 x)
  have hbdU : (callTriple (coverTriple T h.valid)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
      (coverTriple T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)] :=
    boundary_callTriple_emptyMarkedData (coverTriple T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
  have hEqU : callTriple (coverTriple T h.valid)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
      (coverTriple T h.valid).boundary.length
      = (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
          (coverMap T h.valid) :=
    markedTriple_mk_congr
      (structMap_callTriple_emptyMarkedData (coverTriple T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
        (coverTriple T h.valid).boundary.length)
      ((ideal_callTriple_emptyMarkedData (coverTriple T h.valid) hczC hcoverMult hft hsm
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
        (coverTriple T h.valid).boundary.length).trans hcoverIdeal)
      ((mult_callTriple_emptyMarkedData (coverTriple T h.valid) hcoverMult hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
        (coverTriple T h.valid).boundary.length).trans hmult.symm)
      hbdU
  have hDU := dBalanced_of_callTriple_emptyMarkedData_eq hstar (coverTriple T h.valid) hVcover
    hOcover hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)]
    (coverTriple T h.valid).boundary.length
    ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
      (coverMap T h.valid)) hEqU hpb.1
  have hbdU2 : (callTriple (coverTriple T h.valid)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
      [MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)]
      (coverTriple T h.valid).boundary.length).boundary
      = [MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)] :=
    boundary_callTriple_emptyMarkedData (coverTriple T h.valid) hft
      [MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)]
  have htri : callTriple (coverTriple T h.valid)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
      [MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)]
      (coverTriple T h.valid).boundary.length
      = ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
          (coverMap T h.valid)).withBoundary
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)] :=
    markedTriple_mk_congr
      (structMap_callTriple_emptyMarkedData (coverTriple T h.valid) hft
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length)
      ((ideal_callTriple_emptyMarkedData (coverTriple T h.valid) hczC hcoverMult hft hsm
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length).trans hcoverIdeal)
      ((mult_callTriple_emptyMarkedData (coverTriple T h.valid) hcoverMult hft
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length).trans hmult.symm)
      hbdU2
  have hV₂ : ((((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).withBoundary
      [MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)])).Valid := by
    rw [← htri]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (coverMap T h.valid ≫ T.structMap) := by
    rw [← coverTriple_structMap T h.valid]
    exact hftC
  have hadm1 : IsAdmissibleHypersurface T.base T.structMap T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [hmult] at hx
    exact hx
  have hkey := IsAdmissibleHypersurface.comap_of_openImmersionAtSource T.structMap hadm1
    (coverMap T h.valid) (StarCover.isOpenImmersionAtSource_coverMap T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @IsAdmissibleHypersurface T.base _ (coverTriple T h.valid).scheme
        (coverTriple T h.valid).structMap hftC
        (T.ideal.comap (coverMap T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)) := by
    rintro m rfl
    exact @isAdmissibleHypersurface_of_eq T.base _ (coverTriple T h.valid).scheme
      (coverMap T h.valid ≫ T.structMap) (coverTriple T h.valid).structMap hcmp hftC
      (T.ideal.comap (coverMap T h.valid)) (T.ideal.comap (coverMap T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)) 1
      (coverTriple_structMap T h.valid).symm rfl rfl hkey
  have hbase := MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P T h
  have htrm : ∀ m : ℕ, (coverTriple T h.valid).mult = m →
      IsAdmissibleHypersurface (coverTriple T h.valid).base
        ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).proj
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length ≫
          (coverTriple T h.valid).structMap)
        ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).ideal
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length) m
        (MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)) := by
    rintro m rfl
    exact isAdmissibleHypersurface_trackedIdeal hstar (coverTriple T h.valid) hVcover hOcover
      (coverContact T h.valid) hbase
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @IsAdmissibleHypersurface T.base _ (coverTriple T h.valid).scheme
        (coverTriple T h.valid).structMap hftC
        (T.ideal.comap (coverMap T h.valid)) m
        (MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)) := by
    rintro m rfl
    exact @isAdmissibleHypersurface_of_eq T.base _ (coverTriple T h.valid).scheme
      ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).proj
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length ≫
        (coverTriple T h.valid).structMap)
      (coverTriple T h.valid).structMap hft hftC
      ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).ideal
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length)
      (T.ideal.comap (coverMap T h.valid))
      (MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid))
      (MaxContactBody.finalTracked
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
        (coverContact T h.valid)) 1
      (emptyMarkedData_proj_comp_structMap (coverTriple T h.valid))
      ((emptyMarkedData_ideal (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length).trans
        hcoverIdeal)
      rfl (htrm 1 hcoverMult)
  have hTdim : P ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
      (coverMap T h.valid)).dim :=
    hmono _ _ (hstar.coverTriple_dim_le T h.valid) h.dim_prop
  have hTO : ∀ x : ↥(((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
      (coverMap T h.valid)).scheme),
      orderAt (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).ideal) x ≤
      (((((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
        (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
        (coverMap T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show orderAt (T.ideal.comap (coverMap T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [orderAt_comap T.base T.structMap (coverMap T h.valid) T.ideal x]
    exact h.orderLE _
  have hmultPB : (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
      (coverMap T h.valid)).mult) = 1 := hmult
  have hbdPB : (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
      (coverMap T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid)] := rfl
  have hAdmEq := equiv_of_admissible_singleton_boundary hin P hmono (A 0) B (hspec 0)
    ((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
      (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap (coverMap T h.valid))
    hpb.1 hTdim hTO hmultPB
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (coverMap T h.valid))
    (MaxContactBody.finalTracked
      (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
        (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
      (coverContact T h.valid))
    hbdPB hDU hV₂ (hA1 T.mult hmult) (hA2 T.mult hmult)
  have hEq : (coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq.Equiv
      (A 0 (callTriple (coverTriple T h.valid)
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length)).toBlowupSeq := by
    rw [heq]
    refine BlowupSeq.Equiv.trans
      (equiv_toSeq_of_emptyMarkedData_concat (coverTriple T h.valid).structMap
        (coverTriple T h.valid).ideal (coverTriple T h.valid).mult
        (coverTriple T h.valid).boundary
        ((BlowupData.ofSeq (A 0 (callTriple (coverTriple T h.valid)
            (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
            [MaxContactBody.finalTracked
              (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
                (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
              (coverContact T h.valid)]
            (coverTriple T h.valid).boundary.length)).toBlowupSeq).toMarkedData
          ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).proj
            (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length ≫
            (coverTriple T h.valid).structMap)
          ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).ideal
            (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length)
          (coverTriple T h.valid).mult
          ((emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).boundary
            (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
              (coverTriple T h.valid).mult (coverTriple T h.valid).boundary).length) hmk)
        hinv) ?_
    exact BlowupData.ofSeq_toSeq_equiv _
  have hheq : HEq ((A 0 (callTriple (coverTriple T h.valid)
        (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary) hft
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)]
        (coverTriple T h.valid).boundary.length)).toBlowupSeq)
      ((A 0 (((T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullbackAlong
          (coverTriple T h.valid).scheme (coverTriple T h.valid).structMap
          (coverMap T h.valid)).withBoundary
        [MaxContactBody.finalTracked
          (emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
            (coverTriple T h.valid).mult (coverTriple T h.valid).boundary)
          (coverContact T h.valid)])).toBlowupSeq) := by
    rw [htri]
  have hcast := eq_of_heq hheq
  rw [hcast] at hEq
  exact hpb.2.equiv_upper (hAdmEq.trans hEq.symm)

theorem isStrictPullbackSeq_coverSeq_of_admissible
    (hstar : StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (hbd : T.boundary = []) (hmult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsAdmissibleHypersurface T.base T.structMap T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid) :
    IsStrictPullbackSeq (coverMap T h.valid)
      (coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSeq := by
  have hSb : (coverTriple T h.valid).boundary = [] :=
    (coverTriple_boundary T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (coverMap T h.valid)))
          hbd).trans List.map_nil)
  have hSlen : (coverTriple T h.valid).boundary.length = 0 := congrArg List.length hSb
  have hs : MaxContactStepTwo.stepTwoLoopFull T h.valid hinv A
      = emptyMarkedData (coverTriple T h.valid).structMap (coverTriple T h.valid).ideal
          (coverTriple T h.valid).mult (coverTriple T h.valid).boundary := by
    show MaxContactBody.stepTwoLoop hinv T (MaxContactFunctor.lowerFamily A T)
        (coverTriple T h.valid) ((coverTriple T h.valid).boundary.length) = _
    rw [hSlen]
    exact stepTwoLoop_zero hinv T (MaxContactFunctor.lowerFamily A T) _
  obtain ⟨hft, hVc, _, hmk, heq, _⟩ :=
    MaxContactStepTwo.stepTwo_eq_concat hstar hinv P hmono A B hspec T h
  exact isStrictPullbackSeq_coverSeq_of_concat_eq hstar hin hinv P hmono A B hspec T h hbd hmult
    e hadm hV (MaxContactStepTwo.stepTwoLoopFull T h.valid hinv A) hs hft hVc hmk heq

theorem isStrictPullbackSeq_coverSeq_of_chart
    (hstar : StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (hbd : T.boundary = []) (hmult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (comp_eq_chart : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : EtaleChart T.structMap U n) (j : Fin n),
        x ∈ U ∧ restrictIdeal (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.coordIdeal ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid) :
    IsStrictPullbackSeq (coverMap T h.valid)
      (coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSeq := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine isStrictPullbackSeq_coverSeq_of_admissible hstar hin hinv P hmono A B hspec T h hbd
    hmult e ?_ hV
  intro hftinst
  have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hftinst
  rw [hmult]
  exact isAdmissibleHypersurface_one_of_chart T.structMap T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) comp_eq_chart hle

theorem isStrictPullbackSeq_coverSeq_of_smoothDivisor
    (hstar : StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (hbd : T.boundary = []) (hmult : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hdiv : IsSmoothDivisor T.structMap (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (hJ : T.ideal = imageIdeal e J)
    (hV : (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e]).Valid) :
    IsStrictPullbackSeq (coverMap T h.valid)
      (coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq
      (A 0 (T.withBoundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSeq := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine isStrictPullbackSeq_coverSeq_of_chart hstar hin hinv P hmono A B hspec T h hbd hmult
    e ?_ ?_ hV
  · intro x hx
    exact exists_chart_smoothDivisor_eq_coordIdeal_singleton T.structMap
      (AlgebraicGeometry.Scheme.Hom.ker e) hdiv x hx
  · rw [hJ, imageIdeal_eq]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end MaxContactStep

end Hironaka
