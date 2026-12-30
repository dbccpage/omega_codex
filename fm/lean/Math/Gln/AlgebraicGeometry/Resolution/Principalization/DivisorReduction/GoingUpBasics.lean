import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem iSup_le_zero_nat {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace BlowupData

theorem ctrlIdeal_congr {X : Scheme.{u}} (d : BlowupData X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.ctrlIdeal I m t = d.ctrlIdeal I' m t := by
  induction t with
  | zero =>
    rw [ctrlIdeal_zero, ctrlIdeal_zero, ← d.proj_zero]
    exact h
  | succ t ih =>
    rw [ctrlIdeal_succ, ctrlIdeal_succ, ih]

theorem bdry_congr {X : Scheme.{u}} (d : BlowupData X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.bdry E t = d.bdry E' t := by
  induction t with
  | zero =>
    rw [bdry_zero, bdry_zero, ← d.proj_zero]
    exact h
  | succ t ih =>
    rw [bdry_succ, bdry_succ, ih]

theorem pow_ctrlIdeal_le_pow_ctrlIdeal_succ {X : Scheme.{u}} (d : BlowupData X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (hcart : IsEffectiveCartier (exceptionalIdeal (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ (m - l) * B =
        (d.ctrlIdeal K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ m * B = (d.ctrlIdeal A m t).comap (d.map t))
    (hle : d.ctrlIdeal K (m - l) t ^ m ≤ d.ctrlIdeal A m t ^ (m - l)) :
    d.ctrlIdeal K (m - l) (t + 1) ^ m ≤ d.ctrlIdeal A m (t + 1) ^ (m - l) := by
  have hKs := d.pow_mul_ctrlIdeal_succ K (m - l) t hK
  have hAs := d.pow_mul_ctrlIdeal_succ A m t hA
  have hcomap : (d.ctrlIdeal K (m - l) t ^ m).comap (d.map t) ≤
      (d.ctrlIdeal A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (hcart.pow (m * (m - l))).le_of_mul_le_mul hcomap

end BlowupData

theorem coSupport_subset_coSupport_of_pow_le (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    coSupport A m ⊆ coSupport K (m - l) := by
  intro x hx
  rw [mem_coSupport_iff] at hx
  rw [mem_coSupport_iff]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : orderAt (A ^ (m - l)) x ≤ orderAt (K ^ m) x := orderAt_le_of_le h x
  rw [orderAt_pow k p A (m - l) x, orderAt_pow k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * orderAt A x :=
    (natCast_mul_le_mul_iff hml m (orderAt A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * orderAt K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * orderAt A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * orderAt K x := h1
  exact (natCast_mul_le_mul_iff hm (m - l) (orderAt K x)).mp h3

theorem comap_iSup_le_nat {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [iSup_le_zero_nat, iSup_le_zero_nat]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem mem_support_iSup_le_nat {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [iSup_le_zero_nat]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, mem_support_iff_stalkIdeal_le_maximalIdeal, stalkIdeal_sup]
    refine sup_le ?_ ?_
    · exact (mem_support_iff_stalkIdeal_le_maximalIdeal _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (mem_support_iff_stalkIdeal_le_maximalIdeal _ _).mp (h (n + 1) le_rfl)

namespace DivisorRedStep

variable (hres : BlowupRestrictsToClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)

noncomputable abbrev divEmb : (lowerTriple T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev pushedStructMap (t : ℕ) :
    (pushed hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap

noncomputable abbrev pushedDerivIdeal [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (l t : ℕ) : ((pushed hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal
    (derivIdealSheafIter T.base T.structMap l I₀) (T.mult - l) t

theorem pushedEmb_comp_proj (t : ℕ) :
    pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫ (pushed hres hno T j hj I₀ E₀ s hpr).proj t =
      s.structMap t ≫ divEmb T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (pushed hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      ambientTower_isoZero (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr
    rw [BlowupData.proj_zero, h0, pushedEmb_zero, MarkedBlowupSeq.structMap_zero, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have hmap := pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t
    have hstruct : s.blowupMap t ≫ s.structMap t = s.structMap (t + 1) := by
      rw [BlowupSeq.blowupMap_eq_down]
      exact BlowupSeq.structMap_down s.toBlowupSeq (Nat.le_succ t)
    have e1 : pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            (pushed hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (BlowupData.proj_succ (pushed hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            (pushed hres hno T j hj I₀ E₀ s hpr).proj t) =
        (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (pushed hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have e3 : (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (pushed hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.blowupMap t ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (pushed hres hno T j hj I₀ E₀ s hpr).proj t) hmap
    have e4 : (s.blowupMap t ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t =
        s.blowupMap t ≫ (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have e5 : s.blowupMap t ≫ (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.blowupMap t ≫ (s.structMap t ≫ divEmb T j hj I₀ E₀) :=
      congrArg (fun f => s.blowupMap t ≫ f) ih
    have e6 : s.blowupMap t ≫ (s.structMap t ≫ divEmb T j hj I₀ E₀) =
        (s.blowupMap t ≫ s.structMap t) ≫ divEmb T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have e7 : (s.blowupMap t ≫ s.structMap t) ≫ divEmb T j hj I₀ E₀ =
        s.structMap (t + 1) ≫ divEmb T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ divEmb T j hj I₀ E₀) hstruct
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))

end DivisorRedStep

end Hironaka

end
