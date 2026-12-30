import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Conjugation

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g iT n x)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime.mk
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime.mk (inj)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime.mk

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3 (eq_one_of_pow_eq_one_surface_atEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev semidirectGaloisPartAtEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def semidirectConj₃AtEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj_atEveryPrime : Function.Injective (SemidirectProduct.inl : X.F →* GaloisSemidirectProductAtEveryPrime A) :=
  SemidirectProduct.inl_injective

theorem inl_semidirectConj_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (v : X.F) :
    SemidirectProduct.inl (semidirectConj₃AtEveryPrime f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [semidirectConj₃AtEveryPrime]
  · simp [semidirectConj₃AtEveryPrime]

theorem semidirectConj_mul_atEveryPrime (f g : GaloisSemidirectProductAtEveryPrime A) (v : X.F) : semidirectConj₃AtEveryPrime (f * g) v = semidirectConj₃AtEveryPrime f (semidirectConj₃AtEveryPrime g v) := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_semidirectConj_atEveryPrime, inl_semidirectConj_atEveryPrime, inl_semidirectConj_atEveryPrime]; simp only [mul_inv_rev, mul_assoc]

theorem semidirectConj_one_atEveryPrime (v : X.F) : semidirectConj₃AtEveryPrime (1 : GaloisSemidirectProductAtEveryPrime A) v = v := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_semidirectConj_atEveryPrime]; simp

theorem semidirectConj_inv_apply_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (v : X.F) : semidirectConj₃AtEveryPrime f⁻¹ (semidirectConj₃AtEveryPrime f v) = v := by
  rw [← semidirectConj_mul_atEveryPrime, inv_mul_cancel, semidirectConj_one_atEveryPrime]

theorem semidirectConj_apply_inv_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (v : X.F) : semidirectConj₃AtEveryPrime f (semidirectConj₃AtEveryPrime f⁻¹ v) = v := by
  rw [← semidirectConj_mul_atEveryPrime, mul_inv_cancel, semidirectConj_one_atEveryPrime]

def semidirectConjOnKernelAtEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : X.F →* X.F where
  toFun := semidirectConj₃AtEveryPrime f
  map_one' := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_semidirectConj_atEveryPrime]; simp
  map_mul' a b := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_semidirectConj_atEveryPrime, map_mul, map_mul, inl_semidirectConj_atEveryPrime, inl_semidirectConj_atEveryPrime]; simp only [mul_assoc, inv_mul_cancel_left]

def semidirectConjSubgroupAtEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernelAtEveryPrime f⁻¹)

theorem mem_semidirectConjSubgroup_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (V : Subgroup X.F) (v : X.F) : v ∈ semidirectConjSubgroupAtEveryPrime f V ↔ semidirectConj₃AtEveryPrime f⁻¹ v ∈ V := Iff.rfl

theorem semidirectConjSubgroup_mul_atEveryPrime (f g : GaloisSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : semidirectConjSubgroupAtEveryPrime (f * g) V = semidirectConjSubgroupAtEveryPrime f (semidirectConjSubgroupAtEveryPrime g V) := by
  ext v; simp only [mem_semidirectConjSubgroup_atEveryPrime, mul_inv_rev, semidirectConj_mul_atEveryPrime]

theorem semidirectConjSubgroup_one_atEveryPrime (V : Subgroup X.F) : semidirectConjSubgroupAtEveryPrime (1 : GaloisSemidirectProductAtEveryPrime A) V = V := by
  ext v; simp only [mem_semidirectConjSubgroup_atEveryPrime, inv_one, semidirectConj_one_atEveryPrime]

def e3_tr_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (semidirectGaloisPartAtEveryPrime f) * semidirectGaloisPartAtEveryPrime f • w (semidirectConj₃AtEveryPrime f⁻¹ v)

theorem e3_tr_cond_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ semidirectConjSubgroupAtEveryPrime f V ↔ v ∈ V) ∧ e3_tr_atEveryPrime f w v' = chi p (semidirectGaloisPartAtEveryPrime f) * semidirectGaloisPartAtEveryPrime f • w v := by
  have hv : semidirectConj₃AtEveryPrime f v = v' := e3_inl_inj_atEveryPrime (by rw [inl_semidirectConj_atEveryPrime, h])
  subst hv
  simp only [mem_semidirectConjSubgroup_atEveryPrime, semidirectConj_inv_apply_atEveryPrime, e3_tr_atEveryPrime, and_self]

open Classical in
def chosenDifferentialAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsSplitFormOfHom V w g then h.choose else 0

def chosenDifferentialRatioAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := chosenDifferentialAtEveryPrime T V w / chosenDifferentialAtEveryPrime T V w'

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_fd_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem chosenDifferential_spec_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) : T.IsSplitFormOfHom V w (chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have he : ∃ g, T.IsSplitFormOfHom V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [chosenDifferentialAtEveryPrime, dif_pos he]; exact he.choose_spec

theorem chosenDifferential_eq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) {g : T.KK} (hg : T.IsSplitFormOfHom V w g) :
    chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w = g := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  exact ((hOm X A T V hV).1 w hw).1.unique (chosenDifferential_spec_atEveryPrime hGal hOm T hV hw) hg

theorem e3_res_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) : w ∈ SplitWeightOneHomsAtEveryPrime A V' ∧ chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V' w = chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (chosenDifferential_spec_atEveryPrime hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, chosenDifferential_eq_atEveryPrime hGal hOm T hV' h.1 h.2⟩

theorem differential_congr_iff_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsSplitFormOfHom V w g ↔ T.IsSplitFormOfHom V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem chosenDifferential_congr_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    chosenDifferentialAtEveryPrime T V w = chosenDifferentialAtEveryPrime T V w' := by
  have hh : T.IsSplitFormOfHom V w = T.IsSplitFormOfHom V w' := funext fun g => propext (differential_congr_iff_atEveryPrime T h g)
  rw [chosenDifferentialAtEveryPrime, chosenDifferentialAtEveryPrime, hh]

def e3_S_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ SplitWeightOneHomsAtEveryPrime A V, ∃ w' ∈ SplitWeightOneHomsAtEveryPrime A V, z = chosenDifferentialRatioAtEveryPrime T V w w'}

theorem ratioField_eq_adjoin₃_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.SplitFormRatioField V = IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) := by
  unfold Pre0AtEveryPrime.SplitFormRatioField
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [chosenDifferentialRatioAtEveryPrime, chosenDifferential_eq_atEveryPrime hGal hOm T hV hw hg, chosenDifferential_eq_atEveryPrime hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, chosenDifferential_spec_atEveryPrime hGal hOm T hV hw⟩, _, ⟨w', hw', chosenDifferential_spec_atEveryPrime hGal hOm T hV hw'⟩, rfl⟩

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_I_atEveryPrime (T : Pre0AtEveryPrime A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ SplitWeightOneHomsAtEveryPrime A i.1 ∧ i.2.2 ∈ SplitWeightOneHomsAtEveryPrime A i.1 ∧ chosenDifferentialAtEveryPrime T i.1 i.2.2 ≠ 0}

def e3_ι_atEveryPrime (T T' : Pre0AtEveryPrime A) (i : e3_I_atEveryPrime T) : T'.KK := chosenDifferentialRatioAtEveryPrime T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameLevelCurve T'.toPre0AtEveryPrime W) {u : X.F → ℂ_[p]} (hu : u ∈ SplitWeightOneHomsAtEveryPrime A W) :
    chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime W u = 0 ↔ chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime W u = 0 := by
  have h := hS 1 ![u] ![chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime W u] ![chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, chosenDifferential_spec_atEveryPrime hGal hOm T hW hu, chosenDifferential_spec_atEveryPrime hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameLevelCurve T'.toPre0AtEveryPrime W)
    (P : MvPolynomial (e3_I_atEveryPrime T.toPre0AtEveryPrime) (Qb p)) :
    aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) P = 0 ↔ aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SplitWeightOneHomsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SplitWeightOneHomsAtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime W (u j)
  set b : Fin n → T.KK := fun j => chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime W (u' j)
  set a' : Fin n → T'.KK := fun j => chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime W (u j)
  set b' : Fin n → T'.KK := fun j => chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime W (u' j) ≠ 0
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff_atEveryPrime hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, chosenDifferentialRatioAtEveryPrime, a, b, u, u']
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, chosenDifferentialRatioAtEveryPrime, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SplitWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SplitWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
  rw [e1, e2]
  set Q := homogenizeRatios P0 P0.totalDegree
  have k1 : aeval (fun j => a j / b j) P0 = 0 ↔ aeval (Sum.elim a b) Q = 0 := by
    rw [homogenizeRatios_eval P0 a b hb, mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)
  have k2 : aeval (fun j => a' j / b' j) P0 = 0 ↔ aeval (Sum.elim a' b') Q = 0 := by
    rw [homogenizeRatios_eval P0 a' b' hb', mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb' j)
  rw [k1, k2]
  have hQ : (rename (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) Q).IsHomogeneous (n * P0.totalDegree) :=
    (homogenizeRatios_hom P0).rename_isHomogeneous
  have key := hS (n + n) (fun i => Sum.elim u u' (finSumFinEquiv.symm i))
    (fun i => Sum.elim a b (finSumFinEquiv.symm i)) (fun i => Sum.elim a' b' (finSumFinEquiv.symm i))
    (fun i => by
      rcases finSumFinEquiv.symm i with j | j
      · exact ⟨hu j, chosenDifferential_spec_atEveryPrime hGal hOm T hW (hu j), chosenDifferential_spec_atEveryPrime hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, chosenDifferential_spec_atEveryPrime hGal hOm T hW (hu' j), chosenDifferential_spec_atEveryPrime hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem semidirectGaloisPart_mul_atEveryPrime (f g : GaloisSemidirectProductAtEveryPrime A) : semidirectGaloisPartAtEveryPrime (f * g) = semidirectGaloisPartAtEveryPrime f * semidirectGaloisPartAtEveryPrime g := by
  simp [semidirectGaloisPartAtEveryPrime]

theorem semidirectGaloisPart_inv_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : semidirectGaloisPartAtEveryPrime f⁻¹ = (semidirectGaloisPartAtEveryPrime f)⁻¹ := by
  simp [semidirectGaloisPartAtEveryPrime]

theorem semidirectGaloisPart_one_atEveryPrime : semidirectGaloisPartAtEveryPrime (1 : GaloisSemidirectProductAtEveryPrime A) = 1 := by
  simp [semidirectGaloisPartAtEveryPrime]

theorem e3_tr_mul_atEveryPrime (f g : GaloisSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (f * g) w = e3_tr_atEveryPrime f (e3_tr_atEveryPrime g w) := by
  funext v
  simp only [e3_tr_atEveryPrime, mul_inv_rev, semidirectConj_mul_atEveryPrime, semidirectGaloisPart_mul_atEveryPrime, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (semidirectGaloisPartAtEveryPrime f) (chi p (semidirectGaloisPartAtEveryPrime g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one_atEveryPrime (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (1 : GaloisSemidirectProductAtEveryPrime A) w = w := by
  funext v
  simp only [e3_tr_atEveryPrime, inv_one, semidirectConj_one_atEveryPrime, semidirectGaloisPart_one_atEveryPrime, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f⁻¹ (e3_tr_atEveryPrime f w) = w := by
  rw [← e3_tr_mul_atEveryPrime, inv_mul_cancel, e3_tr_one_atEveryPrime]

theorem semidirectConjSubgroup_inv_apply_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (V : Subgroup X.F) : semidirectConjSubgroupAtEveryPrime f⁻¹ (semidirectConjSubgroupAtEveryPrime f V) = V := by
  rw [← semidirectConjSubgroup_mul_atEveryPrime, inv_mul_cancel, semidirectConjSubgroup_one_atEveryPrime]

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_Good_atEveryPrime (T : Pre0AtEveryPrime A) (f : GaloisSemidirectProductAtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (semidirectGaloisPartAtEveryPrime f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SplitWeightOneHomsAtEveryPrime A V, ∀ w' ∈ SplitWeightOneHomsAtEveryPrime A V,
    ψ (chosenDifferentialRatioAtEveryPrime T V w w') = chosenDifferentialRatioAtEveryPrime T (semidirectConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f w) (e3_tr_atEveryPrime f w')

theorem e3_S_le_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S_atEveryPrime T.toPre0AtEveryPrime V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [chosenDifferentialRatioAtEveryPrime, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₃_atEveryPrime hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le_atEveryPrime hGal hOm T hV)) hz

theorem e3_theta_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameLevelCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SplitWeightOneHomsAtEveryPrime A V, ∀ u' ∈ SplitWeightOneHomsAtEveryPrime A V,
        θ (chosenDifferentialRatioAtEveryPrime T.toPre0AtEveryPrime V u u') = chosenDifferentialRatioAtEveryPrime T'.toPre0AtEveryPrime V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime)
    (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).1) (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).2)
    (e3_top_atEveryPrime hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res_atEveryPrime hGal hOm T hV hW hWV hu'
    have r2 := e3_res_atEveryPrime hGal hOm T' hV hW hWV hu'
    have h' : chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff_atEveryPrime hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [chosenDifferentialRatioAtEveryPrime, chosenDifferentialRatioAtEveryPrime, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem_atEveryPrime (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (f : GaloisSemidirectProductAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) :
    IsOpen (semidirectConjSubgroupAtEveryPrime f V : Set X.F) ∧ e3_tr_atEveryPrime f w ∈ SplitWeightOneHomsAtEveryPrime A (semidirectConjSubgroupAtEveryPrime f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (semidirectConjSubgroupAtEveryPrime f V) w (e3_tr_atEveryPrime f w) hV (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

theorem e3_ex_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower)
    (hB : T.HasOpenTowerGroup) (h82 : OpenTowersSameCurves₂AtEveryPrime A) (f : GaloisSemidirectProductAtEveryPrime A) : ∃ ψ : T.KK →+* T.KK, e3_Good_atEveryPrime T.toPre0AtEveryPrime f ψ := by
  obtain ⟨T', φ, hφs, -, -, -, hφOm, hT', hB'⟩ := hConj X A T f⁻¹
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime hGal hOm T T' hT (h82 T T' hT hB (hT' hT) (hB' hB))
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ SplitWeightOneHomsAtEveryPrime A V,
      chosenDifferentialAtEveryPrime T'.toPre0AtEveryPrime V u = φ (chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime (semidirectConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime hConj T f hV hu
    have h := hφOm (semidirectConjSubgroupAtEveryPrime f V) V (e3_tr_atEveryPrime f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond_atEveryPrime f⁻¹ (semidirectConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f u) v v' hv
      rwa [semidirectConjSubgroup_inv_apply_atEveryPrime, e3_tr_inv_atEveryPrime] at k)
    exact chosenDifferential_eq_atEveryPrime hGal hOm T' hV hu ((h.2.2 _).2 (chosenDifferential_spec_atEveryPrime hGal hOm T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (semidirectGaloisPartAtEveryPrime f⁻¹ (semidirectGaloisPartAtEveryPrime f s))
    rw [semidirectGaloisPart_inv_atEveryPrime]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', chosenDifferentialRatioAtEveryPrime, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

structure e3_Hyp_atEveryPrime (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) : Prop where
  gal : GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
  s82 : OpenTowersSameCurves₂AtEveryPrime A

theorem e3_uniq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SplitWeightOneHomsAtEveryPrime A V, ∀ w' ∈ SplitWeightOneHomsAtEveryPrime A V,
      ψ1 (chosenDifferentialRatioAtEveryPrime T.toPre0AtEveryPrime V w w') = ψ2 (chosenDifferentialRatioAtEveryPrime T.toPre0AtEveryPrime V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top_atEveryPrime hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

section
variable (H : e3_Hyp_atEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hB : T.HasOpenTowerGroup)

def e3_ψ_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : T.KK →+* T.KK := (e3_ex_atEveryPrime H.gal H.om H.conj T hT hB H.s82 f).choose

theorem e3_ψ_good_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : e3_Good_atEveryPrime T.toPre0AtEveryPrime f (e3_ψ_atEveryPrime H T hT hB f) :=
  (e3_ex_atEveryPrime H.gal H.om H.conj T hT hB H.s82 f).choose_spec

theorem e3_ψ_mul_atEveryPrime (f g : GaloisSemidirectProductAtEveryPrime A) : e3_ψ_atEveryPrime H T hT hB (f * g) = (e3_ψ_atEveryPrime H T hT hB f).comp (e3_ψ_atEveryPrime H T hT hB g) := by
  apply e3_uniq_atEveryPrime H.gal H.om T hT
  · intro s
    rw [RingHom.comp_apply, (e3_ψ_good_atEveryPrime H T hT hB g).1, (e3_ψ_good_atEveryPrime H T hT hB f).1, (e3_ψ_good_atEveryPrime H T hT hB _).1,
      semidirectGaloisPart_mul_atEveryPrime, AlgEquiv.mul_apply]
  · intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T g hV hw'
    rw [RingHom.comp_apply, (e3_ψ_good_atEveryPrime H T hT hB g).2 V hV w hw w' hw',
      (e3_ψ_good_atEveryPrime H T hT hB f).2 _ hV1 _ hw1 _ hw1', (e3_ψ_good_atEveryPrime H T hT hB _).2 V hV w hw w' hw',
      semidirectConjSubgroup_mul_atEveryPrime, e3_tr_mul_atEveryPrime, e3_tr_mul_atEveryPrime]

theorem e3_ψ_one_atEveryPrime : e3_ψ_atEveryPrime H T hT hB 1 = RingHom.id T.KK := by
  apply e3_uniq_atEveryPrime H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good_atEveryPrime H T hT hB 1).1, semidirectGaloisPart_one_atEveryPrime]; rfl
  · intro V hV w hw w' hw'
    rw [(e3_ψ_good_atEveryPrime H T hT hB 1).2 V hV w hw w' hw', semidirectConjSubgroup_one_atEveryPrime, e3_tr_one_atEveryPrime, e3_tr_one_atEveryPrime]; rfl

def e3_aut_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) : RingAut T.KK :=
  RingEquiv.ofRingHom (e3_ψ_atEveryPrime H T hT hB f) (e3_ψ_atEveryPrime H T hT hB f⁻¹)
    (by rw [← e3_ψ_mul_atEveryPrime, mul_inv_cancel, e3_ψ_one_atEveryPrime]) (by rw [← e3_ψ_mul_atEveryPrime, inv_mul_cancel, e3_ψ_one_atEveryPrime])

theorem e3_aut_apply_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (z : T.KK) : e3_aut_atEveryPrime H T hT hB f z = e3_ψ_atEveryPrime H T hT hB f z := rfl

def e3_act_atEveryPrime : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK where
  toFun := e3_aut_atEveryPrime H T hT hB
  map_one' := by
    ext z; rw [e3_aut_apply_atEveryPrime, e3_ψ_one_atEveryPrime]; rfl
  map_mul' f g := by
    ext z
    rw [e3_aut_apply_atEveryPrime, e3_ψ_mul_atEveryPrime]; rfl

theorem e3_act_apply_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (z : T.KK) : e3_act_atEveryPrime H T hT hB f z = e3_ψ_atEveryPrime H T hT hB f z := rfl

end

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem chosenDifferential_semidirectConjSubgroup_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) (hV' : IsOpen (semidirectConjSubgroupAtEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) V : Set X.F)) :
    chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime (semidirectConjSubgroupAtEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) w) =
      T.act e (chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w) * Dx (T.act e T.x) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (chosenDifferential_spec_atEveryPrime hGal hOm T hV hw)).2.2.2.2 e (semidirectConjSubgroupAtEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) V)
    (e3_tr_atEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) w) Dx hDx (fun v v' hv => e3_tr_cond_atEveryPrime (e : GaloisSemidirectProductAtEveryPrime A) V w v v' hv)
  exact chosenDifferential_eq_atEveryPrime hGal hOm T hV' h.1 h.2

theorem e3_nat_atEveryPrime (H : e3_Hyp_atEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hB : T.HasOpenTowerGroup) (e : T.E) :
    e3_ψ_atEveryPrime H T hT hB (e : GaloisSemidirectProductAtEveryPrime A) = (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  apply e3_uniq_atEveryPrime H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good_atEveryPrime H T hT hB _).1]
    exact (T.semi e s).symm
  · intro V hV w hw w' hw'
    obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : GaloisSemidirectProductAtEveryPrime A) hV hw
    obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (e : GaloisSemidirectProductAtEveryPrime A) hV hw'
    rw [(e3_ψ_good_atEveryPrime H T hT hB _).2 V hV w hw w' hw']
    show _ = T.act e _
    rw [chosenDifferentialRatioAtEveryPrime, chosenDifferentialRatioAtEveryPrime, chosenDifferential_semidirectConjSubgroup_atEveryPrime H.gal H.om T e Dx hDx hV hw hV', chosenDifferential_semidirectConjSubgroup_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV']
    by_cases hb : chosenDifferentialAtEveryPrime T.toPre0AtEveryPrime V w' = 0
    · rw [hb, div_zero, map_zero, zero_mul, div_zero]
    · have hc : Dx (T.act e T.x) ≠ 0 := by
        intro hc
        apply hb
        have k := chosenDifferential_semidirectConjSubgroup_atEveryPrime H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
          rw [InvMemClass.coe_inv, semidirectConjSubgroup_inv_apply_atEveryPrime]; exact hV)
        rw [InvMemClass.coe_inv, semidirectConjSubgroup_inv_apply_atEveryPrime, e3_tr_inv_atEveryPrime, chosenDifferential_semidirectConjSubgroup_atEveryPrime H.gal H.om T e Dx hDx hV hw' hV', hc,
          mul_zero, map_zero, zero_mul] at k
        exact k
      rw [mul_div_mul_right _ _ hc, map_div₀]

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_faith_atEveryPrime (H : e3_Hyp_atEveryPrime X A) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (T : PreAtEveryPrime A) (hT : T.Tower)
    (hB : T.HasOpenTowerGroup) : Function.Injective (e3_act_atEveryPrime H T hT hB) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hid : ∀ z, e3_ψ_atEveryPrime H T hT hB f z = z := fun z => by
    rw [← e3_act_apply_atEveryPrime, hf]; rfl
  have hσ : ∀ s : Qb p, semidirectGaloisPartAtEveryPrime f s = s := fun s => by
    apply (algebraMap (Qb p) T.KK).injective
    rw [← (e3_ψ_good_atEveryPrime H T hT hB f).1, hid]
  have hr : f.right = 1 := by
    apply Subtype.ext
    exact AlgEquiv.ext hσ
  have hf' : f = SemidirectProduct.inl f.left := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right f, hr, map_one, mul_one]
  set d := f.left
  obtain ⟨n, hn, hdn⟩ := e3_pow_mem hB d
  have hE : SemidirectProduct.inl (d ^ n) ∈ T.E := hdn
  have h1 : T.act ⟨_, hE⟩ = 1 := by
    ext z
    have k := congrArg (fun φ : T.KK →+* T.KK => φ z) (e3_nat_atEveryPrime H T hT hB ⟨_, hE⟩)
    simp only at k
    change T.act ⟨_, hE⟩ z = z
    have k' : T.act ⟨_, hE⟩ z = e3_ψ_atEveryPrime H T hT hB (SemidirectProduct.inl (d ^ n)) z := k.symm
    rw [k', ← e3_act_apply_atEveryPrime, map_pow, ← hf', map_pow, hf, one_pow]; rfl
  have h2 : (⟨_, hE⟩ : T.E) = 1 := T.faith (h1.trans (map_one _).symm)
  have h3 : d ^ n = 1 := e3_inl_inj_atEveryPrime (by
    have := congrArg Subtype.val h2
    simpa using this)
  rw [hf', eq_one_of_pow_eq_one_surface_atEveryPrime hGi X hn h3, map_one]

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

structure e3_Ext_atEveryPrime (T : PreAtEveryPrime A) (ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK) : Prop where
  inj : Function.Injective ac
  semi : ∀ (f : GaloisSemidirectProductAtEveryPrime A) (s : Qb p), ac f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (semidirectGaloisPartAtEveryPrime f s)
  cont : ∀ z : T.KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProductAtEveryPrime A, f.left ∈ N → semidirectGaloisPartAtEveryPrime f ∈ U → ac f z = z
  nat : ∀ (e : T.E) (z : T.KK), ac (e : GaloisSemidirectProductAtEveryPrime A) z = T.act e z
  opn : IsOpen (T.D : Set X.F)

def e3_Mv_atEveryPrime (T : PreAtEveryPrime A) (ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK) (d : X.F) (O O' : Place (Qb p) T.KK) : Prop :=
  ∀ z : T.KK, z ∈ O.1 ↔ ac (SemidirectProduct.inl d) z ∈ O'.1
variable {T : PreAtEveryPrime A} {ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK}

theorem e3_ac_mul_atEveryPrime (d d' : X.F) (z : T.KK) :
    ac (SemidirectProduct.inl (d * d')) z = ac (SemidirectProduct.inl d) (ac (SemidirectProduct.inl d') z) := by
  rw [map_mul, map_mul]; rfl

theorem e3_ac_one_atEveryPrime (z : T.KK) : ac (SemidirectProduct.inl (1 : X.F)) z = z := by
  rw [map_one, map_one]; rfl

theorem e3_ac_const_atEveryPrime (h : e3_Ext_atEveryPrime T ac) (d : X.F) (s : Qb p) :
    ac (SemidirectProduct.inl d) (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [h.semi]; rfl

theorem towerAction_eq_extendedAction_inl_atEveryPrime (h : e3_Ext_atEveryPrime T ac) {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd
  rw [Pre0AtEveryPrime.a, dif_pos hE]
  exact (h.nat ⟨_, hE⟩ z).symm

theorem e3_mv_mul_atEveryPrime {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : e3_Mv_atEveryPrime T ac d O' O'')
    (h2 : e3_Mv_atEveryPrime T ac d' O O') : e3_Mv_atEveryPrime T ac (d * d') O O'' := fun z => by
  rw [e3_ac_mul_atEveryPrime]; exact (h2 z).trans (h1 _)

theorem e3_mv_pow_atEveryPrime {d : X.F} {O : Place (Qb p) T.KK} (h1 : e3_Mv_atEveryPrime T ac d O O) (n : ℕ) :
    e3_Mv_atEveryPrime T ac (d ^ n) O O := by
  induction n with
  | zero => intro z; rw [pow_zero, e3_ac_one_atEveryPrime]
  | succ n ih => rw [pow_succ]; exact e3_mv_mul_atEveryPrime ih h1

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

structure e3_Crd_atEveryPrime (T : PreAtEveryPrime A) (ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK) (φ : RatFunc (Qb p) →ₐ[Qb p] T.KK) : Prop where
  fix : ∀ (d : X.F) (r : RatFunc (Qb p)), ac (SemidirectProduct.inl d) (φ r) = φ r
  fin : ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z
variable {T : PreAtEveryPrime A} {ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem e3_eq_inl_atEveryPrime {e : GaloisSemidirectProductAtEveryPrime A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

@[reducible] def towerOfExtendedActionAtEveryPrime (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) : Pre0AtEveryPrime A where
  KK := T.KK
  iF := T.iF
  iR := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => (φ.commutes s).symm
  E := ⊤
  act := ac.comp (⊤ : Subgroup (GaloisSemidirectProductAtEveryPrime A)).subtype
  faith := h.inj.comp Subtype.val_injective
  semi := fun e s => h.semi e s
  cont := fun z => by
    obtain ⟨N, U, h1, h2, h3⟩ := h.cont z
    exact ⟨N, U, h1, h2, fun e => h3 e⟩
  img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ =>
    ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e he r => by
    show ac e (φ r) = φ r
    rw [e3_eq_inl_atEveryPrime he]; exact hφ.fix _ r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := hφ.fin
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    rw [towerAction_eq_extendedAction_inl_atEveryPrime h hd.1]
    exact hz ⟨SemidirectProduct.inl d, trivial⟩ rfl

theorem e3_new_a_atEveryPrime (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) (d : X.F) (z : T.KK) :
    (towerOfExtendedActionAtEveryPrime h hφ).a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ (towerOfExtendedActionAtEveryPrime h hφ).E := trivial
  rw [Pre0AtEveryPrime.a, dif_pos hE]; rfl

theorem e3_free_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) (O : Place (Qb p) T.KK)
    (e : (⊤ : Subgroup (GaloisSemidirectProductAtEveryPrime A))) (he : (e : GaloisSemidirectProductAtEveryPrime A).right = 1) (hO : ∀ z, z ∈ O.1 ↔ ac e z ∈ O.1) : e = 1 := by
  have hd : e3_Mv_atEveryPrime T ac (e : GaloisSemidirectProductAtEveryPrime A).left O O := fun z => by rw [← e3_eq_inl_atEveryPrime he]; exact hO z
  obtain ⟨m, hm, hmD⟩ := e3_pow_mem h.opn (e : GaloisSemidirectProductAtEveryPrime A).left
  have hE : SemidirectProduct.inl ((e : GaloisSemidirectProductAtEveryPrime A).left ^ m) ∈ T.E := hmD
  have h1 := T.cusp O ⟨_, hE⟩ rfl fun z => by
    rw [← h.nat]; exact e3_mv_pow_atEveryPrime hd m z
  have h2 : (e : GaloisSemidirectProductAtEveryPrime A).left ^ m = 1 := e3_inl_inj_atEveryPrime ((congrArg Subtype.val h1).trans (map_one _).symm)
  exact Subtype.ext ((e3_eq_inl_atEveryPrime he).trans (by rw [eq_one_of_pow_eq_one_surface_atEveryPrime hGi X hm h2, map_one]; rfl))

@[reducible] def e3_new_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) : PreAtEveryPrime A where
  toPre0AtEveryPrime := towerOfExtendedActionAtEveryPrime h hφ
  ram := ⟨∅, fun O e he he1 hO => absurd (e3_free_atEveryPrime hGi h hφ O e he hO) he1⟩
  cusp := e3_free_atEveryPrime hGi h hφ

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_int_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem embedding_mem_subfield_of_coordinate_mem_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : io T.x ∈ G.C') (z : T.KK) : io z ∈ G.C' := by
  have hC := G.C'_alg
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ G.C' := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this, hio]; exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ G.C' := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int_atEveryPrime hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2
variable {T : PreAtEveryPrime A} {ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem differential_of_towerOfExtendedAction_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hPnt : Pnt_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} {w : X.F → ℂ_[p]} {g : T.KK}
    (hg : (towerOfExtendedActionAtEveryPrime h hφ).IsSplitFormOfHom V w g) : T.IsSplitFormOfHom V w (g * Dx (φ RatFunc.X)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {φ RatFunc.X}
  have hyL : io (φ RatFunc.X) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  have hyC : io (φ RatFunc.X) ∉ G.C' := fun k => hxC (embedding_mem_subfield_of_coordinate_mem_atEveryPrime hGal (towerOfExtendedActionAtEveryPrime h hφ) G io hio k T.x)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io q L' x1 F' hL' D' hio hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨⟨trivial, a1.2⟩, fun z => ?_⟩
    rw [e3_new_a_atEveryPrime, ← towerAction_eq_extendedAction_inl_atEveryPrime h a1.1]; exact a2 z⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (φ RatFunc.X)) = io (Dx (φ RatFunc.X)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (φ RatFunc.X)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  ring

theorem e3_tower_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hPnt : Pnt_Cut_atEveryPrime p) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p)
    (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ) (hT : T.Tower) :
    (e3_new_atEveryPrime hGi h hφ).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  refine ⟨V, hV, ?_⟩
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T V hV).2
  have key : ∀ g ∈ T.Frm V, ∃ g0 : T.KK, g0 ∈ (towerOfExtendedActionAtEveryPrime h hφ).Frm V ∧ g = g0 * Dx (φ RatFunc.X) := by
    rintro g ⟨w, hw, hg⟩
    have k := chosenDifferential_spec_atEveryPrime hGal hOm (e3_new_atEveryPrime hGi h hφ) hV hw
    refine ⟨_, ⟨w, hw, k⟩, ?_⟩
    rw [← chosenDifferential_eq_atEveryPrime hGal hOm T hV hw hg]
    exact chosenDifferential_eq_atEveryPrime hGal hOm T hV hw (differential_of_towerOfExtendedAction_atEveryPrime hGal hPnt h hφ Dx hDx k)
  have hle : T.SplitFormRatioField V ≤ (towerOfExtendedActionAtEveryPrime h hφ).SplitFormRatioField V := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨a, ha, rfl⟩ := key g hg
    obtain ⟨b, hb', rfl⟩ := key g' hg'
    by_cases hc : Dx (φ RatFunc.X) = 0
    · rw [hc, mul_zero, zero_div]; exact zero_mem _
    · rw [mul_div_mul_right _ _ hc]
      exact IntermediateField.subset_adjoin _ _ ⟨a, ha, b, hb', rfl⟩
  exact hle hz

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem semidirectConj_eq_atEveryPrime (f : GaloisSemidirectProductAtEveryPrime A) (v : X.F) : semidirectConj₃AtEveryPrime f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  simp [semidirectConj₃AtEveryPrime]

def openFixedSubfield₂AtEveryPrime {K : Type*} [Field K] (ψ : GaloisSemidirectProductAtEveryPrime A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProductAtEveryPrime A, f.left ∈ N → semidirectGaloisPartAtEveryPrime f ∈ U → ψ f z = z}
  zero_mem' := ⟨⊤, ⊤, isOpen_univ, isOpen_univ, fun f _ _ => map_zero _⟩
  one_mem' := ⟨⊤, ⊤, isOpen_univ, isOpen_univ, fun f _ _ => map_one _⟩
  add_mem' := by
    rintro a b ⟨N1, U1, hN1, hU1, h1⟩ ⟨N2, U2, hN2, hU2, h2⟩
    refine ⟨N1 ⊓ N2, U1 ⊓ U2, hN1.inter hN2, hU1.inter hU2, fun f hf hu => ?_⟩
    rw [map_add, h1 f hf.1 hu.1, h2 f hf.2 hu.2]
  mul_mem' := by
    rintro a b ⟨N1, U1, hN1, hU1, h1⟩ ⟨N2, U2, hN2, hU2, h2⟩
    refine ⟨N1 ⊓ N2, U1 ⊓ U2, hN1.inter hN2, hU1.inter hU2, fun f hf hu => ?_⟩
    rw [map_mul, h1 f hf.1 hu.1, h2 f hf.2 hu.2]
  neg_mem' := by
    rintro a ⟨N1, U1, hN1, hU1, h1⟩
    exact ⟨N1, U1, hN1, hU1, fun f hf hu => by rw [map_neg, h1 f hf hu]⟩
  inv_mem' := by
    rintro a ⟨N1, U1, hN1, hU1, h1⟩
    exact ⟨N1, U1, hN1, hU1, fun f hf hu => by rw [map_inv₀, h1 f hf hu]⟩

theorem e3_w_one_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_stabilising_subgroup_and_hom_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProductAtEveryPrime A, f.left ∈ V → semidirectGaloisPartAtEveryPrime f ∈ U →
      semidirectConjSubgroupAtEveryPrime f V = V ∧ Set.EqOn (e3_tr_atEveryPrime f w) w V := by
  obtain ⟨_, hadd, U, hU, hUw⟩ := hw
  refine ⟨U, hU, fun f hf hσ => ?_⟩
  have hgood : ∀ g : GaloisSemidirectProductAtEveryPrime A, g.left ∈ V → semidirectGaloisPartAtEveryPrime g ∈ U → ∀ v ∈ V, semidirectConj₃AtEveryPrime g v ∈ V := by
    intro g hg hgσ v hv
    rw [semidirectConj_eq_atEveryPrime]
    exact V.mul_mem (V.mul_mem hg (hUw g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : semidirectGaloisPartAtEveryPrime f⁻¹ ∈ U := by rw [semidirectGaloisPart_inv_atEveryPrime]; exact U.inv_mem hσ
  have hf' : (f⁻¹).left ∈ V := by
    rw [SemidirectProduct.inv_left]
    exact (hUw (f.right)⁻¹ (by simpa [semidirectGaloisPartAtEveryPrime] using hσ') _ (V.inv_mem hf)).1
  have hcV : semidirectConjSubgroupAtEveryPrime f V = V := by
    ext v
    rw [mem_semidirectConjSubgroup_atEveryPrime]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [semidirectConj_apply_inv_atEveryPrime] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : semidirectConj₃AtEveryPrime f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := semidirectConj₃AtEveryPrime f⁻¹ v
  have hv' : v = semidirectConj₃AtEveryPrime f y := (semidirectConj_apply_inv_atEveryPrime f v).symm
  have hρ := hUw f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one_atEveryPrime ⟨‹_›, hadd, U, hU, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (semidirectGaloisPartAtEveryPrime f) * semidirectGaloisPartAtEveryPrime f • w y = w v
  rw [hv', semidirectConj_eq_atEveryPrime, hsplit, hρ.2]

theorem e3_cont_atEveryPrime (H : e3_Hyp_atEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hB : T.HasOpenTowerGroup) (z : T.KK) :
    z ∈ openFixedSubfield₂AtEveryPrime (fun f => e3_ψ_atEveryPrime H T hT hB f) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₃_atEveryPrime H.gal H.om T hV] at hz
  let S := openFixedSubfield₂AtEveryPrime (fun f => e3_ψ_atEveryPrime H T hT hB f)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    rw [(e3_ψ_good_atEveryPrime H T hT hB f).1]
    congr 1
  have hle : IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_stabilising_subgroup_and_hom_atEveryPrime hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_stabilising_subgroup_and_hom_atEveryPrime hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    rw [(e3_ψ_good_atEveryPrime H T hT hB f).2 V hV w hw w' hw', (h1 f hf hσ.1).1, chosenDifferentialRatioAtEveryPrime, chosenDifferentialRatioAtEveryPrime,
      chosenDifferential_congr_atEveryPrime T.toPre0AtEveryPrime (h1 f hf hσ.1).2, chosenDifferential_congr_atEveryPrime T.toPre0AtEveryPrime (h2 f hf hσ.2).2]
  exact hle hz

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_coordinate_of_extendedAction₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : PreAtEveryPrime A} {ac : GaloisSemidirectProductAtEveryPrime A →* RingAut T.KK} (h : e3_Ext_atEveryPrime T ac) :
    ∃ φ, e3_Crd_atEveryPrime T ac φ := by
  have hfd := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime (V := ⊤) isOpen_univ
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  have hq := Subgroup.quotient_finite_of_isOpen T.D h.opn
  have hfin : (Set.range fun d : X.F => (ac.comp SemidirectProduct.inl) d T.x).Finite := by
    refine (Set.finite_range fun c : X.F ⧸ T.D => ac (SemidirectProduct.inl c.out) T.x).subset ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul T.D d
    refine ⟨(d : X.F ⧸ T.D), ?_⟩
    show ac (SemidirectProduct.inl (d : X.F ⧸ T.D).out) T.x = ac (SemidirectProduct.inl d) T.x
    rw [hu, e3_ac_mul_atEveryPrime, ← towerAction_eq_extendedAction_inl_atEveryPrime h u.2]
    congr 1
    exact (T.M ⊤).algebraMap_mem RatFunc.X u ⟨u.2, trivial⟩
  obtain ⟨y, hy, hyf⟩ := e3_fixed_tr (K := Qb p) (ac.comp SemidirectProduct.inl) T.x hx hfin
  have hyM : y ∈ T.M ⊤ := fun d hd => by rw [towerAction_eq_extendedAction_inl_atEveryPrime h hd.1]; exact hyf d
  obtain ⟨φ, hφ, hB⟩ := e3_coord (T.M ⊤) y hyM hy
  refine ⟨φ, fun d r => ?_, hB⟩
  have e := ratFunc_ringHom_ext_const_X ((ac (SemidirectProduct.inl d) : T.KK →+* T.KK).comp (φ : RatFunc (Qb p) →+* T.KK))
    (φ : RatFunc (Qb p) →+* T.KK)
    (fun c => by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [φ.commutes]; exact e3_ac_const_atEveryPrime h d c)
    (by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [hφ]; exact hyf d)
  exact congrArg (fun ψ : RatFunc (Qb p) →+* T.KK => ψ r) e

variable (p) in
theorem existsFullTower_of_conjugation_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hPnt : Pnt_Cut_atEveryPrime p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) : ExistsFullTowerAtEveryPrime p := by
  rintro X A ⟨T, hT, hB⟩ h82
  have H : e3_Hyp_atEveryPrime X A := ⟨hGal, hOm, hConj, h82⟩
  have h : e3_Ext_atEveryPrime T (e3_act_atEveryPrime H T hT hB) :=
    ⟨e3_faith_atEveryPrime H hGi T hT hB, fun f => (e3_ψ_good_atEveryPrime H T hT hB f).1, e3_cont_atEveryPrime H T hT hB,
      fun e z => congrArg (fun ψ : T.KK →+* T.KK => ψ z) (e3_nat_atEveryPrime H T hT hB e), hB⟩
  obtain ⟨φ, hφ⟩ := exists_coordinate_of_extendedAction₂_atEveryPrime hGal h
  exact ⟨e3_new_atEveryPrime hGi h hφ, rfl, e3_tower_atEveryPrime hGal hOm hPnt hGi h hφ hT⟩

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements

end

theorem AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_E83_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.ExistsFullTowerAtEveryPrime p :=
  AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.existsFullTower_of_conjugation_atEveryPrime p (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt_atEveryPrime p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal_atEveryPrime p)
    (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om_atEveryPrime p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj_atEveryPrime p)
