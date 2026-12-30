import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Conjugation

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g iT n x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base.mk (inj)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base.mk
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.TowerGaloisElements₂
export _root_.AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives (om)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.TowerGaloisElements₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3 (eq_one_of_pow_eq_one_surface)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (e3_chi_mul e3_chi_one e3_coord e3_fixed_tr e3_gl homogenizeRatios homogenizeRatios_eval homogenizeRatios_hom e3_pow_mem ratFunc_ringHom_ext_const_X e3_smul_chi e3_smul_mul)
export _root_.AbsoluteGrothendieck.CrossedProductTowers.E3 (galois_smul_mul_padicComplex e3_smul_one)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Crd
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Crd
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Ext
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Ext
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Hyp
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_Hyp
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_ψ
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.e3_ψ
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary


section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
abbrev semidirectGaloisPart (f : GaloisSemidirectProduct A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def semidirectConj₃ (f : GaloisSemidirectProduct A) (v : X.F) : X.F := (f * SemidirectProduct.inl v * f⁻¹).left

theorem e3_inl_inj : Function.Injective (SemidirectProduct.inl : X.F →* GaloisSemidirectProduct A) :=
  SemidirectProduct.inl_injective

theorem inl_semidirectConj (f : GaloisSemidirectProduct A) (v : X.F) :
    SemidirectProduct.inl (semidirectConj₃ f v) = f * SemidirectProduct.inl v * f⁻¹ := by
  apply SemidirectProduct.ext
  · simp [semidirectConj₃]
  · simp [semidirectConj₃]

theorem semidirectConj_mul (f g : GaloisSemidirectProduct A) (v : X.F) : semidirectConj₃ (f * g) v = semidirectConj₃ f (semidirectConj₃ g v) := by
  apply e3_inl_inj
  rw [inl_semidirectConj, inl_semidirectConj, inl_semidirectConj]; simp only [mul_inv_rev, mul_assoc]

theorem semidirectConj_one (v : X.F) : semidirectConj₃ (1 : GaloisSemidirectProduct A) v = v := by
  apply e3_inl_inj
  rw [inl_semidirectConj]; simp

theorem semidirectConj_inv_apply (f : GaloisSemidirectProduct A) (v : X.F) : semidirectConj₃ f⁻¹ (semidirectConj₃ f v) = v := by
  rw [← semidirectConj_mul, inv_mul_cancel, semidirectConj_one]

theorem semidirectConj_apply_inv (f : GaloisSemidirectProduct A) (v : X.F) : semidirectConj₃ f (semidirectConj₃ f⁻¹ v) = v := by
  rw [← semidirectConj_mul, mul_inv_cancel, semidirectConj_one]

def semidirectConjOnKernel (f : GaloisSemidirectProduct A) : X.F →* X.F where
  toFun := semidirectConj₃ f
  map_one' := by
    apply e3_inl_inj
    rw [inl_semidirectConj]; simp
  map_mul' a b := by
    apply e3_inl_inj
    rw [inl_semidirectConj, map_mul, map_mul, inl_semidirectConj, inl_semidirectConj]; simp only [mul_assoc, inv_mul_cancel_left]

def semidirectConjSubgroup (f : GaloisSemidirectProduct A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernel f⁻¹)

theorem mem_semidirectConjSubgroup (f : GaloisSemidirectProduct A) (V : Subgroup X.F) (v : X.F) : v ∈ semidirectConjSubgroup f V ↔ semidirectConj₃ f⁻¹ v ∈ V := Iff.rfl

theorem semidirectConjSubgroup_mul (f g : GaloisSemidirectProduct A) (V : Subgroup X.F) : semidirectConjSubgroup (f * g) V = semidirectConjSubgroup f (semidirectConjSubgroup g V) := by
  ext v; simp only [mem_semidirectConjSubgroup, mul_inv_rev, semidirectConj_mul]

theorem semidirectConjSubgroup_one (V : Subgroup X.F) : semidirectConjSubgroup (1 : GaloisSemidirectProduct A) V = V := by
  ext v; simp only [mem_semidirectConjSubgroup, inv_one, semidirectConj_one]

def e3_tr (f : GaloisSemidirectProduct A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (semidirectGaloisPart f) * semidirectGaloisPart f • w (semidirectConj₃ f⁻¹ v)

theorem e3_tr_cond (f : GaloisSemidirectProduct A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹) :
    (v' ∈ semidirectConjSubgroup f V ↔ v ∈ V) ∧ e3_tr f w v' = chi p (semidirectGaloisPart f) * semidirectGaloisPart f • w v := by
  have hv : semidirectConj₃ f v = v' := e3_inl_inj (by rw [inl_semidirectConj, h])
  subst hv
  simp only [mem_semidirectConjSubgroup, semidirectConj_inv_apply, e3_tr, and_self]

open Classical in
def chosenDifferential (T : Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsSplitFormOfHom V w g then h.choose else 0

def chosenDifferentialRatio (T : Pre0 A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := chosenDifferential T V w / chosenDifferential T V w'

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_fd (hGal : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem chosenDifferential_spec (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) : T.IsSplitFormOfHom V w (chosenDifferential T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsSplitFormOfHom V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [chosenDifferential, dif_pos he]; exact he.choose_spec

theorem chosenDifferential_eq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {g : T.KK} (hg : T.IsSplitFormOfHom V w g) :
    chosenDifferential T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (chosenDifferential_spec hGal hOm T hV hw) hg

theorem e3_res (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SplitWeightOneHoms A V) : w ∈ SplitWeightOneHoms A V' ∧ chosenDifferential T.toPre0 V' w = chosenDifferential T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (chosenDifferential_spec hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, chosenDifferential_eq hGal hOm T hV' h.1 h.2⟩

theorem differential_congr_iff (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsSplitFormOfHom V w g ↔ T.IsSplitFormOfHom V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem chosenDifferential_congr (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    chosenDifferential T V w = chosenDifferential T V w' := by
  have hh : T.IsSplitFormOfHom V w = T.IsSplitFormOfHom V w' := funext fun g => propext (differential_congr_iff T h g)
  rw [chosenDifferential, chosenDifferential, hh]

def e3_S (T : Pre0 A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ SplitWeightOneHoms A V, ∃ w' ∈ SplitWeightOneHoms A V, z = chosenDifferentialRatio T V w w'}

theorem ratioField_eq_adjoin₃ (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.SplitFormRatioField V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.SplitFormRatioField
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [chosenDifferentialRatio, chosenDifferential_eq hGal hOm T hV hw hg, chosenDifferential_eq hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, chosenDifferential_spec hGal hOm T hV hw⟩, _, ⟨w', hw', chosenDifferential_spec hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
noncomputable section
open MvPolynomial
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def e3_I (T : Pre0 A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ SplitWeightOneHoms A i.1 ∧ i.2.2 ∈ SplitWeightOneHoms A i.1 ∧ chosenDifferential T i.1 i.2.2 ≠ 0}

def e3_ι (T T' : Pre0 A) (i : e3_I T) : T'.KK := chosenDifferentialRatio T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameLevelCurve T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ SplitWeightOneHoms A W) :
    chosenDifferential T.toPre0 W u = 0 ↔ chosenDifferential T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![chosenDifferential T.toPre0 W u] ![chosenDifferential T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, chosenDifferential_spec hGal hOm T hW hu, chosenDifferential_spec hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameLevelCurve T'.toPre0 W)
    (P : MvPolynomial (e3_I T.toPre0) (Qb p)) :
    aeval (e3_ι T.toPre0 T.toPre0) P = 0 ↔ aeval (e3_ι T.toPre0 T'.toPre0) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SplitWeightOneHoms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SplitWeightOneHoms A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => chosenDifferential T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => chosenDifferential T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => chosenDifferential T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => chosenDifferential T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show chosenDifferential T.toPre0 W (u' j) ≠ 0
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, chosenDifferentialRatio, a, b, u, u']
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, chosenDifferentialRatio, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SplitWeightOneHoms A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SplitWeightOneHoms A (f j).1.1 := (f j).2.2.2.1
    rw [(e3_res hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (e3_res hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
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
      · exact ⟨hu j, chosenDifferential_spec hGal hOm T hW (hu j), chosenDifferential_spec hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, chosenDifferential_spec hGal hOm T hW (hu' j), chosenDifferential_spec hGal hOm T' hW (hu' j)⟩)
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
noncomputable section
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem semidirectGaloisPart_mul (f g : GaloisSemidirectProduct A) : semidirectGaloisPart (f * g) = semidirectGaloisPart f * semidirectGaloisPart g := by
  simp [semidirectGaloisPart]

theorem semidirectGaloisPart_inv (f : GaloisSemidirectProduct A) : semidirectGaloisPart f⁻¹ = (semidirectGaloisPart f)⁻¹ := by
  simp [semidirectGaloisPart]

theorem semidirectGaloisPart_one : semidirectGaloisPart (1 : GaloisSemidirectProduct A) = 1 := by
  simp [semidirectGaloisPart]

theorem e3_tr_mul (f g : GaloisSemidirectProduct A) (w : X.F → ℂ_[p]) : e3_tr (f * g) w = e3_tr f (e3_tr g w) := by
  funext v
  simp only [e3_tr, mul_inv_rev, semidirectConj_mul, semidirectGaloisPart_mul, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (semidirectGaloisPart f) (chi p (semidirectGaloisPart g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one (w : X.F → ℂ_[p]) : e3_tr (1 : GaloisSemidirectProduct A) w = w := by
  funext v
  simp only [e3_tr, inv_one, semidirectConj_one, semidirectGaloisPart_one, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv (f : GaloisSemidirectProduct A) (w : X.F → ℂ_[p]) : e3_tr f⁻¹ (e3_tr f w) = w := by
  rw [← e3_tr_mul, inv_mul_cancel, e3_tr_one]

theorem semidirectConjSubgroup_inv_apply (f : GaloisSemidirectProduct A) (V : Subgroup X.F) : semidirectConjSubgroup f⁻¹ (semidirectConjSubgroup f V) = V := by
  rw [← semidirectConjSubgroup_mul, inv_mul_cancel, semidirectConjSubgroup_one]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
def e3_Good (T : Pre0 A) (f : GaloisSemidirectProduct A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (semidirectGaloisPart f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SplitWeightOneHoms A V, ∀ w' ∈ SplitWeightOneHoms A V,
    ψ (chosenDifferentialRatio T V w w') = chosenDifferentialRatio T (semidirectConjSubgroup f V) (e3_tr f w) (e3_tr f w')

theorem e3_S_le (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : chosenDifferential T.toPre0 V w' = 0
  · rw [chosenDifferentialRatio, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₃ hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le hGal hOm T hV)) hz

theorem e3_theta (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameLevelCurve T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SplitWeightOneHoms A V, ∀ u' ∈ SplitWeightOneHoms A V,
        θ (chosenDifferentialRatio T.toPre0 V u u') = chosenDifferentialRatio T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (e3_rel hGal hOm T T' hgood P).1) (fun P => (e3_rel hGal hOm T T' hgood P).2)
    (e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : chosenDifferential T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res hGal hOm T hV hW hWV hu'
    have r2 := e3_res hGal hOm T' hV hW hWV hu'
    have h' : chosenDifferential T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [chosenDifferentialRatio, chosenDifferentialRatio, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem (hConj : ConjugationStatement p) (T : Pre A) (f : GaloisSemidirectProduct A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) :
    IsOpen (semidirectConjSubgroup f V : Set X.F) ∧ e3_tr f w ∈ SplitWeightOneHoms A (semidirectConjSubgroup f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (semidirectConjSubgroup f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

theorem e3_ex (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (hConj : ConjugationStatement p) (T : Pre A) (hT : T.Tower)
    (hB : T.HasOpenTowerGroup) (h82 : OpenTowersSameCurves₂ A) (f : GaloisSemidirectProduct A) : ∃ ψ : T.KK →+* T.KK, e3_Good T.toPre0 f ψ := by
  obtain ⟨T', φ, hφs, -, -, -, hφOm, hT', hB'⟩ := hConj X A T f⁻¹
  obtain ⟨θ, hθs, hθ⟩ := e3_theta hGal hOm T T' hT (h82 T T' hT hB (hT' hT) (hB' hB))
  have key : ∀ {V : Subgroup X.F}, IsOpen (V : Set X.F) → ∀ u ∈ SplitWeightOneHoms A V,
      chosenDifferential T'.toPre0 V u = φ (chosenDifferential T.toPre0 (semidirectConjSubgroup f V) (e3_tr f u)) := by
    intro V hV u hu
    obtain ⟨hV0, hu0⟩ := isOpen_conj_and_conj_form_mem hConj T f hV hu
    have h := hφOm (semidirectConjSubgroup f V) V (e3_tr f u) u hV0 (fun v v' hv => by
      have k := e3_tr_cond f⁻¹ (semidirectConjSubgroup f V) (e3_tr f u) v v' hv
      rwa [semidirectConjSubgroup_inv_apply, e3_tr_inv] at k)
    exact chosenDifferential_eq hGal hOm T' hV hu ((h.2.2 _).2 (chosenDifferential_spec hGal hOm T hV0 hu0))
  refine ⟨φ.symm.toRingHom.comp θ, fun s => ?_, fun V hV w hw w' hw' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, hφs]
    show _ = algebraMap (Qb p) T'.KK (semidirectGaloisPart f⁻¹ (semidirectGaloisPart f s))
    rw [semidirectGaloisPart_inv]
    congr 1
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV w hw w' hw', chosenDifferentialRatio, key hV w hw, key hV w' hw', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
structure e3_Hyp (X : Base p) (A : Arith X) : Prop where
  gal : GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  conj : ConjugationStatement p
  s82 : OpenTowersSameCurves₂ A

theorem e3_uniq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ SplitWeightOneHoms A V, ∀ w' ∈ SplitWeightOneHoms A V,
      ψ1 (chosenDifferentialRatio T.toPre0 V w w') = ψ2 (chosenDifferentialRatio T.toPre0 V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

section
variable (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.HasOpenTowerGroup)
def e3_ψ (f : GaloisSemidirectProduct A) : T.KK →+* T.KK := (e3_ex H.gal H.om H.conj T hT hB H.s82 f).choose

theorem e3_ψ_good (f : GaloisSemidirectProduct A) : e3_Good T.toPre0 f (e3_ψ H T hT hB f) :=
  (e3_ex H.gal H.om H.conj T hT hB H.s82 f).choose_spec

theorem e3_ψ_mul (f g : GaloisSemidirectProduct A) : e3_ψ H T hT hB (f * g) = (e3_ψ H T hT hB f).comp (e3_ψ H T hT hB g) := by
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [RingHom.comp_apply, (e3_ψ_good H T hT hB g).1, (e3_ψ_good H T hT hB f).1, (e3_ψ_good H T hT hB _).1,
      semidirectGaloisPart_mul, AlgEquiv.mul_apply]
  · intro V hV w hw w' hw'
    obtain ⟨hV1, hw1⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw
    obtain ⟨-, hw1'⟩ := isOpen_conj_and_conj_form_mem H.conj T g hV hw'
    rw [RingHom.comp_apply, (e3_ψ_good H T hT hB g).2 V hV w hw w' hw',
      (e3_ψ_good H T hT hB f).2 _ hV1 _ hw1 _ hw1', (e3_ψ_good H T hT hB _).2 V hV w hw w' hw',
      semidirectConjSubgroup_mul, e3_tr_mul, e3_tr_mul]

theorem e3_ψ_one : e3_ψ H T hT hB 1 = RingHom.id T.KK := by
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good H T hT hB 1).1, semidirectGaloisPart_one]; rfl
  · intro V hV w hw w' hw'
    rw [(e3_ψ_good H T hT hB 1).2 V hV w hw w' hw', semidirectConjSubgroup_one, e3_tr_one, e3_tr_one]; rfl

def e3_aut (f : GaloisSemidirectProduct A) : RingAut T.KK :=
  RingEquiv.ofRingHom (e3_ψ H T hT hB f) (e3_ψ H T hT hB f⁻¹)
    (by rw [← e3_ψ_mul, mul_inv_cancel, e3_ψ_one]) (by rw [← e3_ψ_mul, inv_mul_cancel, e3_ψ_one])

theorem e3_aut_apply (f : GaloisSemidirectProduct A) (z : T.KK) : e3_aut H T hT hB f z = e3_ψ H T hT hB f z := rfl

def e3_act : GaloisSemidirectProduct A →* RingAut T.KK where
  toFun := e3_aut H T hT hB
  map_one' := by
    ext z; rw [e3_aut_apply, e3_ψ_one]; rfl
  map_mul' f g := by
    ext z
    rw [e3_aut_apply, e3_ψ_mul]; rfl

theorem e3_act_apply (f : GaloisSemidirectProduct A) (z : T.KK) : e3_act H T hT hB f z = e3_ψ H T hT hB f z := rfl

end
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem chosenDifferential_semidirectConjSubgroup (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) (hV' : IsOpen (semidirectConjSubgroup (e : GaloisSemidirectProduct A) V : Set X.F)) :
    chosenDifferential T.toPre0 (semidirectConjSubgroup (e : GaloisSemidirectProduct A) V) (e3_tr (e : GaloisSemidirectProduct A) w) =
      T.act e (chosenDifferential T.toPre0 V w) * Dx (T.act e T.x) := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (chosenDifferential_spec hGal hOm T hV hw)).2.2.2.2 e (semidirectConjSubgroup (e : GaloisSemidirectProduct A) V)
    (e3_tr (e : GaloisSemidirectProduct A) w) Dx hDx (fun v v' hv => e3_tr_cond (e : GaloisSemidirectProduct A) V w v v' hv)
  exact chosenDifferential_eq hGal hOm T hV' h.1 h.2

theorem e3_nat (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.HasOpenTowerGroup) (e : T.E) :
    e3_ψ H T hT hB (e : GaloisSemidirectProduct A) = (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd H.gal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good H T hT hB _).1]
    exact (T.semi e s).symm
  · intro V hV w hw w' hw'
    obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : GaloisSemidirectProduct A) hV hw
    obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : GaloisSemidirectProduct A) hV hw'
    rw [(e3_ψ_good H T hT hB _).2 V hV w hw w' hw']
    show _ = T.act e _
    rw [chosenDifferentialRatio, chosenDifferentialRatio, chosenDifferential_semidirectConjSubgroup H.gal H.om T e Dx hDx hV hw hV', chosenDifferential_semidirectConjSubgroup H.gal H.om T e Dx hDx hV hw' hV']
    by_cases hb : chosenDifferential T.toPre0 V w' = 0
    · rw [hb, div_zero, map_zero, zero_mul, div_zero]
    · have hc : Dx (T.act e T.x) ≠ 0 := by
        intro hc
        apply hb
        have k := chosenDifferential_semidirectConjSubgroup H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
          rw [InvMemClass.coe_inv, semidirectConjSubgroup_inv_apply]; exact hV)
        rw [InvMemClass.coe_inv, semidirectConjSubgroup_inv_apply, e3_tr_inv, chosenDifferential_semidirectConjSubgroup H.gal H.om T e Dx hDx hV hw' hV', hc,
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
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem e3_faith (H : e3_Hyp X A) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (T : Pre A) (hT : T.Tower)
    (hB : T.HasOpenTowerGroup) : Function.Injective (e3_act H T hT hB) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hid : ∀ z, e3_ψ H T hT hB f z = z := fun z => by
    rw [← e3_act_apply, hf]; rfl
  have hσ : ∀ s : Qb p, semidirectGaloisPart f s = s := fun s => by
    apply (algebraMap (Qb p) T.KK).injective
    rw [← (e3_ψ_good H T hT hB f).1, hid]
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
    have k := congrArg (fun φ : T.KK →+* T.KK => φ z) (e3_nat H T hT hB ⟨_, hE⟩)
    simp only at k
    change T.act ⟨_, hE⟩ z = z
    have k' : T.act ⟨_, hE⟩ z = e3_ψ H T hT hB (SemidirectProduct.inl (d ^ n)) z := k.symm
    rw [k', ← e3_act_apply, map_pow, ← hf', map_pow, hf, one_pow]; rfl
  have h2 : (⟨_, hE⟩ : T.E) = 1 := T.faith (h1.trans (map_one _).symm)
  have h3 : d ^ n = 1 := e3_inl_inj (by
    have := congrArg Subtype.val h2
    simpa using this)
  rw [hf', eq_one_of_pow_eq_one_surface hGi X hn h3, map_one]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
structure e3_Ext (T : Pre A) (ac : GaloisSemidirectProduct A →* RingAut T.KK) : Prop where
  inj : Function.Injective ac
  semi : ∀ (f : GaloisSemidirectProduct A) (s : Qb p), ac f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (semidirectGaloisPart f s)
  cont : ∀ z : T.KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProduct A, f.left ∈ N → semidirectGaloisPart f ∈ U → ac f z = z
  nat : ∀ (e : T.E) (z : T.KK), ac (e : GaloisSemidirectProduct A) z = T.act e z
  opn : IsOpen (T.D : Set X.F)

def e3_Mv (T : Pre A) (ac : GaloisSemidirectProduct A →* RingAut T.KK) (d : X.F) (O O' : Place (Qb p) T.KK) : Prop :=
  ∀ z : T.KK, z ∈ O.1 ↔ ac (SemidirectProduct.inl d) z ∈ O'.1

variable {T : Pre A} {ac : GaloisSemidirectProduct A →* RingAut T.KK}
theorem e3_ac_mul (d d' : X.F) (z : T.KK) :
    ac (SemidirectProduct.inl (d * d')) z = ac (SemidirectProduct.inl d) (ac (SemidirectProduct.inl d') z) := by
  rw [map_mul, map_mul]; rfl

theorem e3_ac_one (z : T.KK) : ac (SemidirectProduct.inl (1 : X.F)) z = z := by
  rw [map_one, map_one]; rfl

theorem e3_ac_const (h : e3_Ext T ac) (d : X.F) (s : Qb p) :
    ac (SemidirectProduct.inl d) (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [h.semi]; rfl

theorem towerAction_eq_extendedAction_inl (h : e3_Ext T ac) {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd
  rw [Pre0.a, dif_pos hE]
  exact (h.nat ⟨_, hE⟩ z).symm

theorem e3_mv_mul {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : e3_Mv T ac d O' O'')
    (h2 : e3_Mv T ac d' O O') : e3_Mv T ac (d * d') O O'' := fun z => by
  rw [e3_ac_mul]; exact (h2 z).trans (h1 _)

theorem e3_mv_pow {d : X.F} {O : Place (Qb p) T.KK} (h1 : e3_Mv T ac d O O) (n : ℕ) :
    e3_Mv T ac (d ^ n) O O := by
  induction n with
  | zero => intro z; rw [pow_zero, e3_ac_one]
  | succ n ih => rw [pow_succ]; exact e3_mv_mul ih h1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
variable {T : Pre A} {ac : GaloisSemidirectProduct A →* RingAut T.KK}
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
structure e3_Crd (T : Pre A) (ac : GaloisSemidirectProduct A →* RingAut T.KK) (φ : RatFunc (Qb p) →ₐ[Qb p] T.KK) : Prop where
  fix : ∀ (d : X.F) (r : RatFunc (Qb p)), ac (SemidirectProduct.inl d) (φ r) = φ r
  fin : ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z

variable {T : Pre A} {ac : GaloisSemidirectProduct A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}
theorem e3_eq_inl {e : GaloisSemidirectProduct A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

@[reducible] def towerOfExtendedAction (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) : Pre0 A where
  KK := T.KK
  iF := T.iF
  iR := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => (φ.commutes s).symm
  E := ⊤
  act := ac.comp (⊤ : Subgroup (GaloisSemidirectProduct A)).subtype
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
    rw [e3_eq_inl he]; exact hφ.fix _ r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (φ : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := hφ.fin
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    rw [towerAction_eq_extendedAction_inl h hd.1]
    exact hz ⟨SemidirectProduct.inl d, trivial⟩ rfl

theorem e3_new_a (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) (d : X.F) (z : T.KK) :
    (towerOfExtendedAction h hφ).a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ (towerOfExtendedAction h hφ).E := trivial
  rw [Pre0.a, dif_pos hE]; rfl

theorem e3_free (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) (O : Place (Qb p) T.KK)
    (e : (⊤ : Subgroup (GaloisSemidirectProduct A))) (he : (e : GaloisSemidirectProduct A).right = 1) (hO : ∀ z, z ∈ O.1 ↔ ac e z ∈ O.1) : e = 1 := by
  have hd : e3_Mv T ac (e : GaloisSemidirectProduct A).left O O := fun z => by rw [← e3_eq_inl he]; exact hO z
  obtain ⟨m, hm, hmD⟩ := e3_pow_mem h.opn (e : GaloisSemidirectProduct A).left
  have hE : SemidirectProduct.inl ((e : GaloisSemidirectProduct A).left ^ m) ∈ T.E := hmD
  have h1 := T.cusp O ⟨_, hE⟩ rfl fun z => by
    rw [← h.nat]; exact e3_mv_pow hd m z
  have h2 : (e : GaloisSemidirectProduct A).left ^ m = 1 := e3_inl_inj ((congrArg Subtype.val h1).trans (map_one _).symm)
  exact Subtype.ext ((e3_eq_inl he).trans (by rw [eq_one_of_pow_eq_one_surface hGi X hm h2, map_one]; rfl))

@[reducible] def e3_new (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) : Pre A where
  toPre0 := towerOfExtendedAction h hφ
  ram := ⟨∅, fun O e he he1 hO => absurd (e3_free hGi h hφ O e he hO) he1⟩
  cusp := e3_free hGi h hφ

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem e3_int (hGal : GaloisTheoryStatement p) (T : Pre0 A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem embedding_mem_subfield_of_coordinate_mem (hGal : GaloisTheoryStatement p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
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
  obtain ⟨q, hqm, hq⟩ := e3_int hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2

variable {T : Pre A} {ac : GaloisSemidirectProduct A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}
theorem differential_of_towerOfExtendedAction (hGal : GaloisTheoryStatement p) (hPnt : Pnt_Cut p) (h : e3_Ext T ac) (hφ : e3_Crd T ac φ)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} {w : X.F → ℂ_[p]} {g : T.KK}
    (hg : (towerOfExtendedAction h hφ).IsSplitFormOfHom V w g) : T.IsSplitFormOfHom V w (g * Dx (φ RatFunc.X)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((hPnt X A T.toPre0).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {φ RatFunc.X}
  have hyL : io (φ RatFunc.X) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((hPnt X A T.toPre0).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  have hyC : io (φ RatFunc.X) ∉ G.C' := fun k => hxC (embedding_mem_subfield_of_coordinate_mem hGal (towerOfExtendedAction h hφ) G io hio k T.x)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io q L' x1 F' hL' D' hio hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨⟨trivial, a1.2⟩, fun z => ?_⟩
    rw [e3_new_a, ← towerAction_eq_extendedAction_inl h a1.1]; exact a2 z⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (φ RatFunc.X)) = io (Dx (φ RatFunc.X)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (φ RatFunc.X)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  ring

theorem e3_tower (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (hPnt : Pnt_Cut p) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p)
    (h : e3_Ext T ac) (hφ : e3_Crd T ac φ) (hT : T.Tower) :
    (e3_new hGi h hφ).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  refine ⟨V, hV, ?_⟩
  have := e3_fd hGal T.toPre0 hV
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T V hV).2
  have key : ∀ g ∈ T.Frm V, ∃ g0 : T.KK, g0 ∈ (towerOfExtendedAction h hφ).Frm V ∧ g = g0 * Dx (φ RatFunc.X) := by
    rintro g ⟨w, hw, hg⟩
    have k := chosenDifferential_spec hGal hOm (e3_new hGi h hφ) hV hw
    refine ⟨_, ⟨w, hw, k⟩, ?_⟩
    rw [← chosenDifferential_eq hGal hOm T hV hw hg]
    exact chosenDifferential_eq hGal hOm T hV hw (differential_of_towerOfExtendedAction hGal hPnt h hφ Dx hDx k)
  have hle : T.SplitFormRatioField V ≤ (towerOfExtendedAction h hφ).SplitFormRatioField V := by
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
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem semidirectConj_eq (f : GaloisSemidirectProduct A) (v : X.F) : semidirectConj₃ f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  simp [semidirectConj₃]

def openFixedSubfield₂ {K : Type*} [Field K] (ψ : GaloisSemidirectProduct A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProduct A, f.left ∈ N → semidirectGaloisPart f ∈ U → ψ f z = z}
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

theorem e3_w_one {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_stabilising_subgroup_and_hom {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GaloisSemidirectProduct A, f.left ∈ V → semidirectGaloisPart f ∈ U →
      semidirectConjSubgroup f V = V ∧ Set.EqOn (e3_tr f w) w V := by
  obtain ⟨_, hadd, U, hU, hUw⟩ := hw
  refine ⟨U, hU, fun f hf hσ => ?_⟩
  have hgood : ∀ g : GaloisSemidirectProduct A, g.left ∈ V → semidirectGaloisPart g ∈ U → ∀ v ∈ V, semidirectConj₃ g v ∈ V := by
    intro g hg hgσ v hv
    rw [semidirectConj_eq]
    exact V.mul_mem (V.mul_mem hg (hUw g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : semidirectGaloisPart f⁻¹ ∈ U := by rw [semidirectGaloisPart_inv]; exact U.inv_mem hσ
  have hf' : (f⁻¹).left ∈ V := by
    rw [SemidirectProduct.inv_left]
    exact (hUw (f.right)⁻¹ (by simpa [semidirectGaloisPart] using hσ') _ (V.inv_mem hf)).1
  have hcV : semidirectConjSubgroup f V = V := by
    ext v
    rw [mem_semidirectConjSubgroup]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [semidirectConj_apply_inv] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : semidirectConj₃ f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := semidirectConj₃ f⁻¹ v
  have hv' : v = semidirectConj₃ f y := (semidirectConj_apply_inv f v).symm
  have hρ := hUw f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one ⟨‹_›, hadd, U, hU, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (semidirectGaloisPart f) * semidirectGaloisPart f • w y = w v
  rw [hv', semidirectConj_eq, hsplit, hρ.2]

theorem e3_cont (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.HasOpenTowerGroup) (z : T.KK) :
    z ∈ openFixedSubfield₂ (fun f => e3_ψ H T hT hB f) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [ratioField_eq_adjoin₃ H.gal H.om T hV] at hz
  let S := openFixedSubfield₂ (fun f => e3_ψ H T hT hB f)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    rw [(e3_ψ_good H T hT hB f).1]
    congr 1
  have hle : IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_stabilising_subgroup_and_hom hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_stabilising_subgroup_and_hom hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    rw [(e3_ψ_good H T hT hB f).2 V hV w hw w' hw', (h1 f hf hσ.1).1, chosenDifferentialRatio, chosenDifferentialRatio,
      chosenDifferential_congr T.toPre0 (h1 f hf hσ.1).2, chosenDifferential_congr T.toPre0 (h2 f hf hσ.2).2]
  exact hle hz

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
noncomputable section
open Polynomial IntermediateField
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

section
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem exists_coordinate_of_extendedAction₂ (hGal : GaloisTheoryStatement p) {T : Pre A} {ac : GaloisSemidirectProduct A →* RingAut T.KK} (h : e3_Ext T ac) :
    ∃ φ, e3_Crd T ac φ := by
  have hfd := e3_fd hGal T.toPre0 (V := ⊤) isOpen_univ
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  have hq := Subgroup.quotient_finite_of_isOpen T.D h.opn
  have hfin : (Set.range fun d : X.F => (ac.comp SemidirectProduct.inl) d T.x).Finite := by
    refine (Set.finite_range fun c : X.F ⧸ T.D => ac (SemidirectProduct.inl c.out) T.x).subset ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul T.D d
    refine ⟨(d : X.F ⧸ T.D), ?_⟩
    show ac (SemidirectProduct.inl (d : X.F ⧸ T.D).out) T.x = ac (SemidirectProduct.inl d) T.x
    rw [hu, e3_ac_mul, ← towerAction_eq_extendedAction_inl h u.2]
    congr 1
    exact (T.M ⊤).algebraMap_mem RatFunc.X u ⟨u.2, trivial⟩
  obtain ⟨y, hy, hyf⟩ := e3_fixed_tr (K := Qb p) (ac.comp SemidirectProduct.inl) T.x hx hfin
  have hyM : y ∈ T.M ⊤ := fun d hd => by rw [towerAction_eq_extendedAction_inl h hd.1]; exact hyf d
  obtain ⟨φ, hφ, hB⟩ := e3_coord (T.M ⊤) y hyM hy
  refine ⟨φ, fun d r => ?_, hB⟩
  have e := ratFunc_ringHom_ext_const_X ((ac (SemidirectProduct.inl d) : T.KK →+* T.KK).comp (φ : RatFunc (Qb p) →+* T.KK))
    (φ : RatFunc (Qb p) →+* T.KK)
    (fun c => by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [φ.commutes]; exact e3_ac_const h d c)
    (by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [hφ]; exact hyf d)
  exact congrArg (fun ψ : RatFunc (Qb p) →+* T.KK => ψ r) e

variable (p) in
theorem existsFullTower_of_conjugation (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hPnt : Pnt_Cut p) (hGal : GaloisTheoryStatement p)
    (hOm : DifferentialOfCharacter p) (hConj : ConjugationStatement p) : ExistsFullTower p := by
  rintro X A ⟨T, hT, hB⟩ h82
  have H : e3_Hyp X A := ⟨hGal, hOm, hConj, h82⟩
  have h : e3_Ext T (e3_act H T hT hB) :=
    ⟨e3_faith H hGi T hT hB, fun f => (e3_ψ_good H T hT hB f).1, e3_cont H T hT hB,
      fun e z => congrArg (fun ψ : T.KK →+* T.KK => ψ z) (e3_nat H T hT hB e), hB⟩
  obtain ⟨φ, hφ⟩ := exists_coordinate_of_extendedAction₂ hGal h
  exact ⟨e3_new hGi h hφ, rfl, e3_tower hGal hOm hPnt hGi h hφ hT⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements
end

theorem AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_E83 (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.ExistsFullTower p :=
  AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitGaloisElements.existsFullTower_of_conjugation p (AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p)
    (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj p)
