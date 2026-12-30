import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugationAndRatios
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev crossedGaloisElemAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def crossedConjAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) (v : X.F) : X.F := (f * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹).left

theorem e3_inl_inj_atEveryPrime : Function.Injective (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl : X.F →* GroupCrossedProductAtEveryPrime A) :=
  CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl_injective

theorem inl_crossedConj_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (v : X.F) :
    CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (crossedConjAtEveryPrime f v) = f * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹ := by
  apply CrossedProductTowers.GroupCrossedProductAtEveryPrime.ext
  · simp [crossedConjAtEveryPrime]
  · simp [crossedConjAtEveryPrime]

theorem crossedConj_mul_atEveryPrime (f g : GroupCrossedProductAtEveryPrime A) (v : X.F) : crossedConjAtEveryPrime (f * g) v = crossedConjAtEveryPrime f (crossedConjAtEveryPrime g v) := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_crossedConj_atEveryPrime, inl_crossedConj_atEveryPrime, inl_crossedConj_atEveryPrime]; simp only [mul_inv_rev, mul_assoc]

theorem crossedConj_one_atEveryPrime (v : X.F) : crossedConjAtEveryPrime (1 : GroupCrossedProductAtEveryPrime A) v = v := by
  apply e3_inl_inj_atEveryPrime
  rw [inl_crossedConj_atEveryPrime]; simp

theorem crossedConj_inv_crossedConj_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (v : X.F) : crossedConjAtEveryPrime f⁻¹ (crossedConjAtEveryPrime f v) = v := by
  rw [← crossedConj_mul_atEveryPrime, inv_mul_cancel, crossedConj_one_atEveryPrime]

theorem crossedConj_crossedConj_inv_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (v : X.F) : crossedConjAtEveryPrime f (crossedConjAtEveryPrime f⁻¹ v) = v := by
  rw [← crossedConj_mul_atEveryPrime, mul_inv_cancel, crossedConj_one_atEveryPrime]

def semidirectConjOnKernelAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) : X.F →* X.F where
  toFun := crossedConjAtEveryPrime f
  map_one' := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_crossedConj_atEveryPrime]; simp
  map_mul' a b := by
    apply e3_inl_inj_atEveryPrime
    rw [inl_crossedConj_atEveryPrime, map_mul, map_mul, inl_crossedConj_atEveryPrime, inl_crossedConj_atEveryPrime]; simp only [mul_assoc, inv_mul_cancel_left]

def crossedConjSubgroupAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernelAtEveryPrime f⁻¹)

theorem mem_crossedConjSubgroup_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) (v : X.F) : v ∈ crossedConjSubgroupAtEveryPrime f V ↔ crossedConjAtEveryPrime f⁻¹ v ∈ V := Iff.rfl

theorem crossedConjSubgroup_mul_atEveryPrime (f g : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) : crossedConjSubgroupAtEveryPrime (f * g) V = crossedConjSubgroupAtEveryPrime f (crossedConjSubgroupAtEveryPrime g V) := by
  ext v; simp only [mem_crossedConjSubgroup_atEveryPrime, mul_inv_rev, crossedConj_mul_atEveryPrime]

theorem crossedConjSubgroup_one_atEveryPrime (V : Subgroup X.F) : crossedConjSubgroupAtEveryPrime (1 : GroupCrossedProductAtEveryPrime A) V = V := by
  ext v; simp only [mem_crossedConjSubgroup_atEveryPrime, inv_one, crossedConj_one_atEveryPrime]

def e3_tr_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (crossedGaloisElemAtEveryPrime f) * crossedGaloisElemAtEveryPrime f • w (crossedConjAtEveryPrime f⁻¹ v)

theorem e3_tr_cond_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v' = f * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹) :
    (v' ∈ crossedConjSubgroupAtEveryPrime f V ↔ v ∈ V) ∧ e3_tr_atEveryPrime f w v' = chi p (crossedGaloisElemAtEveryPrime f) * crossedGaloisElemAtEveryPrime f • w v := by
  have hv : crossedConjAtEveryPrime f v = v' := e3_inl_inj_atEveryPrime (by rw [inl_crossedConj_atEveryPrime, h])
  subst hv
  simp only [mem_crossedConjSubgroup_atEveryPrime, crossedConj_inv_crossedConj_atEveryPrime, e3_tr_atEveryPrime, and_self]

open Classical in
def characterForm₂AtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsDifferentialFormOf₂ V w g then h.choose else 0

def characterFormRatio₂AtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := characterForm₂AtEveryPrime T V w / characterForm₂AtEveryPrime T V w'

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_fd_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem characterForm_spec_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) : T.IsDifferentialFormOf₂ V w (characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have he : ∃ g, T.IsDifferentialFormOf₂ V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterForm₂AtEveryPrime, dif_pos he]; exact he.choose_spec

theorem characterForm_eq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) {g : T.KK} (hg : T.IsDifferentialFormOf₂ V w g) :
    characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w = g := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  exact ((hOm X A T V hV).1 w hw).1.unique (characterForm_spec_atEveryPrime hGal hOm T hV hw) hg

theorem e3_res_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) : w ∈ WeightOneHoms₄AtEveryPrime A V' ∧ characterForm₂AtEveryPrime T.toPre0AtEveryPrime V' w = characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (characterForm_spec_atEveryPrime hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, characterForm_eq_atEveryPrime hGal hOm T hV' h.1 h.2⟩

theorem isCharacterForm_congr_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsDifferentialFormOf₂ V w g ↔ T.IsDifferentialFormOf₂ V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem characterForm_congr_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    characterForm₂AtEveryPrime T V w = characterForm₂AtEveryPrime T V w' := by
  have hh : T.IsDifferentialFormOf₂ V w = T.IsDifferentialFormOf₂ V w' := funext fun g => propext (isCharacterForm_congr_atEveryPrime T h g)
  rw [characterForm₂AtEveryPrime, characterForm₂AtEveryPrime, hh]

def e3_S_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ WeightOneHoms₄AtEveryPrime A V, ∃ w' ∈ WeightOneHoms₄AtEveryPrime A V, z = characterFormRatio₂AtEveryPrime T V w w'}

theorem imageCurveField_eq_adjoin_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) := by
  unfold Pre0AtEveryPrime.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatio₂AtEveryPrime, characterForm_eq_atEveryPrime hGal hOm T hV hw hg, characterForm_eq_atEveryPrime hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, characterForm_spec_atEveryPrime hGal hOm T hV hw⟩, _, ⟨w', hw', characterForm_spec_atEveryPrime hGal hOm T hV hw'⟩, rfl⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem crossedGaloisElem_mul_atEveryPrime (f g : GroupCrossedProductAtEveryPrime A) : crossedGaloisElemAtEveryPrime (f * g) = crossedGaloisElemAtEveryPrime f * crossedGaloisElemAtEveryPrime g := by
  simp [crossedGaloisElemAtEveryPrime]

theorem crossedGaloisElem_inv_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) : crossedGaloisElemAtEveryPrime f⁻¹ = (crossedGaloisElemAtEveryPrime f)⁻¹ := by
  simp [crossedGaloisElemAtEveryPrime]

theorem crossedGaloisElem_one_atEveryPrime : crossedGaloisElemAtEveryPrime (1 : GroupCrossedProductAtEveryPrime A) = 1 := by
  simp [crossedGaloisElemAtEveryPrime]

theorem e3_tr_mul_atEveryPrime (f g : GroupCrossedProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (f * g) w = e3_tr_atEveryPrime f (e3_tr_atEveryPrime g w) := by
  funext v
  simp only [e3_tr_atEveryPrime, mul_inv_rev, crossedConj_mul_atEveryPrime, crossedGaloisElem_mul_atEveryPrime, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (crossedGaloisElemAtEveryPrime f) (chi p (crossedGaloisElemAtEveryPrime g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one_atEveryPrime (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (1 : GroupCrossedProductAtEveryPrime A) w = w := by
  funext v
  simp only [e3_tr_atEveryPrime, inv_one, crossedConj_one_atEveryPrime, crossedGaloisElem_one_atEveryPrime, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f⁻¹ (e3_tr_atEveryPrime f w) = w := by
  rw [← e3_tr_mul_atEveryPrime, inv_mul_cancel, e3_tr_one_atEveryPrime]

theorem weightTransport_weightTransport_inv₂_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f (e3_tr_atEveryPrime f⁻¹ w) = w := by
  rw [← e3_tr_mul_atEveryPrime, mul_inv_cancel, e3_tr_one_atEveryPrime]

theorem crossedConjSubgroup_inv_crossedConjSubgroup_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) : crossedConjSubgroupAtEveryPrime f⁻¹ (crossedConjSubgroupAtEveryPrime f V) = V := by
  rw [← crossedConjSubgroup_mul_atEveryPrime, inv_mul_cancel, crossedConjSubgroup_one_atEveryPrime]

theorem crossedConjSubgroup_crossedConjSubgroup_inv_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V : Subgroup X.F) : crossedConjSubgroupAtEveryPrime f (crossedConjSubgroupAtEveryPrime f⁻¹ V) = V := by
  rw [← crossedConjSubgroup_mul_atEveryPrime, mul_inv_cancel, crossedConjSubgroup_one_atEveryPrime]

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_I_atEveryPrime (T : Pre0AtEveryPrime A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ WeightOneHoms₄AtEveryPrime A i.1 ∧ i.2.2 ∈ WeightOneHoms₄AtEveryPrime A i.1 ∧ characterForm₂AtEveryPrime T i.1 i.2.2 ≠ 0}

def e3_ι_atEveryPrime (T T' : Pre0AtEveryPrime A) (i : e3_I_atEveryPrime T) : T'.KK := characterFormRatio₂AtEveryPrime T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameImageCurve T'.toPre0AtEveryPrime W) {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₄AtEveryPrime A W) :
    characterForm₂AtEveryPrime T.toPre0AtEveryPrime W u = 0 ↔ characterForm₂AtEveryPrime T'.toPre0AtEveryPrime W u = 0 := by
  have h := hS 1 ![u] ![characterForm₂AtEveryPrime T.toPre0AtEveryPrime W u] ![characterForm₂AtEveryPrime T'.toPre0AtEveryPrime W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, characterForm_spec_atEveryPrime hGal hOm T hW hu, characterForm_spec_atEveryPrime hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0AtEveryPrime W)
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
  have hu : ∀ j, u j ∈ WeightOneHoms₄AtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ WeightOneHoms₄AtEveryPrime A W := fun j => (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime W (u j)
  set b : Fin n → T.KK := fun j => characterForm₂AtEveryPrime T.toPre0AtEveryPrime W (u' j)
  set a' : Fin n → T'.KK := fun j => characterForm₂AtEveryPrime T'.toPre0AtEveryPrime W (u j)
  set b' : Fin n → T'.KK := fun j => characterForm₂AtEveryPrime T'.toPre0AtEveryPrime W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterForm₂AtEveryPrime T.toPre0AtEveryPrime W (u' j) ≠ 0
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff_atEveryPrime hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatio₂AtEveryPrime, a, b, u, u']
    rw [(e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatio₂AtEveryPrime, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ WeightOneHoms₄AtEveryPrime A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ WeightOneHoms₄AtEveryPrime A (f j).1.1 := (f j).2.2.2.1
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
      · exact ⟨hu j, characterForm_spec_atEveryPrime hGal hOm T hW (hu j), characterForm_spec_atEveryPrime hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, characterForm_spec_atEveryPrime hGal hOm T hW (hu' j), characterForm_spec_atEveryPrime hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def e3_Good_atEveryPrime (T : Pre0AtEveryPrime A) (f : GroupCrossedProductAtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (crossedGaloisElemAtEveryPrime f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄AtEveryPrime A V, ∀ w' ∈ WeightOneHoms₄AtEveryPrime A V,
    ψ (characterFormRatio₂AtEveryPrime T V w w') = characterFormRatio₂AtEveryPrime T (crossedConjSubgroupAtEveryPrime f V) (e3_tr_atEveryPrime f w) (e3_tr_atEveryPrime f w')

theorem e3_S_le_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S_atEveryPrime T.toPre0AtEveryPrime V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [characterFormRatio₂AtEveryPrime, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [imageCurveField_eq_adjoin_atEveryPrime hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le_atEveryPrime hGal hOm T hV)) hz

theorem e3_theta_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T T' : PreAtEveryPrime A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₄AtEveryPrime A V, ∀ u' ∈ WeightOneHoms₄AtEveryPrime A V,
        θ (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime)
    (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).1) (fun P => (e3_rel_atEveryPrime hGal hOm T T' hgood P).2)
    (e3_top_atEveryPrime hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterForm₂AtEveryPrime T.toPre0AtEveryPrime V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res_atEveryPrime hGal hOm T hV hW hWV hu'
    have r2 := e3_res_atEveryPrime hGal hOm T' hV hW hWV hu'
    have h' : characterForm₂AtEveryPrime T'.toPre0AtEveryPrime V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff_atEveryPrime hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatio₂AtEveryPrime, characterFormRatio₂AtEveryPrime, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem_atEveryPrime (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (f : GroupCrossedProductAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) :
    IsOpen (crossedConjSubgroupAtEveryPrime f V : Set X.F) ∧ e3_tr_atEveryPrime f w ∈ WeightOneHoms₄AtEveryPrime A (crossedConjSubgroupAtEveryPrime f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (crossedConjSubgroupAtEveryPrime f V) w (e3_tr_atEveryPrime f w) hV (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_uniq_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄AtEveryPrime A V, ∀ w' ∈ WeightOneHoms₄AtEveryPrime A V,
      ψ1 (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w') = ψ2 (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top_atEveryPrime hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem crossedConj_eq_atEveryPrime (f : GroupCrossedProductAtEveryPrime A) (v : X.F) : crossedConjAtEveryPrime f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  unfold crossedConjAtEveryPrime
  rw [CrossedProductTowers.GroupCrossedProductAtEveryPrime.conj_inl]
  rfl

def openFixedSubfield₃AtEveryPrime {K : Type*} [Field K] (ψ : GroupCrossedProductAtEveryPrime A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GroupCrossedProductAtEveryPrime A, f.left ∈ N → crossedGaloisElemAtEveryPrime f ∈ U → ψ f z = z}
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

theorem e3_w_one_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_crossedConjSubgroup_eq_and_eqOn_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GroupCrossedProductAtEveryPrime A, f.left ∈ V → crossedGaloisElemAtEveryPrime f ∈ U →
      crossedConjSubgroupAtEveryPrime f V = V ∧ Set.EqOn (e3_tr_atEveryPrime f w) w V := by
  obtain ⟨_, hadd, U0, hU0, hUw⟩ := hw
  obtain ⟨U1, hU1, -, hco⟩ := A.co_small V hV
  refine ⟨U0 ⊓ U1, hU0.inter hU1, fun f hf hσ => ?_⟩
  have hUw' : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v := fun u hu => hUw u hu.1
  have hgood : ∀ g : GroupCrossedProductAtEveryPrime A, g.left ∈ V → crossedGaloisElemAtEveryPrime g ∈ U0 ⊓ U1 → ∀ v ∈ V, crossedConjAtEveryPrime g v ∈ V := by
    intro g hg hgσ v hv
    rw [crossedConj_eq_atEveryPrime]
    exact V.mul_mem (V.mul_mem hg (hUw' g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : crossedGaloisElemAtEveryPrime f⁻¹ ∈ U0 ⊓ U1 := by rw [crossedGaloisElem_inv_atEveryPrime]; exact (U0 ⊓ U1).inv_mem hσ
  have hr : ((f.right : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ
  have hr' : ((f.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ'
  have hf' : (f⁻¹).left ∈ V := by
    rw [CrossedProductTowers.GroupCrossedProductAtEveryPrime.inv_left]
    exact V.mul_mem (V.inv_mem (hco _ _ hr'.2 hr.2)) (hUw' (f.right)⁻¹ hr' _ (V.inv_mem hf)).1
  have hcV : crossedConjSubgroupAtEveryPrime f V = V := by
    ext v
    rw [mem_crossedConjSubgroup_atEveryPrime]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [crossedConj_crossedConj_inv_atEveryPrime] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : crossedConjAtEveryPrime f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := crossedConjAtEveryPrime f⁻¹ v
  have hv' : v = crossedConjAtEveryPrime f y := (crossedConj_crossedConj_inv_atEveryPrime f v).symm
  have hρ := hUw' f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one_atEveryPrime ⟨‹_›, hadd, U0, hU0, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (crossedGaloisElemAtEveryPrime f) * crossedGaloisElemAtEveryPrime f • w y = w v
  rw [hv', crossedConj_eq_atEveryPrime, hsplit, hρ.2]

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3

end
