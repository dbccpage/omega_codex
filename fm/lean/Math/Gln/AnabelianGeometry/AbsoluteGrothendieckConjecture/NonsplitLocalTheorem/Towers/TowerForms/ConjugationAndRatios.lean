import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

abbrev crossedGaloisElem (f : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def crossedConj (f : GroupCrossedProduct A) (v : X.F) : X.F := (f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹).left

theorem e3_inl_inj : Function.Injective (CrossedProductTowers.GroupCrossedProduct.inl : X.F →* GroupCrossedProduct A) :=
  CrossedProductTowers.GroupCrossedProduct.inl_injective

theorem inl_crossedConj (f : GroupCrossedProduct A) (v : X.F) :
    CrossedProductTowers.GroupCrossedProduct.inl (crossedConj f v) = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ := by
  apply CrossedProductTowers.GroupCrossedProduct.ext
  · simp [crossedConj]
  · simp [crossedConj]

theorem crossedConj_mul (f g : GroupCrossedProduct A) (v : X.F) : crossedConj (f * g) v = crossedConj f (crossedConj g v) := by
  apply e3_inl_inj
  rw [inl_crossedConj, inl_crossedConj, inl_crossedConj]; simp only [mul_inv_rev, mul_assoc]

theorem crossedConj_one (v : X.F) : crossedConj (1 : GroupCrossedProduct A) v = v := by
  apply e3_inl_inj
  rw [inl_crossedConj]; simp

theorem crossedConj_inv_crossedConj (f : GroupCrossedProduct A) (v : X.F) : crossedConj f⁻¹ (crossedConj f v) = v := by
  rw [← crossedConj_mul, inv_mul_cancel, crossedConj_one]

theorem crossedConj_crossedConj_inv (f : GroupCrossedProduct A) (v : X.F) : crossedConj f (crossedConj f⁻¹ v) = v := by
  rw [← crossedConj_mul, mul_inv_cancel, crossedConj_one]

def semidirectConjOnKernel (f : GroupCrossedProduct A) : X.F →* X.F where
  toFun := crossedConj f
  map_one' := by
    apply e3_inl_inj
    rw [inl_crossedConj]; simp
  map_mul' a b := by
    apply e3_inl_inj
    rw [inl_crossedConj, map_mul, map_mul, inl_crossedConj, inl_crossedConj]; simp only [mul_assoc, inv_mul_cancel_left]

def crossedConjSubgroup (f : GroupCrossedProduct A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernel f⁻¹)

theorem mem_crossedConjSubgroup (f : GroupCrossedProduct A) (V : Subgroup X.F) (v : X.F) : v ∈ crossedConjSubgroup f V ↔ crossedConj f⁻¹ v ∈ V := Iff.rfl

theorem crossedConjSubgroup_mul (f g : GroupCrossedProduct A) (V : Subgroup X.F) : crossedConjSubgroup (f * g) V = crossedConjSubgroup f (crossedConjSubgroup g V) := by
  ext v; simp only [mem_crossedConjSubgroup, mul_inv_rev, crossedConj_mul]

theorem crossedConjSubgroup_one (V : Subgroup X.F) : crossedConjSubgroup (1 : GroupCrossedProduct A) V = V := by
  ext v; simp only [mem_crossedConjSubgroup, inv_one, crossedConj_one]

def e3_tr (f : GroupCrossedProduct A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (crossedGaloisElem f) * crossedGaloisElem f • w (crossedConj f⁻¹ v)

theorem e3_tr_cond (f : GroupCrossedProduct A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : CrossedProductTowers.GroupCrossedProduct.inl v' = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹) :
    (v' ∈ crossedConjSubgroup f V ↔ v ∈ V) ∧ e3_tr f w v' = chi p (crossedGaloisElem f) * crossedGaloisElem f • w v := by
  have hv : crossedConj f v = v' := e3_inl_inj (by rw [inl_crossedConj, h])
  subst hv
  simp only [mem_crossedConjSubgroup, crossedConj_inv_crossedConj, e3_tr, and_self]

open Classical in
def characterForm₂ (T : Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsDifferentialFormOf₂ V w g then h.choose else 0

def characterFormRatio₂ (T : Pre0 A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := characterForm₂ T V w / characterForm₂ T V w'

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_fd (hGal : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem characterForm_spec (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A V) : T.IsDifferentialFormOf₂ V w (characterForm₂ T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsDifferentialFormOf₂ V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterForm₂, dif_pos he]; exact he.choose_spec

theorem characterForm_eq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A V) {g : T.KK} (hg : T.IsDifferentialFormOf₂ V w g) :
    characterForm₂ T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (characterForm_spec hGal hOm T hV hw) hg

theorem e3_res (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHoms₄ A V) : w ∈ WeightOneHoms₄ A V' ∧ characterForm₂ T.toPre0 V' w = characterForm₂ T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (characterForm_spec hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, characterForm_eq hGal hOm T hV' h.1 h.2⟩

theorem isCharacterForm_congr (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsDifferentialFormOf₂ V w g ↔ T.IsDifferentialFormOf₂ V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem characterForm_congr (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    characterForm₂ T V w = characterForm₂ T V w' := by
  have hh : T.IsDifferentialFormOf₂ V w = T.IsDifferentialFormOf₂ V w' := funext fun g => propext (isCharacterForm_congr T h g)
  rw [characterForm₂, characterForm₂, hh]

def e3_S (T : Pre0 A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ WeightOneHoms₄ A V, ∃ w' ∈ WeightOneHoms₄ A V, z = characterFormRatio₂ T V w w'}

theorem imageCurveField_eq_adjoin (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatio₂, characterForm_eq hGal hOm T hV hw hg, characterForm_eq hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, characterForm_spec hGal hOm T hV hw⟩, _, ⟨w', hw', characterForm_spec hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem crossedGaloisElem_mul (f g : GroupCrossedProduct A) : crossedGaloisElem (f * g) = crossedGaloisElem f * crossedGaloisElem g := by
  simp [crossedGaloisElem]

theorem crossedGaloisElem_inv (f : GroupCrossedProduct A) : crossedGaloisElem f⁻¹ = (crossedGaloisElem f)⁻¹ := by
  simp [crossedGaloisElem]

theorem crossedGaloisElem_one : crossedGaloisElem (1 : GroupCrossedProduct A) = 1 := by
  simp [crossedGaloisElem]

theorem e3_tr_mul (f g : GroupCrossedProduct A) (w : X.F → ℂ_[p]) : e3_tr (f * g) w = e3_tr f (e3_tr g w) := by
  funext v
  simp only [e3_tr, mul_inv_rev, crossedConj_mul, crossedGaloisElem_mul, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (crossedGaloisElem f) (chi p (crossedGaloisElem g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one (w : X.F → ℂ_[p]) : e3_tr (1 : GroupCrossedProduct A) w = w := by
  funext v
  simp only [e3_tr, inv_one, crossedConj_one, crossedGaloisElem_one, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv (f : GroupCrossedProduct A) (w : X.F → ℂ_[p]) : e3_tr f⁻¹ (e3_tr f w) = w := by
  rw [← e3_tr_mul, inv_mul_cancel, e3_tr_one]

theorem weightTransport_weightTransport_inv₂ (f : GroupCrossedProduct A) (w : X.F → ℂ_[p]) : e3_tr f (e3_tr f⁻¹ w) = w := by
  rw [← e3_tr_mul, mul_inv_cancel, e3_tr_one]

theorem crossedConjSubgroup_inv_crossedConjSubgroup (f : GroupCrossedProduct A) (V : Subgroup X.F) : crossedConjSubgroup f⁻¹ (crossedConjSubgroup f V) = V := by
  rw [← crossedConjSubgroup_mul, inv_mul_cancel, crossedConjSubgroup_one]

theorem crossedConjSubgroup_crossedConjSubgroup_inv (f : GroupCrossedProduct A) (V : Subgroup X.F) : crossedConjSubgroup f (crossedConjSubgroup f⁻¹ V) = V := by
  rw [← crossedConjSubgroup_mul, mul_inv_cancel, crossedConjSubgroup_one]

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_I (T : Pre0 A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ WeightOneHoms₄ A i.1 ∧ i.2.2 ∈ WeightOneHoms₄ A i.1 ∧ characterForm₂ T i.1 i.2.2 ≠ 0}

def e3_ι (T T' : Pre0 A) (i : e3_I T) : T'.KK := characterFormRatio₂ T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameImageCurve T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₄ A W) :
    characterForm₂ T.toPre0 W u = 0 ↔ characterForm₂ T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![characterForm₂ T.toPre0 W u] ![characterForm₂ T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, characterForm_spec hGal hOm T hW hu, characterForm_spec hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0 W)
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
  have hu : ∀ j, u j ∈ WeightOneHoms₄ A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ WeightOneHoms₄ A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterForm₂ T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => characterForm₂ T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => characterForm₂ T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => characterForm₂ T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterForm₂ T.toPre0 W (u' j) ≠ 0
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio₂, a, b, u, u']
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio₂, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ WeightOneHoms₄ A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ WeightOneHoms₄ A (f j).1.1 := (f j).2.2.2.1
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
      · exact ⟨hu j, characterForm_spec hGal hOm T hW (hu j), characterForm_spec hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, characterForm_spec hGal hOm T hW (hu' j), characterForm_spec hGal hOm T' hW (hu' j)⟩)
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
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_Good (T : Pre0 A) (f : GroupCrossedProduct A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (crossedGaloisElem f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄ A V, ∀ w' ∈ WeightOneHoms₄ A V,
    ψ (characterFormRatio₂ T V w w') = characterFormRatio₂ T (crossedConjSubgroup f V) (e3_tr f w) (e3_tr f w')

theorem e3_S_le (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterForm₂ T.toPre0 V w' = 0
  · rw [characterFormRatio₂, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [imageCurveField_eq_adjoin hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le hGal hOm T hV)) hz

theorem e3_theta (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₄ A V, ∀ u' ∈ WeightOneHoms₄ A V,
        θ (characterFormRatio₂ T.toPre0 V u u') = characterFormRatio₂ T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (e3_rel hGal hOm T T' hgood P).1) (fun P => (e3_rel hGal hOm T T' hgood P).2)
    (e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterForm₂ T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res hGal hOm T hV hW hWV hu'
    have r2 := e3_res hGal hOm T' hV hW hWV hu'
    have h' : characterForm₂ T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatio₂, characterFormRatio₂, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem (hConj : ConjugationStatement p) (T : Pre A) (f : GroupCrossedProduct A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A V) :
    IsOpen (crossedConjSubgroup f V : Set X.F) ∧ e3_tr f w ∈ WeightOneHoms₄ A (crossedConjSubgroup f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (crossedConjSubgroup f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_uniq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄ A V, ∀ w' ∈ WeightOneHoms₄ A V,
      ψ1 (characterFormRatio₂ T.toPre0 V w w') = ψ2 (characterFormRatio₂ T.toPre0 V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem crossedConj_eq (f : GroupCrossedProduct A) (v : X.F) : crossedConj f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  unfold crossedConj
  rw [CrossedProductTowers.GroupCrossedProduct.conj_inl]
  rfl

def openFixedSubfield₃ {K : Type*} [Field K] (ψ : GroupCrossedProduct A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GroupCrossedProduct A, f.left ∈ N → crossedGaloisElem f ∈ U → ψ f z = z}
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

theorem e3_w_one {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_crossedConjSubgroup_eq_and_eqOn {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : GroupCrossedProduct A, f.left ∈ V → crossedGaloisElem f ∈ U →
      crossedConjSubgroup f V = V ∧ Set.EqOn (e3_tr f w) w V := by
  obtain ⟨_, hadd, U0, hU0, hUw⟩ := hw
  obtain ⟨U1, hU1, -, hco⟩ := A.co_small V hV
  refine ⟨U0 ⊓ U1, hU0.inter hU1, fun f hf hσ => ?_⟩
  have hUw' : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v := fun u hu => hUw u hu.1
  have hgood : ∀ g : GroupCrossedProduct A, g.left ∈ V → crossedGaloisElem g ∈ U0 ⊓ U1 → ∀ v ∈ V, crossedConj g v ∈ V := by
    intro g hg hgσ v hv
    rw [crossedConj_eq]
    exact V.mul_mem (V.mul_mem hg (hUw' g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : crossedGaloisElem f⁻¹ ∈ U0 ⊓ U1 := by rw [crossedGaloisElem_inv]; exact (U0 ⊓ U1).inv_mem hσ
  have hr : ((f.right : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ
  have hr' : ((f.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ'
  have hf' : (f⁻¹).left ∈ V := by
    rw [CrossedProductTowers.GroupCrossedProduct.inv_left]
    exact V.mul_mem (V.inv_mem (hco _ _ hr'.2 hr.2)) (hUw' (f.right)⁻¹ hr' _ (V.inv_mem hf)).1
  have hcV : crossedConjSubgroup f V = V := by
    ext v
    rw [mem_crossedConjSubgroup]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [crossedConj_crossedConj_inv] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : crossedConj f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := crossedConj f⁻¹ v
  have hv' : v = crossedConj f y := (crossedConj_crossedConj_inv f v).symm
  have hρ := hUw' f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one ⟨‹_›, hadd, U0, hU0, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (crossedGaloisElem f) * crossedGaloisElem f • w y = w v
  rw [hv', crossedConj_eq, hsplit, hρ.2]
end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
end
