import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

abbrev galoisComponent (f : CrossedProductGroup A) : padicAbsGaloisGroup p := ((f.right : A.G1) : padicAbsGaloisGroup p)

def conjOnKernel₂ (f : CrossedProductGroup A) (v : X.F) : X.F := (f * CrossedProductTowers.CrossedProductGroup.inl v * f⁻¹).left

theorem e3_inl_inj : Function.Injective (CrossedProductTowers.CrossedProductGroup.inl : X.F →* CrossedProductGroup A) :=
  CrossedProductTowers.CrossedProductGroup.inl_injective

theorem inl_conjOnKernel₂ (f : CrossedProductGroup A) (v : X.F) :
    CrossedProductTowers.CrossedProductGroup.inl (conjOnKernel₂ f v) = f * CrossedProductTowers.CrossedProductGroup.inl v * f⁻¹ := by
  apply CrossedProductTowers.CrossedProductGroup.ext
  · simp [conjOnKernel₂]
  · simp [conjOnKernel₂]

theorem conjOnKernel_mul₂ (f g : CrossedProductGroup A) (v : X.F) : conjOnKernel₂ (f * g) v = conjOnKernel₂ f (conjOnKernel₂ g v) := by
  apply e3_inl_inj
  rw [inl_conjOnKernel₂, inl_conjOnKernel₂, inl_conjOnKernel₂]; simp only [mul_inv_rev, mul_assoc]

theorem conjOnKernel_one₂ (v : X.F) : conjOnKernel₂ (1 : CrossedProductGroup A) v = v := by
  apply e3_inl_inj
  rw [inl_conjOnKernel₂]; simp

theorem conjOnKernel_inv_conjOnKernel₂ (f : CrossedProductGroup A) (v : X.F) : conjOnKernel₂ f⁻¹ (conjOnKernel₂ f v) = v := by
  rw [← conjOnKernel_mul₂, inv_mul_cancel, conjOnKernel_one₂]

theorem conjOnKernel_conjOnKernel_inv₂ (f : CrossedProductGroup A) (v : X.F) : conjOnKernel₂ f (conjOnKernel₂ f⁻¹ v) = v := by
  rw [← conjOnKernel_mul₂, mul_inv_cancel, conjOnKernel_one₂]

def semidirectConjOnKernel (f : CrossedProductGroup A) : X.F →* X.F where
  toFun := conjOnKernel₂ f
  map_one' := by
    apply e3_inl_inj
    rw [inl_conjOnKernel₂]; simp
  map_mul' a b := by
    apply e3_inl_inj
    rw [inl_conjOnKernel₂, map_mul, map_mul, inl_conjOnKernel₂, inl_conjOnKernel₂]; simp only [mul_assoc, inv_mul_cancel_left]

def conjugateSubgroup₃ (f : CrossedProductGroup A) (V : Subgroup X.F) : Subgroup X.F := V.comap (semidirectConjOnKernel f⁻¹)

theorem mem_conjugateSubgroup_iff₄ (f : CrossedProductGroup A) (V : Subgroup X.F) (v : X.F) : v ∈ conjugateSubgroup₃ f V ↔ conjOnKernel₂ f⁻¹ v ∈ V := Iff.rfl

theorem conjugateSubgroup_mul (f g : CrossedProductGroup A) (V : Subgroup X.F) : conjugateSubgroup₃ (f * g) V = conjugateSubgroup₃ f (conjugateSubgroup₃ g V) := by
  ext v; simp only [mem_conjugateSubgroup_iff₄, mul_inv_rev, conjOnKernel_mul₂]

theorem conjugateSubgroup_one (V : Subgroup X.F) : conjugateSubgroup₃ (1 : CrossedProductGroup A) V = V := by
  ext v; simp only [mem_conjugateSubgroup_iff₄, inv_one, conjOnKernel_one₂]

def e3_tr (f : CrossedProductGroup A) (w : X.F → ℂ_[p]) : X.F → ℂ_[p] :=
  fun v => chi p (galoisComponent f) * galoisComponent f • w (conjOnKernel₂ f⁻¹ v)

theorem e3_tr_cond (f : CrossedProductGroup A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (v v' : X.F)
    (h : CrossedProductTowers.CrossedProductGroup.inl v' = f * CrossedProductTowers.CrossedProductGroup.inl v * f⁻¹) :
    (v' ∈ conjugateSubgroup₃ f V ↔ v ∈ V) ∧ e3_tr f w v' = chi p (galoisComponent f) * galoisComponent f • w v := by
  have hv : conjOnKernel₂ f v = v' := e3_inl_inj (by rw [inl_conjOnKernel₂, h])
  subst hv
  simp only [mem_conjugateSubgroup_iff₄, conjOnKernel_inv_conjOnKernel₂, e3_tr, and_self]

open Classical in
def formOfWeightFunction (T : Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) : T.KK :=
  if h : ∃ g, T.IsFormOfHom₃ V w g then h.choose else 0

def weightFormRatio (T : Pre0 A) (V : Subgroup X.F) (w w' : X.F → ℂ_[p]) : T.KK := formOfWeightFunction T V w / formOfWeightFunction T V w'

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_fd (hGal : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem formOfWeightFunction_spec (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) : T.IsFormOfHom₃ V w (formOfWeightFunction T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsFormOfHom₃ V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [formOfWeightFunction, dif_pos he]; exact he.choose_spec

theorem formOfWeightFunction_eq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) {g : T.KK} (hg : T.IsFormOfHom₃ V w g) :
    formOfWeightFunction T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (formOfWeightFunction_spec hGal hOm T hV hw) hg

theorem e3_res (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHoms₃ A V) : w ∈ WeightOneHoms₃ A V' ∧ formOfWeightFunction T.toPre0 V' w = formOfWeightFunction T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (formOfWeightFunction_spec hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, formOfWeightFunction_eq hGal hOm T hV' h.1 h.2⟩

theorem isFormOf_congr_of_eqOn (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsFormOfHom₃ V w g ↔ T.IsFormOfHom₃ V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem formOfWeightFunction_congr (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    formOfWeightFunction T V w = formOfWeightFunction T V w' := by
  have hh : T.IsFormOfHom₃ V w = T.IsFormOfHom₃ V w' := funext fun g => propext (isFormOf_congr_of_eqOn T h g)
  rw [formOfWeightFunction, formOfWeightFunction, hh]

def e3_S (T : Pre0 A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ WeightOneHoms₃ A V, ∃ w' ∈ WeightOneHoms₃ A V, z = weightFormRatio T V w w'}

theorem curve_field_eq_adjoin_ratios (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [weightFormRatio, formOfWeightFunction_eq hGal hOm T hV hw hg, formOfWeightFunction_eq hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, formOfWeightFunction_spec hGal hOm T hV hw⟩, _, ⟨w', hw', formOfWeightFunction_spec hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem galoisComponent_mul (f g : CrossedProductGroup A) : galoisComponent (f * g) = galoisComponent f * galoisComponent g := by
  simp [galoisComponent]

theorem galoisComponent_inv₃ (f : CrossedProductGroup A) : galoisComponent f⁻¹ = (galoisComponent f)⁻¹ := by
  simp [galoisComponent]

theorem galoisComponent_one : galoisComponent (1 : CrossedProductGroup A) = 1 := by
  simp [galoisComponent]

theorem e3_tr_mul (f g : CrossedProductGroup A) (w : X.F → ℂ_[p]) : e3_tr (f * g) w = e3_tr f (e3_tr g w) := by
  funext v
  simp only [e3_tr, mul_inv_rev, conjOnKernel_mul₂, galoisComponent_mul, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (galoisComponent f) (chi p (galoisComponent g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one (w : X.F → ℂ_[p]) : e3_tr (1 : CrossedProductGroup A) w = w := by
  funext v
  simp only [e3_tr, inv_one, conjOnKernel_one₂, galoisComponent_one, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv (f : CrossedProductGroup A) (w : X.F → ℂ_[p]) : e3_tr f⁻¹ (e3_tr f w) = w := by
  rw [← e3_tr_mul, inv_mul_cancel, e3_tr_one]

theorem weightTransport_weightTransport_inv (f : CrossedProductGroup A) (w : X.F → ℂ_[p]) : e3_tr f (e3_tr f⁻¹ w) = w := by
  rw [← e3_tr_mul, mul_inv_cancel, e3_tr_one]

theorem conjugateSubgroup_inv_conjugateSubgroup (f : CrossedProductGroup A) (V : Subgroup X.F) : conjugateSubgroup₃ f⁻¹ (conjugateSubgroup₃ f V) = V := by
  rw [← conjugateSubgroup_mul, inv_mul_cancel, conjugateSubgroup_one]

theorem conjugateSubgroup_conjugateSubgroup_inv (f : CrossedProductGroup A) (V : Subgroup X.F) : conjugateSubgroup₃ f (conjugateSubgroup₃ f⁻¹ V) = V := by
  rw [← conjugateSubgroup_mul, mul_inv_cancel, conjugateSubgroup_one]

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_I (T : Pre0 A) : Type := {i : Subgroup X.F × (X.F → ℂ_[p]) × (X.F → ℂ_[p]) //
  IsOpen (i.1 : Set X.F) ∧ i.2.1 ∈ WeightOneHoms₃ A i.1 ∧ i.2.2 ∈ WeightOneHoms₃ A i.1 ∧ formOfWeightFunction T i.1 i.2.2 ≠ 0}

def e3_ι (T T' : Pre0 A) (i : e3_I T) : T'.KK := weightFormRatio T' i.1.1 i.1.2.1 i.1.2.2

theorem e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.HasSameCurveAtLevel T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ WeightOneHoms₃ A W) :
    formOfWeightFunction T.toPre0 W u = 0 ↔ formOfWeightFunction T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![formOfWeightFunction T.toPre0 W u] ![formOfWeightFunction T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, formOfWeightFunction_spec hGal hOm T hW hu, formOfWeightFunction_spec hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem e3_rel (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.HasSameCurveAtLevel T'.toPre0 W)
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
  have hu : ∀ j, u j ∈ WeightOneHoms₃ A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ WeightOneHoms₃ A W := fun j => (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => formOfWeightFunction T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => formOfWeightFunction T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => formOfWeightFunction T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => formOfWeightFunction T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show formOfWeightFunction T.toPre0 W (u' j) ≠ 0
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, weightFormRatio, a, b, u, u']
    rw [(e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, weightFormRatio, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ WeightOneHoms₃ A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ WeightOneHoms₃ A (f j).1.1 := (f j).2.2.2.1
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
      · exact ⟨hu j, formOfWeightFunction_spec hGal hOm T hW (hu j), formOfWeightFunction_spec hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, formOfWeightFunction_spec hGal hOm T hW (hu' j), formOfWeightFunction_spec hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def e3_Good (T : Pre0 A) (f : CrossedProductGroup A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (galoisComponent f s)) ∧
  ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₃ A V, ∀ w' ∈ WeightOneHoms₃ A V,
    ψ (weightFormRatio T V w w') = weightFormRatio T (conjugateSubgroup₃ f V) (e3_tr f w) (e3_tr f w')

theorem e3_S_le (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : formOfWeightFunction T.toPre0 V w' = 0
  · rw [weightFormRatio, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem e3_top (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [curve_field_eq_adjoin_ratios hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (e3_S_le hGal hOm T hV)) hz

theorem e3_theta (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T T' : Pre A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.HasSameCurveAtLevel T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₃ A V, ∀ u' ∈ WeightOneHoms₃ A V,
        θ (weightFormRatio T.toPre0 V u u') = weightFormRatio T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (e3_rel hGal hOm T T' hgood P).1) (fun P => (e3_rel hGal hOm T T' hgood P).2)
    (e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : formOfWeightFunction T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := e3_res hGal hOm T hV hW hWV hu'
    have r2 := e3_res hGal hOm T' hV hW hWV hu'
    have h' : formOfWeightFunction T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [weightFormRatio, weightFormRatio, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem isOpen_conj_and_conj_form_mem (hConj : ConjugationStatement p) (T : Pre A) (f : CrossedProductGroup A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) :
    IsOpen (conjugateSubgroup₃ f V : Set X.F) ∧ e3_tr f w ∈ WeightOneHoms₃ A (conjugateSubgroup₃ f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjugateSubgroup₃ f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_uniq (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (ψ1 ψ2 : T.KK →+* T.KK)
    (h0 : ∀ s : Qb p, ψ1 (algebraMap (Qb p) T.KK s) = ψ2 (algebraMap (Qb p) T.KK s))
    (h1 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₃ A V, ∀ w' ∈ WeightOneHoms₃ A V,
      ψ1 (weightFormRatio T.toPre0 V w w') = ψ2 (weightFormRatio T.toPre0 V w w')) : ψ1 = ψ2 := by
  let S : IntermediateField (Qb p) T.KK := Subfield.toIntermediateField (RingHom.eqLocusField ψ1 ψ2) h0
  have hS : IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h1 i.1.1 i.2.1 i.1.2.1 i.2.2.1 i.1.2.2 i.2.2.2.1
  rw [e3_top hGal hOm T hT] at hS
  ext z
  exact hS IntermediateField.mem_top

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem conjOnKernel_eq₂ (f : CrossedProductGroup A) (v : X.F) : conjOnKernel₂ f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  unfold conjOnKernel₂
  rw [CrossedProductTowers.CrossedProductGroup.conj_inl]
  rfl

def locallyFixedSubfield {K : Type*} [Field K] (ψ : CrossedProductGroup A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : CrossedProductGroup A, f.left ∈ N → galoisComponent f ∈ U → ψ f z = z}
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

theorem e3_w_one {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_conjugateSubgroup_eq_and_transport_eqOn {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃ A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : CrossedProductGroup A, f.left ∈ V → galoisComponent f ∈ U →
      conjugateSubgroup₃ f V = V ∧ Set.EqOn (e3_tr f w) w V := by
  obtain ⟨_, hadd, U0, hU0, hUw⟩ := hw
  obtain ⟨U1, hU1, -, hco⟩ := A.co_small V hV
  refine ⟨U0 ⊓ U1, hU0.inter hU1, fun f hf hσ => ?_⟩
  have hUw' : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v := fun u hu => hUw u hu.1
  have hgood : ∀ g : CrossedProductGroup A, g.left ∈ V → galoisComponent g ∈ U0 ⊓ U1 → ∀ v ∈ V, conjOnKernel₂ g v ∈ V := by
    intro g hg hgσ v hv
    rw [conjOnKernel_eq₂]
    exact V.mul_mem (V.mul_mem hg (hUw' g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : galoisComponent f⁻¹ ∈ U0 ⊓ U1 := by rw [galoisComponent_inv₃]; exact (U0 ⊓ U1).inv_mem hσ
  have hr : ((f.right : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ
  have hr' : ((f.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U0 ⊓ U1 := hσ'
  have hf' : (f⁻¹).left ∈ V := by
    rw [CrossedProductTowers.CrossedProductGroup.inv_left]
    exact V.mul_mem (V.inv_mem (hco _ _ hr'.2 hr.2)) (hUw' (f.right)⁻¹ hr' _ (V.inv_mem hf)).1
  have hcV : conjugateSubgroup₃ f V = V := by
    ext v
    rw [mem_conjugateSubgroup_iff₄]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [conjOnKernel_conjOnKernel_inv₂] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : conjOnKernel₂ f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := conjOnKernel₂ f⁻¹ v
  have hv' : v = conjOnKernel₂ f y := (conjOnKernel_conjOnKernel_inv₂ f v).symm
  have hρ := hUw' f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one ⟨‹_›, hadd, U0, hU0, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (galoisComponent f) * galoisComponent f • w y = w v
  rw [hv', conjOnKernel_eq₂, hsplit, hρ.2]
end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.E3
end
