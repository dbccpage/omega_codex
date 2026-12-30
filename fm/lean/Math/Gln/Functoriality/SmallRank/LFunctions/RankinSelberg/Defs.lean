import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.PeriodicMeanZeroBound
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.UnitaryStructure
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
abbrev G (K : Type) [Field K] [NumberField K] (n : ℕ) := GA K (Fin n)
abbrev ArchimedeanGL₃ (K : Type) [Field K] [NumberField K] (n : ℕ) := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanGL₂ (RP K) (CP K) n
abbrev ArchimedeanMatrixAlgebra₂ (K : Type) [Field K] [NumberField K] (n : ℕ) := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n
abbrev GF (K : Type) [Field K] [NumberField K] (n : ℕ) := GL (Fin n) (FiniteAdeles₄ K)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
instance (priority := high) gMeas : MeasurableSpace (G K n) := LocalHarmonicAnalysis.NumberFieldFlath.measurableSpace_adelicGL
instance gBorel : BorelSpace (G K n) := ⟨rfl⟩
instance (priority := high) giMeas : MeasurableSpace (ArchimedeanGL₃ K n) := borel _
instance giBorel : BorelSpace (ArchimedeanGL₃ K n) := ⟨rfl⟩
def rI : ArchimedeanGL₃ K n →* ArchimedeanMatrixAlgebra₂ K n := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r
def uI (M : ArchimedeanMatrixAlgebra₂ K n) : ArchimedeanGL₃ K n := if h : ∃ g, rI g = M then h.choose else 1
def lc (φ : G K n → ℂ) (g : G K n) (M : ArchimedeanMatrixAlgebra₂ K n) : ℂ := φ (g * (uI M, 1))
def Sm (φ : G K n → ℂ) : Prop := ∀ g, ContDiffOn ℝ ∞ (lc φ g) (range rI)
def RightDerivativesBounded₂ (k : ℕ) (B : ℝ) (φ : G K n → ℂ) : Prop := ∀ i ≤ k, ∀ g, ‖iteratedFDeriv ℝ i (lc φ g) 1‖ ≤ B
def Fix (U : Subgroup (GF K n)) (φ : G K n → ℂ) : Prop := ∀ u ∈ U, ∀ g, φ (g * (1, u)) = φ g
structure Au (φ : G K n → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
structure Cu (φ : G K n → ℂ) : Prop extends Au φ where
  cuspidalTranslate : ∀ g, LocalHarmonicAnalysis.StrongMultiplicityOne₂.HasVanishingConstantTerms₂ (res1 (SymplecticTransfer.rt g φ))
structure IsSmoothBoundedCuspidal (φ : G K n → ℂ) : Prop extends Cu φ where
  sm : Sm φ
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U φ
  bd : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ
def HasModerateGrowth₃ (r : ℕ) (B : ℝ) (φ : G K n → ℂ) : Prop :=
  ∀ h, ‖φ h‖ ≤ B * (max (max 1 (max (dd h)⁻¹ (dd' h)⁻¹)) (max (ad h) (ad h)⁻¹)) ^ r
def ti (φ : G K n → ℂ) (g : G K n) : ℂ := φ (iT g)
variable (K) in
def χb (b : Bool) : AddChar (AdeleRingProduct K) ℂ := if b then χK K else (χK K)⁻¹
def ψb (b : Bool) (v : Pl K) : AddChar (AdelicSymplecticBasics.Fv K v) Circle := if b then LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v else (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹
def cb (b : Bool) (u : ArchimedeanGL₃ K n) : ℂ := if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)
def PartialWhittakerCoefficient (χ : AddChar (AdeleRingProduct K) ℂ) (k : ℕ) (φ : G K n → ℂ) (g : G K n) : ℂ :=
  ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K k, φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K k
theorem WK_eq_Wk_res1_rt (χ : AddChar (AdeleRingProduct K) ℂ) (k) (φ : G K n → ℂ) (g) :
    PartialWhittakerCoefficient χ k φ g = LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicPartialWhittaker χ k (res1 (SymplecticTransfer.rt g φ)) 1 := by
  simp only [PartialWhittakerCoefficient, LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicPartialWhittaker, mul_one]; rfl
def em (h : n ≤ m) : G K n →* G K m := MonoidHom.mk' (fun g => LocalHarmonicAnalysis.FlathNumberField.tG (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (jG g))) fun a b => by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
def archimedeanEmbedding (h : n ≤ m) (x : ArchimedeanGL₃ K n) : ArchimedeanGL₃ K m := (em (K := K) h (x, 1)).1
def bl {A : Type} [CommRing A] (m : ℕ) (h : GL (Fin n) A) (x : Fin j → Fin n → A) : GL (Fin m) A :=
  toGL (of fun a b => if hb : b.val < n then
      (if ha : a.val < n then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - n < j then x ⟨a - n, hj⟩ ⟨b, hb⟩ else 0)
    else if a = b then 1 else 0)
def adelicBlockElement (m : ℕ) (h : G K n) (x : Fin j → Fin n → AdeleRingProduct K) : G K m := LocalHarmonicAnalysis.FlathNumberField.tG (bl m (jG h) x)
def archimedeanBlockElement (m : ℕ) (h : ArchimedeanGL₃ K n) (x : Fin j → Fin n → ArchimedeanCompletionProduct K) : ArchimedeanGL₃ K m := (adelicBlockElement (K := K) m (h, 1) fun a b => (x a b, 0)).1
def wm (A : Type) [CommRing A] (m n : ℕ) : GL (Fin m) A := toGL (of fun a b =>
  if a.val < n then (if a = b then 1 else 0) else if a.val + b.val + 1 = m + n then 1 else 0)
def du (n : ℕ) (φ : G K m → ℂ) : G K m → ℂ := SymplecticTransfer.rt (rationalToAdelicGL₄ K _ (wm K m n)) (ti φ)
def adI (h : ArchimedeanGL₃ K n) : ℝ := ad (K := K) (ι := Fin n) (h, 1)
def lr (g : G K n) : AdelicRowVector K (Fin n) := act (rv (SymplecticTransfer.eA n K)) g
def pW (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (g : G K n) : ℂ := w g.1 * ∏ᶠ v, W v (cp v g.2)
def AeS (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop :=
  ∀ᶠ v in cofinite, W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g
def Adm (b : Bool) (π : Cusp K (Fin n)) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop :=
  (∀ v, W v ∈ Wh (π.loc v) (ψb b v)) ∧ AeS W
def Fac (b : Bool) (π : Cusp K (Fin n)) (w : ArchimedeanGL₃ K n → ℂ) : Prop :=
  ∀ W, Adm b π W → ∃ φ ∈ π.1, IsSmoothBoundedCuspidal φ ∧ PartialWhittakerCoefficient (χb K b) 1 φ = pW w W
abbrev Op (K : Type) [Field K] [NumberField K] (n : ℕ) := (ArchimedeanGL₃ K n → ℂ) → ArchimedeanGL₃ K n → ℂ
def lift (T : Op K n) (φ : G K n → ℂ) (g : G K n) : ℂ := T (fun x => φ (x, g.2)) g.1
structure GoodOp (T : Op K n) : Prop where
  hom : ∀ (c : ℂ) w, T (c • w) = c • T w
  sc : ∀ φ, IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal (lift T φ)
  mem : ∀ π : Cusp K (Fin n), π.Unitary → ∀ φ ∈ π.1, IsSmoothBoundedCuspidal φ → lift T φ ∈ π.1
  wk : ∀ χ k φ, IsNondegenerateAdeleCharacter χ → IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient χ k (lift T φ) = lift T (PartialWhittakerCoefficient χ k φ)
variable (K n) in
def ΓR (k : ℕ) : Subgroup (G K n) := (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n k K).map (rationalToAdelicGL₄ K _)
def IsRationalFundamentalDomain (k : ℕ) (μ : Measure (G K n)) (D : Set (G K n)) : Prop := IsFundamentalDomain (ΓR K n k) D μ
variable (K n) in
def ArchUnipotent : Subgroup (ArchimedeanGL₃ K n) := Subgroup.closure {u | IsArchimedeanUnitriangular u}
instance (priority := high) measurableSpace_archUnipotent : MeasurableSpace (ArchUnipotent K n) := borel _
def IsSec (ν : Measure (ArchimedeanGL₃ K n)) : Prop := SFinite ν ∧ ∃ (μ : Measure (ArchimedeanGL₃ K n)) (l : Measure (ArchUnipotent K n)), μ.IsHaarMeasure ∧
  l.IsHaarMeasure ∧ ∀ f : ArchimedeanGL₃ K n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν
def GlobalRankinSelbergIntegral₂ (h : n ≤ m) (χ : AddChar (AdeleRingProduct K) ℂ) (μ : Measure (G K n)) (D : Set (G K n)) (φ : G K m → ℂ) (φ' : G K n → ℂ)
    (s : ℂ) : ℂ := ∫ x in D, PartialWhittakerCoefficient χ (n + 1) φ (em h x) * φ' x * (ad x : ℂ) ^ (s - ((m : ℂ) - n) / 2) ∂μ
end RankinSelbergTheory
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
section tw
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
structure ContinuousUnitaryCharacter (G : Type) [Group G] [TopologicalSpace G] where
  c : G →* ℂ
  cont : Continuous c
  nrm : ∀ g, ‖c g‖ = 1
def ContinuousUnitaryCharacter.comp (c : ContinuousUnitaryCharacter H) (j : G →* H) (hj : Continuous j) : ContinuousUnitaryCharacter G := ⟨c.c.comp j, c.cont.comp hj, fun _ => c.nrm _⟩
theorem ContinuousUnitaryCharacter.mi (c : ContinuousUnitaryCharacter G) (g) : c.c g * c.c g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem ContinuousUnitaryCharacter.im (c : ContinuousUnitaryCharacter G) (g) : c.c g⁻¹ * c.c g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
def ContinuousUnitaryCharacter.inv [IsTopologicalGroup G] (c : ContinuousUnitaryCharacter G) : ContinuousUnitaryCharacter G :=
  ⟨⟨⟨fun g => c.c g⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩, c.cont.comp continuous_inv, fun _ => c.nrm _⟩
def twρ (E : URep G) (c : ContinuousUnitaryCharacter G) : G →* (E.E ≃ₗᵢ[ℂ] E.E) where
  toFun g := { toFun := fun x => c.c g • E.ρ g x
               invFun := fun x => c.c g⁻¹ • E.ρ g⁻¹ x
               map_add' := fun _ _ => by simp
               map_smul' := fun _ _ => by simp [smul_comm (c.c g)]
               left_inv := fun x => by
                 simp only [map_smul, smul_smul, c.im, one_smul, ← (ur E).mul, inv_mul_cancel, (ur E).one]
               right_inv := fun x => by
                 simp only [map_smul, smul_smul, c.mi, one_smul, ← (ur E).mul, mul_inv_cancel, (ur E).one]
               norm_map' := fun x => by simp [norm_smul, c.nrm] }
  map_one' := LinearIsometryEquiv.ext fun x => by show c.c 1 • E.ρ 1 x = x; simp
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    show c.c _ • E.ρ _ x = c.c g • E.ρ g (c.c h • E.ρ h x)
    simp [smul_smul]
abbrev twU (E : URep G) (c : ContinuousUnitaryCharacter G) : URep G :=
  { E := E.E, ρ := twρ E c, cont := fun x => c.cont.smul (E.cont x), nontriv := E.nontriv
    irr := fun W a b => E.irr W a fun g x hx => by
      have := W.smul_mem (c.c g⁻¹) (b g x hx)
      rwa [show twρ E c g x = c.c g • E.ρ g x from rfl, smul_smul, c.im, one_smul] at this }
theorem twρ_ap (E : URep G) (c : ContinuousUnitaryCharacter G) (g x) : twρ E c g x = c.c g • E.ρ g x := rfl
theorem hom_tw {A : URep G} {E : URep H} {j : G →* H} (hj : Continuous j) (c : ContinuousUnitaryCharacter H) (h : BoundedIntertwiners A (ur E) j ≠ ⊥) :
    BoundedIntertwiners (twU A (c.comp j hj)) (ur (twU E c)) j ≠ ⊥ := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  exact (Submodule.ne_bot_iff _).2 ⟨T, fun g u => (map_smul T _ _).trans (congrArg _ (hT g u)), T0⟩
theorem cc_mul {a : G → ℂ} (h : Cc a) (c : ContinuousUnitaryCharacter G) : Cc fun g => a g * c.c g := ⟨h.1.mul c.cont, h.2.mul_right⟩
variable [IsTopologicalGroup G] {N : G → Prop} {χ χ' : G → ℂ} {E : URep G} {Λ : (G → ℂ) → E.E → ℂ}
theorem wf_tw (c : ContinuousUnitaryCharacter G) (h : IsWhittakerFunctionalForm N χ (twU E c.inv) Λ) (h1 : ∀ u, N u → c.c u = 1) :
    IsWhittakerFunctionalForm N χ E fun a x => Λ (fun g => a g * c.c g) x where
  add a b ha hb x := by
    simp only [Pi.add_apply, add_mul]; exact h.add _ _ (cc_mul ha c) (cc_mul hb c) x
  smul z a ha x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact h.smul z _ (cc_mul ha c) x
  add' a ha := h.add' _ (cc_mul ha c)
  smul' a ha := h.smul' _ (cc_mul ha c)
  bd K hK := (h.bd K hK).imp fun C hC a ha hs M hM => hC _ (cc_mul ha c) (fun g e => hs g (left_ne_zero_of_mul e)) M
    fun g => by rw [norm_mul, c.nrm, mul_one]; exact hM g
  right a ha k x := by
    have := h.right _ (cc_mul ha c) k (c.c k⁻¹ • x)
    rw [twρ_ap, map_smul, smul_smul, show c.inv.c k⁻¹ = c.c k⁻¹⁻¹ from rfl, c.im, one_smul] at this
    have c2 : Cc fun g => a (g * k) * c.c (g * k) := ⟨(cc_mul ha c).1.comp (continuous_mul_const k),
      (cc_mul ha c).2.comp_homeomorph (Homeomorph.mulRight k)⟩
    rw [← this, h.smul' _ c2, ← h.smul _ _ c2]
    congr 1; funext g
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (-(a (g * k) * c.c g)) * c.im k
  left a ha u hu x := by
    rw [← h.left _ (cc_mul ha c) u hu x]
    congr 1; funext g
    have := c.mi u
    rw [h1 u hu, one_mul] at this
    rw [map_mul, this, one_mul]
theorem cc_l {a : G → ℂ} (h : Cc a) (d : G) : Cc fun g => a (d * g) :=
  ⟨h.1.comp (continuous_const_mul d), h.2.comp_homeomorph (Homeomorph.mulLeft d)⟩
theorem whittakerFunctional_conj (h : IsWhittakerFunctionalForm N χ E Λ) (d : G) (h1 : ∀ u, N u → N (d⁻¹ * u * d) ∧ χ (d⁻¹ * u * d) = χ' u) :
    IsWhittakerFunctionalForm N χ' E fun a x => Λ (fun g => a (d * g)) x where
  add a b ha hb x := h.add _ _ (cc_l ha d) (cc_l hb d) x
  smul z a ha x := h.smul z _ (cc_l ha d) x
  add' a ha := h.add' _ (cc_l ha d)
  smul' a ha := h.smul' _ (cc_l ha d)
  bd K hK := (h.bd _ ((Homeomorph.mulLeft d).isCompact_preimage.2 hK)).imp fun C hC a ha hs M hM =>
    hC _ (cc_l ha d) (fun g e => hs _ e) M fun g => hM _
  right a ha k x := by simpa only [mul_assoc] using h.right _ (cc_l ha d) k x
  left a ha u hu x := by
    rw [← (h1 u hu).2, ← h.left _ (cc_l ha d) _ (h1 u hu).1 x]
    congr 1; funext g; congr 1; group
end tw
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem duB (b : Bool) (E : URep (ArchimedeanGL₃ K n)) {Λ Λ'} (h : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E Λ) (h' : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E Λ') {a0 x0}
    (t : (glL _ _ n).Test a0) (h0 : Λ (fun g => a0 (rI g)) x0 ≠ 0) : ∃ c : ℂ, ∀ a, (glL _ _ n).Test a →
      ∀ x, Λ' (fun g => a (rI g)) x = c * Λ (fun g => a (rI g)) x := by
  cases b
  swap
  · exact StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E Λ Λ' h h' a0 x0 t h0
  let d : ArchimedeanGL₃ K n := (fun _ => dSign n ℝ, fun _ => dSign n ℂ)
  have k : ∀ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular (d⁻¹⁻¹ * u * d⁻¹) ∧ cb false (d⁻¹⁻¹ * u * d⁻¹) = genericUnipotentCharacter u := fun u hu => by
    rw [inv_inv]
    refine ⟨⟨fun w => (hu.1 w).conj_diagonalGL _, fun w => (hu.2 w).conj_diagonalGL _⟩, ?_⟩
    have e1 : ∀ w, supA ((d * u * d⁻¹).1 w).val = -supA (u.1 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    have e2 : ∀ w, supA ((d * u * d⁻¹).2 w).val = -supA (u.2 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    simp only [cb, genericUnipotentCharacter, e1, e2, Bool.false_eq_true, if_false, Complex.neg_re, mul_neg, Finset.sum_neg_distrib, ← neg_add,
      Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]
  have e : ∀ (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) g, a (rI d * rI (d⁻¹ * g)) = a (rI g) := fun a g => by rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨c, hc⟩ := StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E _ _ (whittakerFunctional_conj h _ k) (whittakerFunctional_conj h' _ k) _ x0 (test_l t d)
    (fun z => h0 ((congrArg (Λ · x0) (funext (e a0))).symm.trans z))
  refine ⟨c, fun a ta x => ?_⟩
  have := hc _ (test_l ta d) x
  rwa [show (fun g => a ((glL _ _ n).r d * (glL _ _ n).r (d⁻¹ * g))) = _ from funext (e a)] at this
section rp
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, T2Space (G v)] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H)
  {N : ∀ v, Set (G v)} {χ : ∀ v, G v → ℂ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
theorem restrictedProduct_exists_factorizable (hU : ∀ v, LocalWhittakerUniqueness (N v) (χ v)) (hS : ∀ᶠ v in cofinite, SphOne (N v) (χ v) (R.Kc v 0))
    (ha : Admis τ) (hi : Irred τ) (hu : IsUnitarizableSmooth τ) {Λ : Y →ₗ[ℂ] ℂ} (hΛ : R.IsWhittakerAtEveryPlace N χ τ Λ) (h0 : Λ ≠ 0)
    (W : ∀ v, G v → ℂ) (h1 : ∀ v, ∃ y, ∀ g, W v g = Λ (τ (R.emb v g) y)) (h2 : ∀ᶠ v in cofinite, Sph (R.Kc v 0) (W v)) :
    ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h) := by
  classical
  obtain ⟨-, ⟨𝒰, u1, -, u2⟩, u3⟩ := LocalHarmonicAnalysis.RestrictedProductData.restrictedProductWhittakerUniqueness_holds R N χ hU hS Y τ ha hi hu Λ hΛ h0
  refine u3 𝒰 (fun v => (u1 v).1) u2 W ⟨fun v => ?_, h2⟩
  obtain ⟨y, hy⟩ := h1 v
  rw [funext hy]
  refine Submodule.span_induction (p := fun f _ => (fun g => f (R.emb v g)) ∈ 𝒰 v) ?_ (zero_mem _)
    (fun _ _ _ _ p q => add_mem p q) (fun c _ _ p => Submodule.smul_mem _ c p) (u2 y)
  rintro _ ⟨W, hW, rfl⟩
  convert Submodule.smul_mem _ (∏ᶠ w, if w ∈ ({v} : Finset I) then 1 else W w 1) (hW.1 v) using 1
  funext g
  dsimp only
  rw [LocalHarmonicAnalysis.RestrictedProductData.fp_S (R.ae_one hW.2 _) {v}, Finset.prod_singleton, R.ev_emb, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 2; funext w
  split_ifs with o
  · rfl
  · rw [R.ev_ne _ _ _ (by simpa using o)]
theorem restrictedProduct_exists_local_component (ha : Admis τ) (hi : Irred τ) (hu : IsUnitarizableSmooth τ) {Λ : Y →ₗ[ℂ] ℂ} (h0 : Λ ≠ 0) (v) :
    ∃ (ρ : AutomorphicComparison.Rp (G v)) (T : ρ.Y →ₗ[ℂ] Y), ρ.Good ∧ (∀ g y, T (ρ.π g y) = τ (R.emb v g) (T y)) ∧ Λ ∘ₗ T ≠ 0 := by
  obtain ⟨ip, p1, p2, p3⟩ := hu
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := smoothFlathProperty_holds _ _ _ _ (R.fl2 v) Y τ ip ha hi ⟨p1, p2⟩ p3
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨T0, hT⟩ : ∃ T0 : AlgebraicIntertwiners υ τ (R.emb v), Λ ∘ₗ T0.1 ≠ 0 := by
    by_contra! e
    refine h0 (LinearMap.ext fun y => ?_)
    obtain ⟨m, ι, q, -, -, -, -, s⟩ := pk.split {y}
    rw [← s y (Finset.mem_singleton_self _), map_sum]
    exact Finset.sum_eq_zero fun a _ => LinearMap.congr_fun (e (ι a)) _
  exact ⟨⟨U, υ⟩, T0.1, ⟨pk.admU.1, u1⟩, T0.2, hT⟩
end rp
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RootExchange₂
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg CellEstimates.MirabolicSeriesAndConstantTerms
variable {A B : Type} [CommRing A] [CommRing B] {m n j k : ℕ}
theorem toGL_eq' {M} {g : GL (Fin m) A} (h : g.val = M) : toGL M = g :=
  Units.ext ((Classical.epsilon_spec (p := fun x : GL (Fin m) A => x.val = M) ⟨g, h⟩).trans h.symm)
theorem blockElement_eq_mul_lower (h : n ≤ m) (g : GL (Fin n) A) (x : Fin j → Fin n → A) : bl m g x = emb h g * lw h (of x) :=
  toGL_eq' (Matrix.ext fun a b => by
    rw [embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply]
    simp only [of_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp)
theorem weylElement_eq_inv_permGL (h : n ≤ m) : wm A m n = (permGL _ (sg h))⁻¹ := toGL_eq' (Matrix.ext fun a b => by
  have := a.2
  have := b.2
  rw [← mul_one (permGL _ _)⁻¹, permGL_inv_mul]
  simp only [Units.val_one, one_apply, Fin.ext_iff, tailReversal_val, of_apply]
  split_ifs <;> first | rfl | omega)
abbrev gm (f : A →+* B) : GL (Fin m) A →* GL (Fin m) B := GeneralLinearGroup.map f
theorem gm_ap (f : A →+* B) (g : GL (Fin m) A) (a b) : (gm f g).val a b = f (g.val a b) := rfl
theorem emb_map (f : A →+* B) (h : n ≤ m) (g : GL (Fin n) A) : gm f (emb h g) = emb h (gm f g) :=
  Units.ext (Matrix.ext fun a b => by
    simp only [gm_ap, emb_val, upperLeftEmbedMatrix_apply, one_apply]; split_ifs <;> simp)
theorem map_lw (f : A →+* B) (h : n ≤ m) (x : Fin j → Fin n → A) : gm f (lw h (of x)) = lw h (of fun a b => f (x a b)) :=
  Units.ext (Matrix.ext fun a b => by
    simp only [gm_ap, lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, one_apply, map_add, of_apply]; split_ifs <;> simp)
theorem map_blockElement (f : A →+* B) (h : n ≤ m) (g : GL (Fin n) A) (x : Fin j → Fin n → A) :
    gm f (bl m g x) = bl m (gm f g) fun a b => f (x a b) := by rw [blockElement_eq_mul_lower h, blockElement_eq_mul_lower h, map_mul, emb_map, map_lw]
theorem map_weylElement (f : A →+* B) (h : n ≤ m) : gm f (wm A m n) = wm B m n := by
  rw [weylElement_eq_inv_permGL h, weylElement_eq_inv_permGL h, map_inv]; congr 1
  exact Units.ext (Matrix.ext fun a b => by simp only [gm_ap, permGL, submatrix_apply, one_apply]; split_ifs <;> simp)
theorem wm_conj_apply (h : n ≤ m) (g : GL (Fin m) A) (a b) : (wm A m n * g * (wm A m n)⁻¹).val a b = g.val (sg h a) (sg h b) := by
  rw [weylElement_eq_inv_permGL h, inv_inv, mul_permGL, permGL_inv_mul]
theorem invTranspose_weylElement (h : n ≤ m) : invTranspose (wm A m n) = (wm A m n)⁻¹ := Units.ext (Matrix.ext fun a b => by
  have := a.2
  have := b.2
  rw [weylElement_eq_inv_permGL h]
  simp only [invTranspose, inv_inv, permGL, transpose_apply, submatrix_apply, id, one_apply, Fin.ext_iff, tailReversal_val]
  split_ifs <;> first | rfl | omega)
theorem wm_conj_emb (h : n ≤ m) (g : GL (Fin n) A) : wm A m n * emb h g * (wm A m n)⁻¹ = emb h g :=
  Units.ext (Matrix.ext fun a b => by
    have := a.2
    have := b.2
    rw [wm_conj_apply h]
    simp only [emb_val, upperLeftEmbedMatrix_apply, tailReversal_val, one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega)
theorem invTranspose_blockEmbedding (h : n ≤ m) (g : GL (Fin n) A) : invTranspose (emb h g) = emb h (invTranspose g) := Units.ext (Matrix.ext fun a b => by
  simp only [invTranspose, ← map_inv, emb_val, upperLeftEmbedMatrix_apply, transpose_apply, one_apply]
  split_ifs <;> first | rfl | tauto)
def wk (m n k : ℕ) : Fin m → ℤ := fun a => if a.val < n then -((n + k : ℕ) : ℤ) else -(a.val : ℤ)
theorem rad_add {wt : Fin m → ℤ} {u v : Matrix (Fin m) (Fin m) A} (hu : Rad wt u) (hv : Rad wt v) {a b} (h : a ≠ b)
    (l : wt a ≤ wt b + 1) : (u * v) a b = u a b + v a b := by
  rw [mul_apply, Finset.sum_eq_add_of_mem a b (by simp) (by simp) h fun c _ hc => ?_, hu a a le_rfl, hv b b le_rfl]
  · simp [add_comm]
  · by_cases e : wt a ≤ wt c
    · rw [hu a c e, one_apply_ne hc.1.symm, zero_mul]
    · rw [hv c b (by omega), one_apply_ne hc.2, mul_zero]
theorem sup_add {u v : Matrix (Fin m) (Fin m) A} (hu : Rad (wk m n k) u) (hv : Rad (wk m n k) v) :
    supA (u * v) = supA u + supA v := by
  simp only [superdiagonalSum_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with e
  · exact rad_add hu hv (fun c => by rw [c] at e; omega) (by simp only [wk]; split_ifs <;> omega)
  · simp
theorem sup_zero {u : Matrix (Fin m) (Fin m) A} (h : ∀ a b : Fin m, b.val = a + 1 → u a b = 0) : supA u = 0 := by
  rw [superdiagonalSum_fin]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by split_ifs with e; exacts [h a b e, rfl]
theorem superdiagonalSum_transpose_perm (h : n ≤ m) (hm : m = n + 1 + j) {u : Matrix (Fin m) (Fin m) A} (hu : Rad (wk m n j) u) :
    supA (of fun a b => u (sg h b) (sg h a)) = supA u := by
  rw [superdiagonalSum_fin, superdiagonalSum_fin, Finset.sum_comm]
  refine Fintype.sum_equiv (sg h) _ _ fun a => Fintype.sum_equiv (sg h) _ _ fun b => ?_
  have := a.2
  have := b.2
  have e1 := tailReversal_val h a
  have e2 := tailReversal_val h b
  have z : sg h a ≠ sg h b → wk m n j (sg h a) ≤ wk m n j (sg h b) → u (sg h a) (sg h b) = 0 := fun a b => by
    rw [hu _ _ b, one_apply_ne a]
  simp only [wk, ne_eq, Fin.ext_iff] at z
  rw [of_apply]
  split_ifs at * <;> first | rfl | omega | (rw [z] <;> omega)
def yk (c : Fin m) (t : Fin n → A) : GL (Fin m) A := xk c.2 (LeadingInclusionMatrix A c n *ᵥ t)
theorem yk_apply {c : Fin m} (h : n ≤ c) (t : Fin n → A) (a b) : (yk c t).val a b =
    if e : a.val < n ∧ b = c then t ⟨a, e.1⟩ else (1 : Matrix _ _ A) a b := by
  simp only [yk, xk_val_eq_xM, xM_apply_eq_dite, leadingInclusionMatrix_mulVec, Fin.ext_iff, one_apply]
  split_ifs <;> first | rfl | omega
theorem yk_map_add (c : Fin m) (s t : Fin n → A) : yk c (s + t) = yk c s * yk c t := by rw [yk, mulVec_add, columnUnipotent_add]; rfl
theorem map_yk (f : A →+* B) {c : Fin m} (h : n ≤ c) (t : Fin n → A) : gm f (yk c t) = yk c fun a => f (t a) :=
  Units.ext (Matrix.ext fun a b => by simp only [gm_ap, yk_apply h, one_apply]; split_ifs <;> simp)
theorem lw_single_apply (h : n ≤ m) (k : Fin j) (s : Fin n → A) (a b) : (lw h (of (Pi.single k s : Fin j → Fin n → A))).val a b =
    if e : a.val = n + k ∧ b.val < n then s ⟨b, e.2⟩ else (1 : Matrix _ _ A) a b := by
  simp only [lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, of_apply, Pi.single_apply, Fin.ext_iff, one_apply]
  have := k.2
  split_ifs <;> first | omega | simp
theorem comm (h : n ≤ m) (k : Fin j) {c : Fin m} (hc : c.val = n + k + 1) (s t : Fin n → A) :
    lw h (of (Pi.single k s : Fin j → Fin n → A)) * yk c t =
      xk c.2 (Pi.single ⟨n + k, by omega⟩ (s ⬝ᵥ t)) * (yk c t * lw h (of (Pi.single k s : Fin j → Fin n → A))) := by
  have := c.2
  let r : Fin m := ⟨n + k, by omega⟩
  have e1 : (lw h (of (Pi.single k s : Fin j → Fin n → A))).val = 1 + vecMulVec (Pi.single r 1) (LeadingInclusionMatrix A m n *ᵥ s) :=
    Matrix.ext fun a b => by
      simp only [lw_single_apply, Matrix.add_apply, vecMulVec_apply, leadingInclusionMatrix_mulVec, Pi.single_apply, Fin.ext_iff, one_apply, r]
      split_ifs <;> first | omega | tauto | simp
  have e2 : (yk c t).val = 1 + vecMulVec (LeadingInclusionMatrix A m n *ᵥ t) (Pi.single c 1) := by
    rw [yk, xk_val_eq_xM, xM, mulVec_mulVec, PP (by omega)]
  have e3 : (xk c.2 (Pi.single ⟨n + k, by omega⟩ (s ⬝ᵥ t))).val = 1 + (s ⬝ᵥ t) • vecMulVec (Pi.single r 1) (Pi.single c 1) :=
    Matrix.ext fun a b => by
      simp only [xk_val_eq_xM, xM_apply_eq_dite, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_apply, Fin.ext_iff, one_apply, r]
      split_ifs <;> first | omega | tauto | simp
  have d1 : (LeadingInclusionMatrix A m n *ᵥ s) ⬝ᵥ (LeadingInclusionMatrix A m n *ᵥ t) = s ⬝ᵥ t := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, PtP h, one_mulVec]
  have d2 : (Pi.single c 1 : Fin m → A) ⬝ᵥ (LeadingInclusionMatrix A m n *ᵥ t) = 0 := by rw [single_dotProduct, leadingInclusionMatrix_mulVec, dif_neg (by omega), mul_zero]
  have d3 : (Pi.single c 1 : Fin m → A) ⬝ᵥ (Pi.single r 1) = 0 := by
    rw [single_dotProduct, Pi.single_eq_of_ne (by simp [r, Fin.ext_iff]; omega), mul_zero]
  refine Units.ext ?_
  simp only [Units.val_mul, e1, e2, e3, mul_add, add_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, d1, d2, d3, smul_mul_assoc,
    zero_smul, vecMulVec_zero, smul_zero, add_zero, vecMulVec_smul]
  abel
theorem row_dec (h : n ≤ m) {γ : GL (Fin m) A} (hγ : γ ∈ rowGrp m n A) : ∃ g u, Col n u ∧ γ = u * emb h g := by
  have k : ∀ {γ : GL (Fin m) A}, γ ∈ rowGrp m n A → γ.val * LeadingInclusionMatrix A m n = LeadingInclusionMatrix A m n * ((LeadingInclusionMatrix A m n)ᵀ * γ.val * LeadingInclusionMatrix A m n) :=
    fun {γ} hγ => Matrix.ext fun a b => by
      rw [leadingInclusionMatrix_mul_apply, mul_leadingInclusionMatrix_apply h]
      split_ifs with e
      · rw [mul_leadingInclusionMatrix_apply h, leadingInclusionMatrix_transpose_mul_apply h]; rfl
      · have := b.2
        rw [hγ a _ (by omega) (Fin.le_def.2 (by simp; omega)), if_neg (by simp [Fin.ext_iff]; omega)]
  have k2 : ∀ {γ δ : GL (Fin m) A}, δ ∈ rowGrp m n A → γ * δ = 1 →
      ((LeadingInclusionMatrix A m n)ᵀ * γ.val * LeadingInclusionMatrix A m n) * ((LeadingInclusionMatrix A m n)ᵀ * δ.val * LeadingInclusionMatrix A m n) = 1 := fun {γ δ} a e => by
    rw [Matrix.mul_assoc _ (LeadingInclusionMatrix A m n), ← k a, Matrix.mul_assoc, ← Matrix.mul_assoc γ.val, ← Units.val_mul, e]; simp [PtP h]
  let g : GL (Fin n) A := ⟨_, _, k2 (inv_mem hγ) (mul_inv_cancel γ), k2 hγ (inv_mul_cancel γ)⟩
  have m1 : emb h g ∈ rowGrp m n A := fun a b l _ => by
    rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by omega)]; simp [one_apply, eq_comm]
  refine ⟨g, γ * (emb h g)⁻¹, fun a b l => ?_, by simp⟩
  by_cases e : b.val < n
  · have : (γ * (emb h g)⁻¹).val * LeadingInclusionMatrix A m n = LeadingInclusionMatrix A m n := by
      rw [← map_inv, Units.val_mul, Matrix.mul_assoc, emb_val, upperLeftEmbedMatrix_mul_leadingInclusion h, ← Matrix.mul_assoc, k hγ, Matrix.mul_assoc]
      exact (congrArg _ g.mul_inv).trans (Matrix.mul_one _)
    have := congrFun (congrFun this a) ⟨b, e⟩
    rw [mul_leadingInclusionMatrix_apply h] at this
    simpa [LeadingInclusionMatrix, Fin.ext_iff, eq_comm] using this
  · have l' : b.val ≤ a := by omega
    exact mul_mem hγ (inv_mem m1) a b (by omega) l'
section glob
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K]
theorem toAdelicGL_blockEmbedding_eq (h : n ≤ m) (g : G K n) : jG (em h g) = emb h (jG g) := jG_tG_eq_self _
theorem jG_block_eq_emb_mul_lw (h : n ≤ m) (g : G K n) (x : Fin j → Fin n → AdeleRingProduct K) : jG (adelicBlockElement m g x) = emb h (jG g) * lw h (of x) :=
  (jG_tG_eq_self _).trans (blockElement_eq_mul_lower h _ _)
theorem adelicBlockElement_eq_blockEmbedding_mul (h : n ≤ m) (g : G K n) (x : Fin j → Fin n → AdeleRingProduct K) : adelicBlockElement m g x = em h g * adelicBlockElement m 1 x := isClosedEmbedding_jG.injective (by
  simp only [map_mul, jG_block_eq_emb_mul_lw h, toAdelicGL_blockEmbedding_eq, map_one, one_mul])
theorem blockEmbedding_mul_adelicBlockElement (h : n ≤ m) (g g' : G K n) (x : Fin j → Fin n → AdeleRingProduct K) : em h g * adelicBlockElement m g' x = adelicBlockElement m (g * g') x := by
  rw [adelicBlockElement_eq_blockEmbedding_mul h g', adelicBlockElement_eq_blockEmbedding_mul h (g * g'), map_mul, mul_assoc]
theorem adelicBlockElement_mul_blockEmbedding (h : n ≤ m) (g : G K n) (x : Fin j → Fin n → AdeleRingProduct K) :
    adelicBlockElement m 1 x * em h g = adelicBlockElement m g fun a => act (x a) g := isClosedEmbedding_jG.injective (by
  simp only [map_mul, jG_block_eq_emb_mul_lw h, toAdelicGL_blockEmbedding_eq, map_one, one_mul, lw_mul_emb]; rfl)
theorem adelicBlockElement_zero (h : n ≤ m) (g : G K n) : adelicBlockElement m g (0 : Fin j → Fin n → AdeleRingProduct K) = em h g := isClosedEmbedding_jG.injective (by
  rw [jG_block_eq_emb_mul_lw h, toAdelicGL_blockEmbedding_eq, show of (0 : Fin j → Fin n → AdeleRingProduct K) = 0 from rfl, lowerUnipotent_zero₃, mul_one])
theorem continuous_lw_adelic (h : n ≤ m) : Continuous fun x : Fin j → Fin n → AdeleRingProduct K => lw h (of x) :=
  have c : Continuous fun x : Matrix (Fin j) (Fin n) (AdeleRingProduct K) => 1 + lM m x := by unfold lM; fun_prop
  Units.continuous_iff.2 ⟨c, c.comp (continuous_neg (G := Matrix (Fin j) (Fin n) (AdeleRingProduct K)))⟩
theorem continuous_adelicBlockElement (h : n ≤ m) (g : G K n) : Continuous (adelicBlockElement m g : (Fin j → Fin n → AdeleRingProduct K) → _) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 ((continuous_const.mul (continuous_lw_adelic h)).congr fun x => (jG_block_eq_emb_mul_lw h g x).symm)
theorem em_rat (h : n ≤ m) (γ : GL (Fin n) K) : em h (rationalToAdelicGL₄ K _ γ) = rationalToAdelicGL₄ K _ (emb h γ) := isClosedEmbedding_jG.injective (by
  rw [toAdelicGL_blockEmbedding_eq, adelicEmbedding_rational_eq_map, adelicEmbedding_rational_eq_map]; exact (emb_map _ h γ).symm)
theorem toAdelicGL_invTranspose (g : G K n) : jG (iT g) = invTranspose (jG g) := Units.ext (by
  rw [iT, jG_tG_eq_self]; exact congrArg (fun M => Mᵀ) (congrArg Units.val (map_inv jG g)))
theorem iT_em_comm (h : n ≤ m) (g : G K n) : iT (em h g) = em h (iT g) := isClosedEmbedding_jG.injective (by
  rw [toAdelicGL_invTranspose, toAdelicGL_blockEmbedding_eq, toAdelicGL_blockEmbedding_eq, toAdelicGL_invTranspose, invTranspose_blockEmbedding])
theorem jG_ratG_wm (h : n ≤ m) : jG (rationalToAdelicGL₄ K _ (wm K m n)) = wm (AdeleRingProduct K) m n := (adelicEmbedding_rational_eq_map _).trans (map_weylElement _ h)
theorem cp_snd_eq_map_jG (v : Pl K) (g : G K m) : cp v g.2 = gm ((ev v).comp (RingHom.snd _ _)) (jG g) := Units.ext rfl
theorem r1 (w) (g : G K m) : g.1.1 w = gm (LocalHarmonicAnalysis.FlathNumberField.eR w) (jG g) := Units.ext rfl
theorem r2 (w) (g : G K m) : g.1.2 w = gm (LocalHarmonicAnalysis.FlathNumberField.eC w) (jG g) := Units.ext rfl
theorem cp_block_eq_blk (h : n ≤ m) (v : Pl K) (g : G K n) (x : Fin j → Fin n → AdeleRingProduct K) :
    cp v (adelicBlockElement m g x).2 = AutomorphicRepresentationsGL.blk m (cp v g.2) fun a b => ev v (x a b).2 := by
  rw [cp_snd_eq_map_jG, adelicBlockElement, jG_tG_eq_self, map_blockElement _ h, ← cp_snd_eq_map_jG]; rfl
theorem cp_em_eq_emb (h : n ≤ m) (v : Pl K) (g : G K n) : cp v (em h g).2 = emb h (cp v g.2) := by
  rw [cp_snd_eq_map_jG, toAdelicGL_blockEmbedding_eq, emb_map, ← cp_snd_eq_map_jG]
theorem cp_em_eq_blk (h : n ≤ m) (v : Pl K) (g : G K n) (x : Fin 0 → Fin n → AdelicSymplecticBasics.Fv K v) :
    cp v (em h g).2 = AutomorphicRepresentationsGL.blk m (cp v g.2) x := by
  rw [← adelicBlockElement_zero (j := 0), cp_block_eq_blk h]; congr 1; exact Subsingleton.elim _ _
theorem cp_ratG_wm (h : n ≤ m) (v : Pl K) : cp v (rationalToAdelicGL₄ K _ (wm K m n)).2 = AutomorphicRepresentationsGL.partialLongWeylElement₂ m n v := by
  rw [cp_snd_eq_map_jG, jG_ratG_wm h, map_weylElement _ h]; rfl
theorem fst_adelicBlockElement (h : n ≤ m) (g : G K n) (x : Fin j → Fin n → AdeleRingProduct K) :
    (adelicBlockElement m g x).1 = archimedeanBlockElement m g.1 fun a b => (x a b).1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · rw [archimedeanBlockElement, r1, r1, adelicBlockElement, adelicBlockElement, jG_tG_eq_self, jG_tG_eq_self, map_blockElement _ h, map_blockElement _ h, ← r1, ← r1]; rfl
  · rw [archimedeanBlockElement, r2, r2, adelicBlockElement, adelicBlockElement, jG_tG_eq_self, jG_tG_eq_self, map_blockElement _ h, map_blockElement _ h, ← r2, ← r2]; rfl
theorem fst_em (h : n ≤ m) (g : G K n) : (em h g).1 = archimedeanEmbedding h g.1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · rw [archimedeanEmbedding, r1, r1, toAdelicGL_blockEmbedding_eq, toAdelicGL_blockEmbedding_eq, emb_map, emb_map, ← r1, ← r1]
  · rw [archimedeanEmbedding, r2, r2, toAdelicGL_blockEmbedding_eq, toAdelicGL_blockEmbedding_eq, emb_map, emb_map, ← r2, ← r2]
end glob
end RankinSelbergTheory.RootExchange₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetGlobal
open AutomorphicRepresentationsGL SymplecticTransfer
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def InT (T : Finset (Pl K)) (g : G K n) : Prop := ∀ v ∉ T, cA v g ∈ IntegralGLSubgroup v (Fin n)
def ker (a : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (T : Finset (Pl K)) (g : G K n) : ℂ :=
  if InT T g then a g.1 * ∏ v ∈ T, W v (cA v g) else 0
def Exp (v : Pl K) (W : GLv (Fin n) v → ℂ) (B : ℝ) (φ : G K n → ℂ) (l : ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (r : ι → GLv (Fin n) v),
    (∀ x, HasSum (fun i => if (r i)⁻¹ * x ∈ IntegralGLSubgroup v (Fin n) then c i else 0) (W x)) ∧ (Summable fun i => ‖c i‖) ∧
    ∑' i, ‖c i‖ ≤ B ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ x, φ (x * finitePlaceEmbeddingGL v k) = φ x) ∧ ∀ x, HasSum (fun i => c i * φ (x * finitePlaceEmbeddingGL v (r i))) (l * φ x)
theorem continuous_localComponent₅ (v : Pl K) : Continuous (cA (n := n) v) := (Loc.continuous_localComponent₂ v).comp continuous_snd
theorem isOpen_integralOutside (T : Finset (Pl K)) : IsOpen {g : G K n | InT T g} := by
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  have : Continuous fun x : G K n => g.2⁻¹ * x.2 := by fun_prop
  filter_upwards [(LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage this).mem_nhds (by simp)] with x hx v hv
  have := mul_mem (hg v hv) (Loc.mem_Kf.1 hx v)
  simpa [cA] using this
theorem eventually_integralOutside (g : G K n) : ∀ᶠ T : Finset (Pl K) in atTop, InT T g :=
  (eventually_ge_atTop (Loc.eventually_localComponent_mem_integral₂ g.2).toFinset).mono fun T h v hv => by_contra fun c => hv (h ((Set.Finite.mem_toFinset _).2 c))
variable {a : ArchimedeanGL₃ K n → ℂ} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} {T : Finset (Pl K)} {v : Pl K} {μ : Measure (G K n)}
theorem measurable_kernel_of_continuous (ha : Measurable a) (hW : ∀ v, Continuous (W v)) (T) : Measurable (ker a W T) :=
  Measurable.ite (isOpen_integralOutside T).measurableSet ((ha.comp continuous_fst.measurable).mul
    (continuous_finset_prod _ fun v _ => (hW v).comp (continuous_localComponent₅ v)).measurable) measurable_const
theorem ker_step (hv : v ∉ T) {ι : Type} {c : ι → ℂ} {r : ι → GLv (Fin n) v}
    (h : ∀ x, HasSum (fun i => if (r i)⁻¹ * x ∈ IntegralGLSubgroup v (Fin n) then c i else 0) (W v x)) (g) :
    HasSum (fun i => c i * ker a W T ((finitePlaceEmbeddingGL v (r i))⁻¹ * g)) (ker a W (insert v T) g) := by
  have e (i) (w) (hw : w ≠ v) : cA w ((finitePlaceEmbeddingGL v (r i))⁻¹ * g) = cA w g := by simp [cA_jF_eq_one_of_ne hw]
  have e1 (i) : InT T ((finitePlaceEmbeddingGL v (r i))⁻¹ * g) ↔ (r i)⁻¹ * cA v g ∈ IntegralGLSubgroup v (Fin n) ∧ InT (insert v T) g :=
    ⟨fun h => ⟨by simpa [cA_jF_eq_self] using h v hv, fun w hw => by
      rw [Finset.mem_insert, not_or] at hw; rw [← e i w hw.1]; exact h w hw.2⟩, fun h w hw => by
      by_cases k : w = v
      · subst k; simpa [cA_jF_eq_self] using h.1
      · rw [e i w k]; exact h.2 w (by simp [k, hw])⟩
  have e2 (i) : ∏ w ∈ T, W w (cA w ((finitePlaceEmbeddingGL v (r i))⁻¹ * g)) = ∏ w ∈ T, W w (cA w g) :=
    Finset.prod_congr rfl fun w hw => by rw [e i w (by rintro rfl; exact hv hw)]
  simp only [ker, e1, e2, Finset.prod_insert hv, Prod.fst_mul, Prod.fst_inv, Loc.finiteEmbedding_fst, inv_one, one_mul]
  by_cases k : InT (insert v T) g
  · simp only [k, and_true, if_true]
    simpa only [mul_ite, ite_mul, mul_zero, zero_mul, mul_left_comm (W v _)] using
      (h (cA v g)).mul_right (a g.1 * ∏ w ∈ T, W w (cA w g))
  · simpa [k] using hasSum_zero
variable [μ.IsHaarMeasure] (ha : Measurable a) (hW : ∀ v, Continuous (W v))
include ha hW
theorem step_norm (hv : v ∉ T) {B φ l} (h : Exp v (W v) B φ l) :
    ∫⁻ g, ‖ker a W (insert v T) g‖ₑ ∂μ ≤ ENNReal.ofReal B * ∫⁻ g, ‖ker a W T g‖ₑ ∂μ := by
  obtain ⟨ι, _, c, r, h1, h2, h3, -⟩ := h
  refine (lintegral_mono fun g => (ker_step hv h1 g).tsum_eq ▸ enorm_tsum_le_tsum_enorm).trans ?_
  have m := (measurable_kernel_of_continuous ha hW T).enorm
  rw [lintegral_tsum (f := fun i g => ‖c i * ker a W T ((finitePlaceEmbeddingGL v (r i))⁻¹ * g)‖ₑ) fun i =>
    (((measurable_kernel_of_continuous ha hW T).comp (measurable_const_mul _)).const_mul _).enorm.aemeasurable]
  have e (i) : ∫⁻ g, ‖c i * ker a W T ((finitePlaceEmbeddingGL v (r i))⁻¹ * g)‖ₑ ∂μ = ‖c i‖ₑ * ∫⁻ g, ‖ker a W T g‖ₑ ∂μ := by
    simp only [enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_mul_left_eq_self (fun g => ‖ker a W T g‖ₑ)]
  simp only [e]
  rw [ENNReal.tsum_mul_right]
  gcongr
  simp only [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h2]
  exact ENNReal.ofReal_le_ofReal h3
theorem step_int (hv : v ∉ T) {B φ l} (h : Exp v (W v) B φ l) (hφ : Continuous φ) {C} (hC : ∀ g, ‖φ g‖ ≤ C)
    (i : Integrable (ker a W T) μ) : ∫ g, ker a W (insert v T) g * φ g ∂μ = l * ∫ g, ker a W T g * φ g ∂μ := by
  obtain ⟨ι, _, c, r, h1, h2, -, h4, h5⟩ := h
  have i1 (i' : ι) : Integrable (fun g => ker a W T g * φ (finitePlaceEmbeddingGL v (r i') * g)) μ :=
    i.mul_bdd (hφ.comp (continuous_const_mul _)).aestronglyMeasurable (.of_forall fun g => hC _)
  have b (F : ι → G K n → ℂ) (hF : ∀ i, Integrable (F i) μ) (hb : ∀ i, ∫ g, ‖F i g‖ ∂μ ≤ (∫ g, ‖ker a W T g‖ ∂μ) * C) :=
    hasSum_integral_of_summable_integral_norm (F := fun i g => c i * F i g) (fun i => (hF i).const_mul _)
      ((h2.mul_right ((∫ g, ‖ker a W T g‖ ∂μ) * C)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun i => by
        simp only [norm_mul, integral_const_mul]; exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
  have b1 (i' : ι) : ∫ g, ‖ker a W T g * φ (finitePlaceEmbeddingGL v (r i') * g)‖ ∂μ ≤ (∫ g, ‖ker a W T g‖ ∂μ) * C := by
    rw [← integral_mul_const]
    exact integral_mono (i1 _).norm (i.norm.mul_const _) fun g => by
      simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have s1 := b _ i1 b1
  have s2 := b (fun i' g => ker a W T ((finitePlaceEmbeddingGL v (r i'))⁻¹ * g) * φ g)
    (fun i' => by simpa using (i1 i').comp_mul_left (finitePlaceEmbeddingGL v (r i'))⁻¹) fun i' => by
      simpa [← integral_mul_left_eq_self (fun g => ‖ker a W T ((finitePlaceEmbeddingGL v (r i'))⁻¹ * g)‖ * ‖φ g‖) (finitePlaceEmbeddingGL v (r i'))] using b1 i'
  have e (i') : ∫ g, c i' * (ker a W T ((finitePlaceEmbeddingGL v (r i'))⁻¹ * g) * φ g) ∂μ = ∫ g, c i' * (ker a W T g * φ (finitePlaceEmbeddingGL v (r i') * g)) ∂μ := by
    rw [← integral_mul_left_eq_self _ (finitePlaceEmbeddingGL v (r i'))]; simp
  simp only [e] at s2
  rw [← integral_const_mul]
  refine .trans ?_ ((s2.unique s1).trans ?_) <;> refine integral_congr_ae (.of_forall fun g => ?_)
  · simpa only [mul_assoc] using ((ker_step hv h1 g).mul_right (φ g)).tsum_eq.symm
  · by_cases k : InT T g
    · have k1 := k v hv
      have c1 (x) : finitePlaceEmbeddingGL v x * g = g * (finitePlaceEmbeddingGL v (cA v g))⁻¹ * finitePlaceEmbeddingGL v x * finitePlaceEmbeddingGL v (cA v g) := LocalHarmonicAnalysis.NumberFieldFlath.adelicGL_ext₃ (by simp [Loc.finiteEmbedding_fst]) fun w => by
        by_cases e : w = v
        · subst e; simp [cA_jF_eq_self]
        · simp [cA_jF_eq_one_of_ne e]
      have := ((h5 (g * (finitePlaceEmbeddingGL v (cA v g))⁻¹)).mul_left (ker a W T g)).tsum_eq
      rw [← map_inv, h4 _ (inv_mem k1), map_inv] at this
      simp only [c1, h4 _ k1, mul_left_comm (c _), mul_left_comm l, this]
    · simp [ker, k]
theorem multi {S : Finset (Pl K)} {B : Pl K → ℝ} {φ} {l : Pl K → ℂ} (B0 : ∀ v, 0 ≤ B v) (h : ∀ v ∉ S, Exp v (W v) (B v) φ (l v))
    (hφ : Continuous φ) {C} (hC : ∀ g, ‖φ g‖ ≤ C) (i : Integrable (ker a W S) μ) (T : Finset (Pl K)) (hT : Disjoint T S) :
    ∫⁻ g, ‖ker a W (T ∪ S) g‖ₑ ∂μ ≤ ENNReal.ofReal (∏ v ∈ T, B v) * ∫⁻ g, ‖ker a W S g‖ₑ ∂μ ∧
    ∫ g, ker a W (T ∪ S) g * φ g ∂μ = (∏ v ∈ T, l v) * ∫ g, ker a W S g * φ g ∂μ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.disjoint_insert_left] at hT
    obtain ⟨a1, a2⟩ := ih hT.2
    have hv' : v ∉ T ∪ S := by simp [hv, hT.1]
    rw [Finset.insert_union, Finset.prod_insert hv, Finset.prod_insert hv, ENNReal.ofReal_mul (B0 v), mul_assoc, mul_assoc,
      step_int ha hW hv' (h v hT.1) hφ hC ⟨(measurable_kernel_of_continuous ha hW _).aestronglyMeasurable,
        a1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top i.2)⟩, a2]
    exact ⟨(step_norm ha hW hv' (h v hT.1)).trans (by gcongr), rfl⟩
theorem euler {S T₀ : Finset (Pl K)} {B u : Pl K → ℝ} {φ} {l : Pl K → ℂ} (B0 : ∀ v, 0 ≤ B v) (hu : Summable u)
    (hB : ∀ᶠ v in cofinite, B v ≤ 1 + u v) (h : ∀ v ∉ S, Exp v (W v) (B v) φ (l v))
    (hφ : Continuous φ) {C} (hC : ∀ g, ‖φ g‖ ≤ C) (i : Integrable (ker a W S) μ) {k : G K n → ℂ} (mk : Measurable k)
    (hk : ∀ T, T₀ ⊆ T → ∀ g, InT T g → k g = a g.1 * ∏ v ∈ T, W v (cA v g)) : Integrable k μ ∧
      Tendsto (fun T => (∏ v ∈ T \ S, l v) * ∫ g, ker a W S g * φ g ∂μ) atTop (𝓝 (∫ g, k g * φ g ∂μ)) := by
  have m (T) (hT : S ⊆ T) := multi ha hW B0 h hφ hC i (T \ S) Finset.sdiff_disjoint
  have e (g) : ∀ᶠ T in atTop, k g = ker a W T g := by
    filter_upwards [eventually_integralOutside g, eventually_ge_atTop T₀] with T h1 h2
    rw [ker, if_pos h1, hk T h2 g h1]
  obtain ⟨M, hM⟩ := SymplecticTransfer.AbstractUnfolding.prod_bdd B0 hu hB
  have ik : Integrable k μ := by
    refine ⟨mk.aestronglyMeasurable, ?_⟩
    have := lintegral_liminf_le (μ := μ) (u := atTop) fun T : Finset (Pl K) => (measurable_kernel_of_continuous ha hW T).enorm
    simp only [fun g => (tendsto_const_nhds.congr' ((e g).mono fun T h => congrArg (‖·‖ₑ) h)).liminf_eq] at this
    refine (this.trans (liminf_le_of_frequently_le' ((eventually_ge_atTop S).mono fun T hT => ?_).frequently)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) i.2)
    have := (m T hT).1
    rw [Finset.sdiff_union_of_subset hT] at this
    exact this.trans (by gcongr; exact hM _)
  refine ⟨ik, (tendsto_integral_filter_of_dominated_convergence (F := fun T g => ker a W T g * φ g) (fun g => ‖k g‖ * C)
    (.of_forall fun T => ((measurable_kernel_of_continuous ha hW T).mul hφ.measurable).aestronglyMeasurable)
    ((eventually_ge_atTop T₀).mono fun T hT => .of_forall fun g => ?_) (ik.norm.mul_const C)
    (.of_forall fun g => tendsto_const_nhds.congr' ((e g).mono fun T h => by rw [h]))).congr' ?_⟩
  · rw [norm_mul, ker]
    split_ifs with h1
    · rw [← hk T hT g h1]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
    · simpa using mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  · filter_upwards [eventually_ge_atTop S] with T hT
    rw [← (m T hT).2, Finset.sdiff_union_of_subset hT]
end RankinSelbergTheory.GodementJacquetGlobal
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (arch_core maps_comp isCompact_adelicMaximalCompact₄)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cS (s : ℂ) (h : s.re = 0) : ContinuousUnitaryCharacter (G K n) where
  c := { toFun := fun g => Complex.exp (s * tG g)
         map_one' := by simp [tG_eq_zero_of_mem_KA (one_mem _)]
         map_mul' := fun a b => by rw [logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf }
  cont := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_logNormDet))
  nrm g := by show ‖Complex.exp _‖ = 1; simp [Complex.norm_exp, h]
variable {π π' : Cusp K (Fin n)}
abbrev tE (D : Dat π) (h : D.s.re = 0) : URep (G K n) := twU D.E (cS D.s h)
theorem hom_comp {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {A A' : URep G} {π : URep H}
    {j : G →* H} (h : BoundedIntertwiners A (ur A') (MonoidHom.id G) ≠ ⊥) (h' : BoundedIntertwiners A' (ur π) j ≠ ⊥) : BoundedIntertwiners A (ur π) j ≠ ⊥ := by
  have := A.nontriv
  obtain ⟨a, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨x, hx⟩ := hom_co h a
  exact hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_coefficient_eq A A' ha hx) h'
variable {𝕜 : Type} [RCLike 𝕜]
theorem range_cf_twU (A : URep (GL (Fin n) 𝕜)) (c : ContinuousUnitaryCharacter (GL (Fin n) 𝕜)) (hc : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), c.c k = 1) (a : A.E) :
    LinearMap.range (cf (twU A c) 1 a) = LinearMap.range (cf A c.c a) := by
  have e : ∀ u : A.E, (fun k => (twU A c).ρ k u) '' UnitaryMaximalCompact 𝕜 (Fin n) = (fun k => A.ρ k u) '' UnitaryMaximalCompact 𝕜 (Fin n) := fun u =>
    image_congr fun k hk => by rw [twρ_ap, hc k hk, one_smul]
  have f : ∀ (u : A.E) g, (1 : GL (Fin n) 𝕜 → ℂ) g * ⟪a, (twU A c).ρ g u⟫_ℂ = c.c g * ⟪a, A.ρ g u⟫_ℂ := fun u g => by
    rw [twρ_ap, inner_smul_right, Pi.one_apply, one_mul]
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨u, rfl⟩
  · exact ⟨⟨u.1, show FiniteDimensional ℂ (Submodule.span ℂ _) from e u.1 ▸ u.2⟩, funext fun g => (f u.1 g).symm⟩
  · exact ⟨⟨u.1, show FiniteDimensional ℂ (Submodule.span ℂ _) from (e u.1).symm ▸ u.2⟩, funext fun g => f u.1 g⟩
theorem ch1 : Ch (1 : GL (Fin n) 𝕜 → ℂ) := ⟨⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, by simp, by simp⟩
structure InfinitePlaceEmbedding₂ (j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n) (p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜) : Prop where
  cj : Continuous j0
  cp : Continuous p
  pj : ∀ a, p (j0 a) = a
  cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a
  k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n
  k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)
  he : ∃ e : ℝ, ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖
variable {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜}
theorem exists_archimedean_component (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π) (h : D.s.re = 0) {M} (hM : ShintaniLocalBaseChange.Comp ((MonoidHom.inl _ _).comp j0) π.1 M) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      Maps (MonoidHom.id _) M (LinearMap.range (cf A 1 a)) := by
  obtain ⟨e, he⟩ := P.he
  obtain ⟨A, χ, a, hA, e1, hχ, a0, hs⟩ := UnitaryTraceComparison.Arc.arch' D tp j0 p P.cj P.cp P.pj P.cm P.k1 P.k2 he
  have cj : Continuous ((MonoidHom.inl _ (GF K n)).comp j0) := (Continuous.prodMk_left 1).comp P.cj
  obtain rfl : χ = ((cS D.s h).comp _ cj).c := funext e1
  refine ⟨twU A ((cS D.s h).comp _ cj), a, a0, hom_tw cj (cS D.s h) hA, ?_⟩
  rw [range_cf_twU _ _ hχ.K]
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π _ cj (StandardMaximalCompactAdelic K n ⊓ (p.comp (MonoidHom.fst (ArchimedeanGL₃ K n) (GF K n))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_singleton.preimage (P.cp.comp continuous_fst))) inf_le_left (fun g k hk => Prod.ext (P.cm g k.1 hk.2) (by simp))
    (fun k hk => ⟨p k.1, P.k2 _ (mem_KA'.1 hk).1, (StandardMaximalCompactAdelic K n).mul_mem hk ((StandardMaximalCompactAdelic K n).inv_mem (mem_KA'.2 ⟨P.k1 _ (P.k2 _ (mem_KA'.1 hk).1),
      one_mem _⟩)), by simp [MonoidHom.mem_ker, P.pj]⟩) ⟨φ.1, h1, fun e => h0 (Subtype.ext e)⟩ (irrGK_range_coefficient A hχ a0) hs hM.1.1).1 hM.2
theorem exists_common_archimedean_component (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π) (h : D.s.re = 0) (D' : Dat π') (h' : D'.s.re = 0)
    (hM : ∃ M, ShintaniLocalBaseChange.Comp ((MonoidHom.inl _ _).comp j0) π.1 M ∧ ShintaniLocalBaseChange.Comp ((MonoidHom.inl _ _).comp j0) π'.1 M) :
    ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      BoundedIntertwiners A (ur (tE D' h')) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ := by
  obtain ⟨M, m, m'⟩ := hM
  obtain ⟨A, a, a0, x, y⟩ := exists_archimedean_component P D h m
  obtain ⟨A', a', a0', x', y'⟩ := exists_archimedean_component P D' h' m'
  exact ⟨A, x, hom_comp (UnitaryTraceComparison.Arc.hom_of_maps A A' ch1 a0 a0'
    (maps_comp m.1 (BadulescuRenardClassification.maps_symm m.1 (irrGK_range_coefficient A ch1 a0) y) y')) x'⟩
theorem plR (w : AutomorphicRepresentationsGL.RP K) : InfinitePlaceEmbedding₂ (n := n) ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) := by
  refine ⟨continuous_fst.comp (continuous_realPlaceEmbedding₂ w), (continuous_apply w).comp continuous_fst, by simp,
    fun a b h => Prod.ext (funext fun u => ?_) (by simp), fun k hk => ⟨fun u _ => ?_, one_mem _⟩,
    fun k hk => hk.1 w trivial, (Fintype.card (Fin n) * dK K : ℝ)⁻¹, fun g => ?_⟩
  · by_cases e : u = w
    · subst e; simp [show b.1 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one]
theorem plC (w : CP K) : InfinitePlaceEmbedding₂ (n := n) ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) := by
  refine ⟨continuous_fst.comp (continuous_complexPlaceEmbedding w), (continuous_apply w).comp continuous_snd, by simp,
    fun a b h => Prod.ext (by simp) (funext fun u => ?_), fun k hk => ⟨one_mem _, fun u _ => ?_⟩,
    fun k hk => hk.2 w trivial, (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2, fun g => ?_⟩
  · by_cases e : u = w
    · subst e; simp [show b.2 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
variable (K n) in
def ArchimedeanLocalGL : AutomorphicRepresentationsGL.RP K ⊕ CP K → Type
  | .inl _ => GL (Fin n) ℝ
  | .inr _ => GL (Fin n) ℂ
instance : ∀ i, Group (ArchimedeanLocalGL K n i)
  | .inl _ => inferInstanceAs (Group (GL (Fin n) ℝ))
  | .inr _ => inferInstanceAs (Group (GL (Fin n) ℂ))
instance : ∀ i, TopologicalSpace (ArchimedeanLocalGL K n i)
  | .inl _ => inferInstanceAs (TopologicalSpace (GL (Fin n) ℝ))
  | .inr _ => inferInstanceAs (TopologicalSpace (GL (Fin n) ℂ))
def pS : (∀ i, ArchimedeanLocalGL K n i) →* ArchimedeanGL₃ K n where
  toFun f := (fun w => f (.inl w), fun w => f (.inr w))
  map_one' := rfl
  map_mul' _ _ := rfl
theorem unitaryEquiv_of_local_components (E E' : URep (ArchimedeanGL₃ K n))
    (hR : ∀ w, ∃ A : URep (GL (Fin n) ℝ), BoundedIntertwiners A (ur E) ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)) ≠ ⊥ ∧
      BoundedIntertwiners A (ur E') ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)) ≠ ⊥)
    (hC : ∀ w, ∃ A : URep (GL (Fin n) ℂ), BoundedIntertwiners A (ur E) ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) ≠ ⊥ ∧
      BoundedIntertwiners A (ur E') ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) ≠ ⊥) : UEq E E' := by
  have eR : ∀ w, pS.comp (MonoidHom.mulSingle (ArchimedeanLocalGL K n) (.inl w)) =
      (MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w) := fun w => MonoidHom.ext fun g => by
    refine Prod.ext (funext fun u => ?_) (funext fun u => Pi.mulSingle_eq_of_ne (M := ArchimedeanLocalGL K n) (i' := .inr u) (by simp) g)
    by_cases e : u = w
    · subst e
      exact (Pi.mulSingle_eq_same (M := ArchimedeanLocalGL K n) _ g).trans (Pi.mulSingle_eq_same (M := fun _ => GL (Fin n) ℝ) u g).symm
    · exact (Pi.mulSingle_eq_of_ne (M := ArchimedeanLocalGL K n) (by simpa using e) g).trans
        (Pi.mulSingle_eq_of_ne (M := fun _ => GL (Fin n) ℝ) e g).symm
  have eC : ∀ w, pS.comp (MonoidHom.mulSingle (ArchimedeanLocalGL K n) (.inr w)) =
      (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w) := fun w => MonoidHom.ext fun g => by
    refine Prod.ext (funext fun u => Pi.mulSingle_eq_of_ne (M := ArchimedeanLocalGL K n) (i' := .inl u) (by simp) g) (funext fun u => ?_)
    by_cases e : u = w
    · subst e
      exact (Pi.mulSingle_eq_same (M := ArchimedeanLocalGL K n) _ g).trans (Pi.mulSingle_eq_same (M := fun _ => GL (Fin n) ℂ) u g).symm
    · exact (Pi.mulSingle_eq_of_ne (M := ArchimedeanLocalGL K n) (by simpa using e) g).trans
        (Pi.mulSingle_eq_of_ne (M := fun _ => GL (Fin n) ℂ) e g).symm
  have k : ∀ i, ∃ A : URep (ArchimedeanLocalGL K n i), BoundedIntertwiners A (ur E) (pS.comp (MonoidHom.mulSingle (ArchimedeanLocalGL K n) i)) ≠ ⊥ ∧
      BoundedIntertwiners A (ur E') (pS.comp (MonoidHom.mulSingle (ArchimedeanLocalGL K n) i)) ≠ ⊥ := by
    rintro (w | w)
    · rw [eR]; exact hR w
    · rw [eC]; exact hC w
  choose A a b using k
  exact unitaryEquiv_of_forall_factor_hom_ne_bot pS (fun g => ⟨fun i => match i with | .inl w => g.1 w | .inr w => g.2 w, rfl⟩) A E E' a b
theorem same_hom (D : Dat π) (h : D.s.re = 0) (D' : Dat π') (h' : D'.s.re = 0) (S : SameInf π π') {E E' : URep (ArchimedeanGL₃ K n)}
    (hE : JSp E (ur (tE D h)) (MonoidHom.inl _ _) (MonoidHom.inr _ _) ≠ ⊥)
    (hE' : JSp E' (ur (tE D' h')) (MonoidHom.inl _ _) (MonoidHom.inr _ _) ≠ ⊥) :
    BoundedIntertwiners E (ur (tE D' h')) (MonoidHom.inl _ _) ≠ ⊥ := by
  refine hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_local_components E E' (fun w => ?_) fun w => ?_) (hom_ne_bot_of_multiplicitySpace_ne_bot hE')
  · obtain ⟨A, a, b⟩ := exists_common_archimedean_component (plR w) D h D' h' (S.1 w)
    exact ⟨A, hom_down StrongMultiplicityOne₂.flI.toGen2 hE a, hom_down StrongMultiplicityOne₂.flI.toGen2 hE' b⟩
  · obtain ⟨A, a, b⟩ := exists_common_archimedean_component (plC w) D h D' h' (S.2 w)
    exact ⟨A, hom_down StrongMultiplicityOne₂.flI.toGen2 hE a, hom_down StrongMultiplicityOne₂.flI.toGen2 hE' b⟩
theorem same_self (π : Cusp K (Fin n)) : SameInf π π := by
  have k : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G K n}, (∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ
      {φ | ∃ T, IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}) →
      ∃ M, ShintaniLocalBaseChange.Comp j π.1 M ∧ ShintaniLocalBaseChange.Comp j π.1 M := fun {_ _ j} ⟨M, i, hs⟩ => by
    obtain ⟨φ, h1, h0⟩ := (flath π).ne
    have m : Maps j M π.1 := by
      by_contra c
      refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (hs h1))
      rintro _ ⟨T, t, -, f, hf, rfl⟩
      by_contra z
      exact c ⟨T, t, f, hf, z⟩
    exact ⟨M, ⟨i, m⟩, i, m⟩
  exact ⟨fun w => k ((flath π).re w), fun w => k ((flath π).co w)⟩
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ EisensteinContinuation.N
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG eR eC)
open AutomorphicRepresentationsGL.Loc (cp Kf cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem additiveCharacter_property (b : Bool) : IsNondegenerateAdeleCharacter (χb K b) := by
  cases b
  · have h := psK (F := K)
    exact ⟨h.cont.comp continuous_neg, fun x => h.nrm _, fun q => by
      simp only [χb, Bool.false_eq_true, if_false]
      rw [AddChar.inv_apply, ← map_neg, h.rat], fun x e => h.nd x fun y => by simpa [χb] using e (-y)⟩
  · exact psK
theorem χb_ap (b : Bool) (x) : χb K b x = if b then χK K x else conj (χK K x) := by
  cases b
  · exact psK.neg x
  · rfl
theorem ψb_ap (b : Bool) (v : Pl K) (x) : (ψb b v x : ℂ) = if b then (psi v x : ℂ) else conj (psi v x : ℂ) := by
  cases b
  · show ((psi v)⁻¹ x : ℂ) = _
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl
  · rfl
theorem mem1 {g : G K n} (h1 : IsArchimedeanUnitriangular g.1) (h2 : UniT g.2) : g ∈ G1 K (Fin n) := mem_normOneSubgroup.2 (by
  rw [show adelicDet g = 1 from Prod.ext (Prod.ext (funext fun w => Units.ext (h1.1 w).det) (funext fun w => Units.ext (h1.2 w).det))
    (Units.ext h2.det), ideleNorm_one₂])
theorem one_mem_archimedeanUnipotent : IsArchimedeanUnitriangular (1 : ArchimedeanGL₃ K n) := ⟨fun _ => UniT.one, fun _ => UniT.one⟩
theorem character_archimedeanUnipotent (b : Bool) {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : pjH ((u, 1) : G K n) ∈ AdelicColumnRadical n K 1 ∧
    χb K b (sA (pjH ((u, 1) : G K n))) = cb b u := by
  have := uni (g := ((u, 1) : G K n)) h UniT.one
  exact ⟨this.1, by rw [χb_ap, this.2]; simp [cb]⟩
theorem unitriangular_localEmbedding {v : Pl K} {u : AutomorphicComparison.GLv (Fin n) v} (hu : UniT u) : UniT (finitePlaceEmbeddingGL v u).2 ∧
    finiteAdeleAddChar (supA (finitePlaceEmbeddingGL v u).2.val) = psi v (supA u.val) := by
  have c : ∀ w a b, ev w ((finitePlaceEmbeddingGL v u).2.val a b) = (cp w (finitePlaceEmbeddingGL v u).2).val a b := fun _ _ _ => rfl
  refine ⟨fun a b l => AutomorphicRepresentationsGL.ext_ev fun w => ?_, ?_⟩
  · rw [c, ← Matrix.map_apply (f := ev w), Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases e : w = v
    · subst e; rw [cp_jF_snd]; exact hu a b l
    · rw [localComponent_finiteEmbedding_of_ne₂ e]; rfl
  · rw [← finiteAdelicChar_update, show AutomorphicRepresentationsGL.upd v 0 (supA u.val) = supA (finitePlaceEmbeddingGL v u).2.val from AutomorphicRepresentationsGL.ext_ev fun w => by
      rw [← superdiagonalSum_map₂, show (finitePlaceEmbeddingGL v u).2.val.map (ev w) = (cp w (finitePlaceEmbeddingGL v u).2).val from rfl]
      by_cases e : w = v
      · subst e; rw [cp_jF_snd, AutomorphicRepresentationsGL.ev_update_self]
      · rw [localComponent_finiteEmbedding_of_ne₂ e, AutomorphicRepresentationsGL.ev_update_ne e]; simp]
variable {π : Cusp K (Fin n)}
theorem aut {φ} (h : φ ∈ π.1) : Aut (res1 φ) :=
  ⟨(π.cont h).comp continuous_subtype_val, fun γ g => π.rat h γ g.1⟩
theorem partialWhittakerCoefficient_rightTranslate₂ (χ k) (φ : G K n → ℂ) (g x) : PartialWhittakerCoefficient χ k (rt x φ) g = PartialWhittakerCoefficient χ k φ (g * x) := by simp only [PartialWhittakerCoefficient, rt, mul_assoc]
theorem partialWhittakerCoefficient_localUnipotent (b : Bool) {φ} (h : φ ∈ π.1) {v : Pl K} {u : AutomorphicComparison.GLv (Fin n) v} (hu : UniT u) :
    PartialWhittakerCoefficient (χb K b) 1 φ (finitePlaceEmbeddingGL v u) = ψb b v (supA u.val) * PartialWhittakerCoefficient (χb K b) 1 φ 1 := by
  obtain ⟨a, e⟩ := unitriangular_localEmbedding hu
  have m := mem1 (g := finitePlaceEmbeddingGL v u) one_mem_archimedeanUnipotent a
  have := uni (g := finitePlaceEmbeddingGL v u) one_mem_archimedeanUnipotent a
  rw [show pjH (finitePlaceEmbeddingGL v u) = ⟨_, m⟩ from normOneProj_coe ⟨_, m⟩] at this
  have w := W_V (additiveCharacter_property b) (aut h) this.1 1
  rw [mul_one, χb_ap, this.2, e, show genericUnipotentCharacter (finitePlaceEmbeddingGL v u).1 = 1 from chi_one, one_mul, ← ψb_ap] at w
  exact w
theorem continuous_WK {χ} (hχ : IsNondegenerateAdeleCharacter χ) {φ : G K n → ℂ} (h : Continuous φ) (k) : Continuous (PartialWhittakerCoefficient χ k φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV k) ((h.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul
    continuous_fst)).mul
    (Complex.continuous_conj.comp (hχ.cont.comp (sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem eq_zero_of_WK_eq_zero (hn : 0 < n) {χ} (hχ : IsNondegenerateAdeleCharacter χ) {φ} (h : φ ∈ π.1) (z : ∀ g, PartialWhittakerCoefficient χ 1 φ g = 0) : φ = 0 := by
  obtain ⟨⟨s, hs⟩, μ, D, -, -, c⟩ := π.2
  have := W_inj hχ (aut h) (cuspidal_of_mem_cuspidal_L2 (c.1.1 ⟨φ, h, rfl⟩)) hn (funext fun g => z g.1)
  funext g
  rw [hs.eq h, show φ (pj g).1 = 0 from congrFun this _]; simp
theorem exSt' [NeZero n] {χ} (hχ : IsNondegenerateAdeleCharacter χ) {μ : Measure (GG K n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) : ∃ W, WhittakerFunctionalData₂ hD (eK K n) pjH W (· ∈ AdelicColumnRadical n K 1) (fun u => χ (sA u)) ∧
      ∀ φ, W (ambientHilbertEmbedding hD φ) = AdelicPartialWhittaker χ 1 φ.1 1 := by
  have q := qV (F := K) (n := n) 1
  have au : ∀ φ : C2S (Γ1 K (Fin n)) μ D ∅, Aut φ.1 := fun φ => ⟨φ.2.1, fun γ => φ.2.2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩)⟩
  have it : ∀ φ : C2S (Γ1 K (Fin n)) μ D ∅, IntegrableOn (fun u : AdelicColumnRadical n K 1 => φ.1 (u.1 * 1) *
      starRingEnd ℂ (χ (sA u.1))) (ColumnRadicalFundamentalDomain n K 1) (νV n K 1) := fun φ => q.integrableOn
    ((φ.2.1.comp (by fun_prop)).mul (Complex.continuous_conj.comp (hχ.cont.comp (sA_cont.comp continuous_subtype_val))))
  let w : C2S (Γ1 K (Fin n)) μ D ∅ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => AdelicPartialWhittaker χ 1 φ.1 1
      map_add' := fun a b => by
        simp only [AdelicPartialWhittaker, Submodule.coe_add, Pi.add_apply, add_mul]; exact integral_add (it a) (it b)
      map_smul' := fun c a => by
        simp only [AdelicPartialWhittaker, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
  obtain ⟨l, hl⟩ := (ambientHilbertEmbedding hD).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (EisensteinContinuation.N.hilbertEmbedding_injective _ hD))
  have e : ∀ φ, (w ∘ₗ l) (ambientHilbertEmbedding hD φ) = AdelicPartialWhittaker χ 1 φ.1 1 := fun φ => congrArg w (LinearMap.congr_fun hl φ)
  have e' : ∀ g φ, (w ∘ₗ l) ((πB hD).ρ g (ambientHilbertEmbedding hD φ)) = AdelicPartialWhittaker χ 1 φ.1 g := fun g φ =>
    (congrArg _ (π0_j _ hD g φ)).trans ((e _).trans (by simp only [AdelicPartialWhittaker, mul_one]; rfl))
  refine ⟨w ∘ₗ l, ⟨NumberFieldFlath.Γ1_fin, fun z => congrArg Prod.snd ((eK K n).symm_apply_apply z), NumberFieldFlath.locallyProfinite_GL_finiteAdeles, ?_,
    fun u hu φ => by rw [e', e, ← W_V hχ (au φ) hu, mul_one]⟩, e⟩
  obtain ⟨Ω, o, hΩ⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q
  refine ⟨_, o.image continuous_subtype_val, fun φ C h => ?_⟩
  rw [e]
  exact ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le q (hΩ.mono fun u hu => by
    rw [norm_mul, Complex.norm_conj, hχ.nrm, mul_one, mul_one]; exact h _ ⟨u, hu, rfl⟩)
abbrev JS' (E1 : URep (ArchimedeanGL₃ K n)) (E : URep (G K n)) := JSp E1 (ur E) (MonoidHom.inl _ _) (MonoidHom.inr _ _)
def archimedeanConvolutionOperator (ν : Measure (ArchimedeanGL₃ K n)) (E : URep (G K n)) (a : ArchimedeanGL₃ K n → ℂ) (x : E.E) : E.E := ∫ g, a g • E.ρ (g, 1) x ∂ν
structure Md (b : Bool) (ν : Measure (ArchimedeanGL₃ K n)) (E : URep (G K n)) (i : π.1 →ₗ[ℂ] E.E) (W : E.E →ₗ[ℂ] ℂ) : Prop where
  inj : Function.Injective i
  eqv : ∀ g (φ : π.1), i ⟨rt g φ.1, π.rinv g _ φ.2⟩ = E.ρ g (i φ)
  compactApproximateIdentity₂ : ∃ μ : Measure (G K n), IsFiniteMeasureOnCompacts μ ∧ CompactApproximateIdentity (ur E) μ
  hW : ∀ φ, W (i φ) = PartialWhittakerCoefficient (χb K b) 1 φ.1 1
  mem : ∀ a, Cc a → ∀ x, (∀ᶠ k in 𝓝 (1 : GF K n), E.ρ (1, k) x = x) → ∃ φ, i φ = archimedeanConvolutionOperator ν E a x
  kf : ∀ x, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (StandardMaximalCompactAdelic K n) x → ∃ φ, i φ = x
  wf : ∀ E1 (κ : JS' E1 E), IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 fun a x => W (archimedeanConvolutionOperator ν E a (κ.1 x))
  conv : ∀ a, Cc a → ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, a x * φ.1 (g * (x, 1)) ∂ν) ∧ i ψ = archimedeanConvolutionOperator ν E a (i φ)
theorem tρ (D : Dat π) (h g x) : (tE D h).ρ g x = (cS D.s h).c g • D.E.ρ g x := rfl
theorem character_eq_one_of_mem_normOne {s} (h) {g : G K n} (m : g ∈ G1 K (Fin n)) : (cS s h).c g = 1 := by
  show Complex.exp (s * tG g) = 1
  rw [tG_eq_zero_of_mem_G1 ⟨_, m⟩]; simp
theorem exists_whittakerModel_of_smoothing [NeZero n] (b : Bool) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] (d : Dat π) (s0 : d.s.re = 0)
    {μ : Measure (GG K n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) (U : d.E.E →ₗᵢ[ℂ] AmbientHilbertSpace hD)
    (t1 : ∀ φ, ∃ ψ, U (d.i φ) = ambientHilbertEmbedding hD ψ ∧ ψ.1 = res1 φ.1) (t2 : ∀ g x, U (d.E.ρ g x) = (πB hD).ρ (pjH g) (U x))
    (fc : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → G K n))) (ca : CompactApproximateIdentity (ur d.E) (μ.map Subtype.val))
    (m0 : ∀ a, Cc a → ∀ x, (∀ᶠ k in 𝓝 (1 : GF K n), d.E.ρ (1, k) x = x) → ∃ φ, d.i φ = archimedeanConvolutionOperator ν d.E a x)
    (cv : ∀ a, Cc a → ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, a x * φ.1 (g * (x, 1)) ∂ν) ∧
      d.i ψ = archimedeanConvolutionOperator ν d.E (fun g => a g * (cS d.s s0).c (g, 1)) (d.i φ)) : ∃ W, Md b ν (tE d s0) d.i W := by
  obtain ⟨W, S, hW⟩ := exSt' (additiveCharacter_property b) hD
  let c1 : ContinuousUnitaryCharacter (ArchimedeanGL₃ K n) := (cS d.s s0).comp (MonoidHom.inl _ _) (Continuous.prodMk_left 1)
  have o1 : ∀ a x, archimedeanConvolutionOperator ν (tE d s0) a x = archimedeanConvolutionOperator ν d.E (fun g => a g * c1.c g) x := fun a x => by
    simp only [archimedeanConvolutionOperator, mul_smul]; rfl
  have fx : ∀ᶠ k in 𝓝 (1 : GF K n), ∀ x, (tE d s0).ρ (1, k) x = d.E.ρ (1, k) x :=
    mem_of_superset (Kf_open.mem_nhds (one_mem _)) fun k hk x => by
      rw [tρ, character_eq_one_of_mem_normOne s0 (Loc.KA_le_G1 heckeAbs (mem_KA'.2 ⟨one_mem _, hk⟩)), one_smul]
  refine ⟨W ∘ₗ U.toLinearMap, d.inj, d.eqv, ⟨_, fc, fun V hV => ?_⟩, fun φ => ?_, fun a ha x hx => ?_, fun x hx => ?_, fun E1 κ => ?_,
    fun a ha φ => ?_⟩
  · obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := ca V hV
    refine ⟨α, a1, a2, a3, a4, a5, (congrArg IsCompactOperator (funext fun v => ?_)).mp a6⟩
    refine (me.integral_map _).trans (.trans (integral_congr_ae (.of_forall fun g => ?_)) (me.integral_map _).symm)
    simp only [twρ_ap, character_eq_one_of_mem_normOne s0 g.2, one_smul]
  · obtain ⟨ψ, e1, e2⟩ := t1 φ
    exact (congrArg W e1).trans ((hW _).trans (by simp only [AdelicPartialWhittaker, PartialWhittakerCoefficient, mul_one, e2]; rfl))
  · rw [o1]; exact m0 _ (cc_mul ha c1) x ((hx.and fx).mono fun k a => (a.2 x).symm.trans a.1)
  · have e : (fun k => (tE d s0).ρ k x) '' (StandardMaximalCompactAdelic K n : Set (G K n)) = (fun k => d.E.ρ k x) '' (StandardMaximalCompactAdelic K n : Set (G K n)) :=
      image_congr fun k hk => by rw [tρ, character_eq_one_of_mem_normOne s0 (Loc.KA_le_G1 heckeAbs hk), one_smul]
    obtain ⟨φ, e⟩ := d.range tp (x := x) (show FiniteDimensional ℂ (Submodule.span ℂ _) from e ▸ hx)
    exact ⟨φ, e⟩
  · have := wf_tw c1 (S.wf ν (E := twU E1 c1.inv) (U.toContinuousLinearMap.comp κ.1) (fun g x => by
        refine .trans (congrArg U ?_) (t2 _ _)
        have : κ.1 (E1.ρ g x) = c1.c g • d.E.ρ (g, 1) (κ.1 x) := κ.2.1 g x
        refine (map_smul κ.1 (c1.c g⁻¹) _).trans ?_
        rw [this, smul_smul, c1.im, one_smul]; rfl)
      ((κ.2.2.and fx).mono fun k a x => (t2 _ _).symm.trans (congrArg U ((a.2 _).symm.trans (a.1 x))))
      (fun u hu => character_archimedeanUnipotent b hu)) fun u hu => character_eq_one_of_mem_normOne s0 (mem1 (g := (u, 1)) hu UniT.one)
    convert this using 3 with a x
    rw [o1]
    refine congrArg W ((U.integral_comp_comm _).symm.trans (integral_congr_ae (.of_forall fun g => ?_)))
    exact (map_smul _ _ _).trans (congrArg _ (t2 _ _))
  · rw [o1]; exact cv a ha φ
theorem exists_archimedeanWhittakerModel (hn : 0 < n) (hu : π.Unitary) (b : Bool) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] :
    ∃ (D : Dat π) (h : _) (W : _), Md b ν (tE D h) D.i W := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, s0, hs⟩ := hu
  obtain ⟨-, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  have cv : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
      (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (p : X → G K n), Continuous p → ∀ α : X → ℂ, Cc α →
      ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        jH h.1 (r ψ) = ∫ x, (α x * Complex.exp (s * tG (p x))) • π0 h.1 (pj (p x)) (jH h.1 (r φ)) ∂ν :=
    fun X _ _ _ _ ν _ _ p hp α hα φ => by
    obtain ⟨m, e2⟩ := integral_smul_rep_jH_eq_jH_conv h.1 hD ν (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (α := fun x => α x * Complex.exp (s * tG (p x)))
      (hα.1.mul ((cS s s0).cont.comp hp)) hα.2.mul_right (r φ)
    obtain ⟨ψ, e1⟩ := rs ⟨_, m⟩
    refine ⟨ψ, funext fun g => ?_, (congrArg _ e1).trans e2.symm⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = ∫ x, _ ∂ν from congrFun (congrArg Subtype.val e1) (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
  have fc : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → G K n)) := ⟨fun C hC => by
    rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top⟩
  have ca := compactApproximateIdentity_ucomp_map_val (hsURep h hD Γ1_fin) μ (compactApproximateIdentity_of_smoother h.1 hD Γ1_fin hf sm)
  let d : Dat π := ⟨s, unitaryPullback (hsURep h hD Γ1_fin) pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, jH h.1 ∘ₗ r,
    (EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD).comp ri, (congrArg Dense (rs.range_comp (jH h.1))).mpr (denseRange_jH h.1), fun g φ => by
      refine .trans ?_ (congrArg _ (π0_j h.1 hD (AutomorphicRepresentationsGL.pj g) (r φ)).symm)
      rw [← map_smul]
      refine congrArg (jH h.1) (Subtype.ext (funext fun x => ?_))
      have := k _ φ.2 x.1 g
      rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
      exact this, ⟨_, fc, ca⟩,
    fun X _ _ _ _ _ ν _ p hp α hα φ => cv X ν p hp α ⟨hα, .of_compactSpace _⟩ φ⟩
  obtain ⟨W, S, hW⟩ := exSt' (additiveCharacter_property b) hD
  have le : π.1.map res1 ≤ C2S (Γ1 K (Fin n)) μ D ∅ := fun φ a => let c := h.1.1 a; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
  obtain ⟨U, -, t1, t2⟩ := RestrictedProductFlath.exists_inc h.1 hD (cuspidalL2Space_closed_invariant hD) le
  refine ⟨d, s0, exists_whittakerModel_of_smoothing b ν d s0 hD U (fun φ => ⟨_, t1 (r φ), rfl⟩) (fun g x => t2 _ x) fc ca (fun a ha x hx => ?_)
    fun a ha φ => cv _ ν (fun x => (x, 1)) (Continuous.prodMk_left 1) a ha φ⟩
  obtain ⟨φ, e⟩ := S.mem ν h.1 ha (v := x) hx
  obtain ⟨φ, rfl⟩ := rs φ
  exact ⟨φ, e⟩
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc unipotentOfMatrix_add unipotentOfMatrix_zero map_unipotentOfMatrix uX_val_eq_self_of_rad rad_wc_uX_val continuous_unipotentOfMatrix)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem continuous_ofAdelicGL : Continuous (tG : GL (Fin m) (AdeleRingProduct K) → G K m) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk (SymplecticTransfer.glMap_cont continuous_snd)
theorem ofAdelicGL_mul (a b : GL (Fin m) (AdeleRingProduct K)) : (tG (a * b) : G K m) = tG a * tG b :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])

def uB (b : Fin m) (z : AdelicMatrix₃ K m) : G K m := tG (uX b z)
theorem continuous_uB (b : Fin m) : Continuous (uB (K := K) b) := continuous_ofAdelicGL.comp continuous_unipotentOfMatrix
theorem uB_map_add (b : Fin m) (z z' : AdelicMatrix₃ K m) : uB b (z + z') = uB b z * uB b z' := by rw [uB, unipotentOfMatrix_add, ofAdelicGL_mul]; rfl
theorem uB_ratM (b : Fin m) (q : Matrix (Fin m) (Fin m) K) : uB b (rationalAdelicMatrix q) = rationalToAdelicGL₄ K _ (uX b q) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [uB, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_unipotentOfMatrix]; rfl)
theorem uB_finiteMatrixInclusion (b : Fin m) (y : FiniteAdelicMatrix K m) : uB b (finiteMatrixInclusion y) = (((1 : ArchimedeanGL₃ K m), uX b y) : G K m) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (uX b (finiteMatrixInclusion y)) = 1
    rw [map_unipotentOfMatrix, show (finiteMatrixInclusion y).map (LocalHarmonicAnalysis.FlathNumberField.eR w) = 0 from by funext a c; simp [finiteMatrixInclusion, LocalHarmonicAnalysis.FlathNumberField.eR]]; exact unipotentOfMatrix_zero
  · show Matrix.GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (uX b (finiteMatrixInclusion y)) = 1
    rw [map_unipotentOfMatrix, show (finiteMatrixInclusion y).map (LocalHarmonicAnalysis.FlathNumberField.eC w) = 0 from by funext a c; simp [finiteMatrixInclusion, LocalHarmonicAnalysis.FlathNumberField.eC]]; exact unipotentOfMatrix_zero
  · show Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (uX b (finiteMatrixInclusion y)) = uX b y
    rw [map_unipotentOfMatrix]; rfl

theorem exists_nat_mem_open_addSubgroup (I : AddSubgroup (FiniteAdeles₄ K)) (hI : IsOpen (I : Set (FiniteAdeles₄ K))) : ∃ N : ℕ, 0 < N ∧ (N : FiniteAdeles₄ K) ∈ I := by
  obtain ⟨t, ht⟩ := (isCompact_integralFiniteAdeles₄ (K := K)).elim_finite_subcover
    (fun x : FiniteAdeles₄ K => (fun y => y - x) ⁻¹' (I : Set (FiniteAdeles₄ K))) (fun x => hI.preimage (continuous_sub_right _))
    (fun y _ => mem_iUnion.2 ⟨y, by simp [zero_mem]⟩)
  have : ∀ n : Fin (t.card + 1), ∃ i : t, ((n : ℕ) : FiniteAdeles₄ K) - i.1 ∈ I := fun n => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht (natCast_mem (IntegralFiniteAdeles₃ K) (n : ℕ)))
    exact ⟨⟨i, hi⟩, h⟩
  choose f hf using this
  obtain ⟨x, y, hxy, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hd : ((x : ℕ) : FiniteAdeles₄ K) - (y : ℕ) ∈ I := by
    have := sub_mem (hf x) (hf y); rw [e] at this; simpa using this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · refine ⟨(y : ℕ) - x, by omega, ?_⟩
    rw [Nat.cast_sub h.le]; simpa using neg_mem hd
  · exact ⟨(x : ℕ) - y, by omega, by rw [Nat.cast_sub h.le]; exact hd⟩

theorem lev (b : Fin m) (U : Subgroup (GF K m)) (hU : IsOpen (U : Set (GF K m))) {C : Set (GF K m)} (hC : IsCompact C) :
    ∃ N : ℕ, 0 < N ∧ ∀ c ∈ C, ∀ y : FiniteAdelicMatrix K m, EntriesDivisibleBy N y → c⁻¹ * uX b y * c ∈ U := by
  set S : Set (GF K m × FiniteAdelicMatrix K m) := C ×ˢ {Z | ∀ a c, Z a c ∈ IntegralFiniteAdeles₃ K}
  have hS : IsCompact S := hC.prod (by
    have : {Z : FiniteAdelicMatrix K m | ∀ a c, Z a c ∈ IntegralFiniteAdeles₃ K} = univ.pi fun _ => univ.pi fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
      ext Z; exact ⟨fun h a _ c _ => h a c, fun h a c => h a trivial c trivial⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄)
  have hc : Continuous fun p : FiniteAdeles₄ K × (GF K m × FiniteAdelicMatrix K m) => p.2.1⁻¹ * uX b (p.1 • p.2.2) * p.2.1 :=
    ((continuous_snd.fst.inv).mul (continuous_unipotentOfMatrix.comp (continuous_fst.smul continuous_snd.snd))).mul continuous_snd.fst
  have ev : ∀ᶠ x in 𝓝 (0 : FiniteAdeles₄ K), ∀ p ∈ S, p.1⁻¹ * uX b (x • p.2) * p.1 ∈ U :=
    hS.eventually_forall_of_forall_eventually fun p _ => by
      have : (fun q : FiniteAdeles₄ K × (GF K m × FiniteAdelicMatrix K m) => q.2.1⁻¹ * uX b (q.1 • q.2.2) * q.2.1) (0, p) = 1 := by
        simp [unipotentOfMatrix_zero]
      exact (hc.continuousAt.eventually (hU.mem_nhds (this ▸ one_mem U)))
  obtain ⟨I, hIo, hIW, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_open_addSubgroup_mul_closed (K := K) _ ev
  obtain ⟨N, hN, hNI⟩ := exists_nat_mem_open_addSubgroup I hIo
  refine ⟨N, hN, fun c hc y hy => ?_⟩
  have hN' : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have e : y = (N : FiniteAdeles₄ K) • (algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) • y) := by
    rw [smul_smul, ← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, mul_inv_cancel₀ hN', map_one, one_smul]
  rw [e]
  exact hIW hNI (c, _) ⟨hc, fun a c' => hy a c'⟩

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG tG)
open LocalHarmonicAnalysis.CuspFormDecay (uX wc unipotentOfMatrix_add unipotentOfMatrix_zero map_unipotentOfMatrix uX_val_eq_self_of_rad rad_wc_uX_val continuous_unipotentOfMatrix)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem mean_phi {φ : G K m → ℂ} (hφ : Cu φ) {U : Subgroup (GF K m)} (hU : Fix U φ) {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B)
    (b : Fin m) (hb : ∃ c, b < c) {N : ℕ} (hN : 0 < N) (g : G K m) (hg : ∀ y, EntriesDivisibleBy N y → g.2⁻¹ * uX b y * g.2 ∈ U) :
    ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, φ (uB b (inc (LL K m N s)) * g) = 0 := by
  obtain ⟨ν, E, hQ⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot (F := K) (n := m) (wc b)
  refine integral_cube_latticeMap_eq_zero (F := fun z => φ (uB b z * g)) hN (hφ.cont.comp ((continuous_uB b).mul continuous_const)) (fun z => hB _)
    (fun q z => ?_) (fun y hy z => ?_) hQ.2.2.1 (fun u => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH u.1).val) ?_ (fun z => ?_)
  · rw [uB_map_add, uB_ratM, mul_assoc, hφ.inv]
  · rw [uB_map_add, uB_finiteMatrixInclusion]
    have : (((1 : ArchimedeanGL₃ K m), uX b y) : G K m) * g = g * (((1 : ArchimedeanGL₃ K m), g.2⁻¹ * uX b y * g.2) : G K m) :=
      Prod.ext (by simp) (by simp [mul_assoc])
    rw [mul_assoc, this, ← mul_assoc, hU _ (hg y hy)]
  · exact Units.continuous_val.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous.comp continuous_subtype_val)
  · have := hφ.cuspidalTranslate (uB b z * g) b hb ν E hQ 1
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) this
    show φ (uB b (_ + z) * g) = φ ((u.1 * 1).1 * (uB b z * g))
    rw [mul_one, uB_map_add, mul_assoc]
    congr 2
    show tG (uX b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH u.1).val) = u.1.1
    rw [uX_val_eq_self_of_rad (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.1 u.2)]; rfl

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem glue (T : Finset (Pl K)) (y : ∀ v : Pl K, GL (Fin n) (Fv K v)) :
    ∃ g : GL (Fin n) (FiniteAdeles₄ K), ∀ v, cp v g = if v ∈ T then y v else 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun v => by simp⟩
  | insert v T hv ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(finitePlaceEmbeddingGL v (y v)).2 * g, fun w => ?_⟩
    rw [map_mul, hg w]
    by_cases e : w = v
    · subst e; rw [cp_jF_snd, if_neg hv, if_pos (Finset.mem_insert_self _ _), mul_one]
    · rw [localComponent_finiteEmbedding_of_ne₂ e, one_mul]; simp [Finset.mem_insert, e]
variable (K n) in
abbrev IwasawaCellIndex := Pl K →₀ (Fin n → ℤ)
def tA (a : IwasawaCellIndex K n) : GL (Fin n) (FiniteAdeles₄ K) := (glue (n := n) a.support fun v => tμ n v (a v)).choose
theorem cp_tA_eq_torus_element (a : IwasawaCellIndex K n) (v : Pl K) : cp v (tA a) = tμ n v (a v) := by
  classical
  rw [tA, (glue _ _).choose_spec v]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, tμ_zero]
theorem iwasawaTorusElement_zero : tA (0 : IwasawaCellIndex K n) = 1 := gl_ext fun v => by rw [cp_tA_eq_torus_element, map_one]; exact tμ_zero
theorem unitriangular_iff_forall_component {x : GL (Fin n) (FiniteAdeles₄ K)} : UniT x ↔ ∀ v, UniT (cp v x) := by
  refine ⟨fun h v => h.map _, fun h i j hij => ext_ev fun v => ?_⟩
  have := h v i j hij
  change ev v (x.val i j) = _ at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem cov (g : GL (Fin n) (FiniteAdeles₄ K)) :
    ∃ a : IwasawaCellIndex K n, ∃ x ∈ unitriangularSubgroup (Fin n) (FiniteAdeles₄ K), ∃ k ∈ Kf K (Fin n), g = x * tA a * k := by
  classical
  have hT := Filter.eventually_cofinite.1 (eventually_localComponent_mem_integral₂ g)
  set T := hT.toFinset with hTd
  have mT : ∀ v, v ∈ T ↔ cp v g ∉ IntegralGLSubgroup v (Fin n) := fun v => by simp [hTd]
  choose u μ k hk hu e using fun v : Pl K => iwasawa_GL (F := K) (v := v) (n := n) (cp v g)
  let a : IwasawaCellIndex K n := Finsupp.onFinset T (fun v => if v ∈ T then μ v else 0) fun v hv => by
    by_contra h; exact hv (if_neg h)
  have ha : ∀ v, a v = if v ∈ T then μ v else 0 := fun v => rfl
  obtain ⟨x, hx⟩ := glue T u
  refine ⟨a, x, unitriangular_iff_forall_component.2 fun v => ?_, (x * tA a)⁻¹ * g, mem_Kf.2 fun v => ?_, by group⟩
  · rw [hx]; split_ifs; exacts [hu v, UniT.one]
  · rw [map_mul, map_inv, map_mul, hx, cp_tA_eq_torus_element, ha]
    by_cases h : v ∈ T
    · rw [if_pos h, if_pos h, e v]; group; exact hk v
    · rw [if_neg h, if_neg h, tμ_zero, one_mul, inv_one, one_mul]
      exact not_not.1 ((mT v).not.1 h)
theorem dis (a b : IwasawaCellIndex K n) (x : GL (Fin n) (FiniteAdeles₄ K)) (hx : x ∈ unitriangularSubgroup (Fin n) (FiniteAdeles₄ K)) (k : GL (Fin n) (FiniteAdeles₄ K))
    (hk : k ∈ Kf K (Fin n)) (e : tA a = x * tA b * k) : a = b := Finsupp.ext fun v => by
  have := congrArg (cp v) e
  rw [map_mul, map_mul, cp_tA_eq_torus_element, cp_tA_eq_torus_element] at this
  exact iwasawa_unique UniT.one (unitriangular_iff_forall_component.1 hx v) (one_mem _) (mem_Kf.1 hk v) (by simpa using this)
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
abbrev FiniteAdelicUnipotent := unitriangularSubgroup (Fin n) (FiniteAdeles₄ K)
instance locallyCompactSpace_finiteUnipotent : LocallyCompactSpace (FiniteAdelicUnipotent K n) := locallyCompactSpace_closed_subgroup isClosed_unitriangularGroup
theorem uni_conj_tμ {v : Pl K} {u : GL (Fin n) (Fv K v)} (h : UniT u) (m : Fin n → ℤ) :
    UniT ((tμ n v m)⁻¹ * u * tμ n v m) := by
  have e : tμ n v m = dg fun i => unif v ^ m i := rfl
  have := h.conj_diagonalGL (fun i => unif v ^ m i)⁻¹
  rwa [diagonalGL_inv₃, inv_inv, ← e] at this
theorem uni_conj_tμ' {v : Pl K} {u : GL (Fin n) (Fv K v)} (h : UniT u) (m : Fin n → ℤ) :
    UniT (tμ n v m * u * (tμ n v m)⁻¹) := h.conj_diagonalGL _
theorem conj_mem (a : IwasawaCellIndex K n) (x : GL (Fin n) (FiniteAdeles₄ K)) : x ∈ FiniteAdelicUnipotent K n ↔ (tA a)⁻¹ * x * ((tA a)⁻¹)⁻¹ ∈ FiniteAdelicUnipotent K n := by
  rw [inv_inv]
  refine ⟨fun hx => unitriangular_iff_forall_component.2 fun w => ?_, fun hx => ?_⟩
  · rw [map_mul, map_mul, map_inv, cp_tA_eq_torus_element]; exact uni_conj_tμ (unitriangular_iff_forall_component.1 hx w) _
  · have : x = tA a * ((tA a)⁻¹ * x * tA a) * (tA a)⁻¹ := by group
    rw [this]
    refine unitriangular_iff_forall_component.2 fun w => ?_
    rw [map_mul, map_mul, map_inv, cp_tA_eq_torus_element]; exact uni_conj_tμ' (unitriangular_iff_forall_component.1 hx w) _
theorem mod_ex (a : IwasawaCellIndex K n) (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧
    ∀ s : Set (GL (Fin n) (FiniteAdeles₄ K)), MeasurableSet s → ν {x | (tA a)⁻¹ * x.1 * tA a ∈ s} = c * ν {x | x.1 ∈ s} := by
  let φ := conjSubgroupEquiv₂ (U := FiniteAdelicUnipotent K n) (U' := FiniteAdelicUnipotent K n) (tA a)⁻¹ (conj_mem a)
  have : (ν.map φ).IsHaarMeasure := φ.isHaarMeasure_map ν
  obtain ⟨c, hc, e⟩ := haar_eq_smul (ν.map φ) ν
  refine ⟨c, hc, fun s hs => ?_⟩
  have h2 := congrArg (fun m : Measure (FiniteAdelicUnipotent K n) => m {x | x.1 ∈ s}) e
  rw [Measure.map_apply (f := ⇑φ) φ.continuous.measurable
    (show MeasurableSet {x : FiniteAdelicUnipotent K n | x.1 ∈ s} from measurable_subtype_coe hs)] at h2
  simpa [φ, conjSubgroupEquiv₂] using h2
theorem kf_fin (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] : ν {x | x.1 ∈ Kf K (Fin n)} ≠ ∞ :=
  (isClosed_unitriangularGroup.isClosedEmbedding_subtypeVal.isCompact_preimage Kf_compact).measure_lt_top.ne
theorem kf_pos (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] : ν {x | x.1 ∈ Kf K (Fin n)} ≠ 0 :=
  ((LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage continuous_subtype_val).measure_pos ν ⟨1, (Kf K (Fin n)).one_mem⟩).ne'
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem component_iwasawaTorusElement_single (v : Pl K) (m : Fin n → ℤ) : cp v (tA (Finsupp.single v m)) = tμ n v m := by
  rw [cp_tA_eq_torus_element, Finsupp.single_eq_same]
theorem cp_tA_single_of_ne {v w : Pl K} (h : w ≠ v) (m : Fin n → ℤ) : cp w (tA (Finsupp.single v m)) = 1 := by
  rw [cp_tA_eq_torus_element, Finsupp.single_eq_of_ne h, tμ_zero]
def UnipotentIntegralAwayFrom (v : Pl K) : Subgroup (FiniteAdelicUnipotent K n) where
  carrier := {x | ∀ w ≠ v, cp w x.1 ∈ IntegralGLSubgroup w (Fin n)}
  one_mem' w _ := by simp
  mul_mem' ha hb w hw := by rw [Subgroup.coe_mul, map_mul]; exact mul_mem (ha w hw) (hb w hw)
  inv_mem' ha w hw := by rw [Subgroup.coe_inv, map_inv]; exact inv_mem (ha w hw)
theorem isOpen_Bv (v : Pl K) : IsOpen (UnipotentIntegralAwayFrom (n := n) v : Set (FiniteAdelicUnipotent K n)) :=
  Subgroup.isOpen_mono (H₁ := (Kf K (Fin n)).comap (FiniteAdelicUnipotent K n).subtype)
    (fun x hx w _ => mem_Kf.1 hx w) (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage continuous_subtype_val)
theorem mod_single (v : Pl K) (m : Fin n → ℤ) (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] :
    ν {x | (tA (Finsupp.single v m))⁻¹ * x.1 * tA (Finsupp.single v m) ∈ Kf K (Fin n)} =
      ENNReal.ofReal (δnh v m ^ 2) * ν {x | x.1 ∈ Kf K (Fin n)} := by
  set t := tA (Finsupp.single v m) with ht
  let π : FiniteAdelicUnipotent K n → UpperUnipotentGroup n v := fun x => ⟨cp v x.1, unitriangular_iff_forall_component.1 x.2 v⟩
  have hπ : Continuous π := ((continuous_localComponent₂ v).comp continuous_subtype_val).subtype_mk _
  have mB : MeasurableSet (UnipotentIntegralAwayFrom (n := n) v : Set (FiniteAdelicUnipotent K n)) := (isOpen_Bv v).measurableSet
  let lam : Measure (UpperUnipotentGroup n v) := (ν.restrict (UnipotentIntegralAwayFrom (n := n) v : Set (FiniteAdelicUnipotent K n))).map π
  have lamE : ∀ E, MeasurableSet E → lam E = ν ((UnipotentIntegralAwayFrom (n := n) v : Set (FiniteAdelicUnipotent K n)) ∩ π ⁻¹' E) := fun E hE => by
    rw [Measure.map_apply hπ.measurable hE, Measure.restrict_apply (hπ.measurable hE), inter_comm]
  have : lam.IsMulLeftInvariant := ⟨fun y => Measure.ext fun E hE => by
    rw [Measure.map_apply (measurable_const_mul y) hE, lamE _ (measurable_const_mul y hE), lamE _ hE]
    let y' : FiniteAdelicUnipotent K n := ⟨(finitePlaceEmbeddingGL v y.1).2, unitriangular_iff_forall_component.2 fun w => by
      by_cases h : w = v
      · subst h; rw [cp_jF_snd]; exact y.2
      · rw [localComponent_finiteEmbedding_of_ne₂ h]; exact UniT.one⟩
    rw [← measure_preimage_mul ν y' ((UnipotentIntegralAwayFrom (n := n) v : Set (FiniteAdelicUnipotent K n)) ∩ π ⁻¹' E)]
    congr 1
    ext x
    have e1 : π (y' * x) = y * π x := Subtype.ext (by
      change cp v ((finitePlaceEmbeddingGL v y.1).2 * x.1) = y.1 * cp v x.1
      rw [map_mul, cp_jF_snd])
    have e2 : y' * x ∈ UnipotentIntegralAwayFrom (n := n) v ↔ x ∈ UnipotentIntegralAwayFrom (n := n) v := forall₂_congr fun w hw => by
      change cp w ((finitePlaceEmbeddingGL v y.1).2 * x.1) ∈ _ ↔ _
      rw [map_mul, localComponent_finiteEmbedding_of_ne₂ hw, one_mul]
    simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, e1, e2]⟩
  set Kv : Set (UpperUnipotentGroup n v) := {y | y.1 ∈ IntegralGLSubgroup v (Fin n)} with hKv
  have Kvc : IsCompact Kv := isClosed_unitriangularGroup.isClosedEmbedding_subtypeVal.isCompact_preimage integralGLSubgroup_compact
  have Kvo : IsOpen Kv := integralGLSubgroup_open.preimage continuous_subtype_val
  have lK : ∀ s : Set (GL (Fin n) (Fv K v)), MeasurableSet s →
      lam {y | y.1 ∈ s} = ν {x | (∀ w ≠ v, cp w x.1 ∈ IntegralGLSubgroup w (Fin n)) ∧ cp v x.1 ∈ s} := fun s hs => by
    exact lamE _ (measurable_subtype_coe hs)
  have eK : {x : FiniteAdelicUnipotent K n | (∀ w ≠ v, cp w x.1 ∈ IntegralGLSubgroup w (Fin n)) ∧ cp v x.1 ∈ IntegralGLSubgroup v (Fin n)} =
      {x | x.1 ∈ Kf K (Fin n)} := by
    ext x
    simp only [mem_setOf_eq, AutomorphicRepresentationsGL.Loc.mem_Kf]
    refine ⟨fun h w => ?_, fun h => ⟨fun w _ => h w, h v⟩⟩
    by_cases e : w = v
    · subst e; exact h.2
    · exact h.1 w e
  have l1 : lam Kv = ν {x | x.1 ∈ Kf K (Fin n)} := (lK _ integralGLSubgroup_open.measurableSet).trans (congrArg ν eK)
  have : lam.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior lam Kv Kvc
    (by rw [Kvo.interior_eq]; exact ⟨1, (IntegralGLSubgroup v (Fin n)).one_mem⟩) (by rw [l1]; exact kf_pos ν) (by rw [l1]; exact kf_fin ν)
  obtain ⟨c, hc1, hc2⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isModulus_unipotent (v := v) m
  have h3 := isMod_any hc1 lam (integralGLSubgroup_open (v := v) (ι := Fin n)).measurableSet
  have e4 : lam {x | (tμ n v m)⁻¹ * x.1 * tμ n v m ∈ IntegralGLSubgroup v (Fin n)} =
      ν {x | t⁻¹ * x.1 * t ∈ Kf K (Fin n)} := by
    refine (lK {g | (tμ n v m)⁻¹ * g * tμ n v m ∈ IntegralGLSubgroup v (Fin n)} ((integralGLSubgroup_open (v := v) (ι := Fin n)).measurableSet.preimage
      ((continuous_const.mul continuous_id).mul continuous_const).measurable)).trans (congrArg ν ?_)
    ext x
    simp only [mem_setOf_eq, AutomorphicRepresentationsGL.Loc.mem_Kf, map_mul, map_inv, preimage_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ w
      by_cases e : w = v
      · subst e; rw [ht, component_iwasawaTorusElement_single]; exact h2
      · rw [ht, cp_tA_single_of_ne e, inv_one, one_mul, mul_one]; exact h1 w e
    · intro h
      refine ⟨fun w e => ?_, ?_⟩
      · have := h w; rwa [ht, cp_tA_single_of_ne e, inv_one, one_mul, mul_one] at this
      · have := h v; rwa [ht, component_iwasawaTorusElement_single] at this
  calc _ = _ := e4.symm
    _ = _ := h3
    _ = _ := by
      change (c : ℝ≥0∞) * lam Kv = _
      rw [l1, ← hc2, ENNReal.ofReal_coe_nnreal]
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def wt (a : IwasawaCellIndex K n) : ℝ := ∏ v ∈ a.support, δnh v (a v) ^ 2
theorem wt_pos (a : IwasawaCellIndex K n) : 0 < wt a := Finset.prod_pos fun v _ => pow_pos (LocalHarmonicAnalysis.Sph.δnh_pos _) 2
theorem iwasawaTorusElement_add (a b : IwasawaCellIndex K n) : tA (a + b) = tA a * tA b := gl_ext fun v => by
  rw [map_mul, cp_tA_eq_torus_element, cp_tA_eq_torus_element, cp_tA_eq_torus_element, Finsupp.add_apply, tμ_add]
theorem wt_single_add {v : Pl K} {m : Fin n → ℤ} {f : IwasawaCellIndex K n} (hv : v ∉ f.support) (hm : m ≠ 0) :
    wt (Finsupp.single v m + f) = δnh v m ^ 2 * wt f := by
  have d : Disjoint (Finsupp.single v m).support f.support := by
    rw [Finsupp.support_single_ne_zero _ hm]; exact Finset.disjoint_singleton_left.2 hv
  rw [wt, wt, Finsupp.support_add_eq d, Finsupp.support_single_ne_zero _ hm, Finset.prod_union
    (by rw [← Finsupp.support_single_ne_zero _ hm]; exact d), Finset.prod_singleton]
  congr 1
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hv, add_zero]
  · refine Finset.prod_congr rfl fun w hw => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hv hw), zero_add]
theorem modulus_iwasawaTorusElement (a : IwasawaCellIndex K n) (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] :
    ν {x | (tA a)⁻¹ * x.1 * tA a ∈ Kf K (Fin n)} = ENNReal.ofReal (wt a) * ν {x | x.1 ∈ Kf K (Fin n)} := by
  induction a using Finsupp.induction with
  | zero => simp [iwasawaTorusElement_zero, wt]
  | single_add v m f hv hm ih =>
    obtain ⟨c, -, hc⟩ := mod_ex (Finsupp.single v m) ν
    have mK : MeasurableSet (Kf K (Fin n) : Set (GL (Fin n) (FiniteAdeles₄ K))) := LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.measurableSet
    have ms : MeasurableSet {y : GL (Fin n) (FiniteAdeles₄ K) | (tA f)⁻¹ * y * tA f ∈ Kf K (Fin n)} :=
      mK.preimage ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have c1 : (c : ℝ≥0∞) = ENNReal.ofReal (δnh v m ^ 2) := by
      have := (hc _ mK).symm.trans (mod_single v m ν)
      rw [mul_comm, mul_comm (ENNReal.ofReal _)] at this
      exact (ENNReal.mul_right_inj (kf_pos ν) (kf_fin ν)).1 this
    have := hc _ ms
    simp only [mem_setOf_eq] at this
    rw [iwasawaTorusElement_add, wt_single_add hv hm, ENNReal.ofReal_mul (by positivity), mul_assoc, ← ih, ← c1, ← this]
    congr 1; ext x; simp only [mem_setOf_eq, mul_inv_rev]; group
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def dA (a : IwasawaCellIndex K n) : ℝ≥0∞ := ENNReal.ofReal (wt a)⁻¹
theorem lintegral_finiteAdelicGL_iwasawa (μ : Measure (GL (Fin n) (FiniteAdeles₄ K))) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (FiniteAdelicUnipotent K n)) [ν.IsHaarMeasure] (κ : Measure (Kf K (Fin n))) [κ.IsHaarMeasure] [IsProbabilityMeasure κ] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : GL (Fin n) (FiniteAdeles₄ K) → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g ∂μ = c * ∑' a : IwasawaCellIndex K n, dA a * ∫⁻ k, ∫⁻ x, φ (x.1 * tA a * k.1) ∂ν ∂κ :=
  WhittakerFunctionals.iwasawa_integration_formula μ ν κ isClosed_unitriangularGroup Kf_compact LocalHarmonicAnalysis.NumberFieldFlath.Kf_open tA dA (fun a => by
      rw [modulus_iwasawaTorusElement a ν, dA, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (wt_pos a)).le,
        inv_mul_cancel₀ (wt_pos a).ne', ENNReal.ofReal_one, one_mul])
    cov dis
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance kfCpt : CompactSpace (Kf K (Fin n)) := isCompact_iff_compactSpace.1 Kf_compact
def pT (T : Finset (Pl K)) (k : Kf K (Fin n)) (v : T) : IntegralGLSubgroup v.1 (Fin n) := ⟨cp v.1 k.1, AutomorphicRepresentationsGL.Loc.mem_Kf.1 k.2 v.1⟩
theorem pT_cont (T : Finset (Pl K)) : Continuous (pT (n := n) T) :=
  continuous_pi fun v => ((continuous_localComponent₂ v.1).comp continuous_subtype_val).subtype_mk _
theorem kf_push (T : Finset (Pl K)) : (normalizedHaar (Kf K (Fin n)) univ).map (pT T) =
    Measure.pi fun v : T => normalizedHaar (IntegralGLSubgroup v.1 (Fin n)) univ := by
  set κ := normalizedHaar (Kf K (Fin n)) univ
  have mp := (pT_cont (n := n) T).measurable
  set ρ := κ.map (pT T) with hρ
  have : ρ.IsMulLeftInvariant := ⟨fun y => Measure.ext fun E hE => by
    obtain ⟨g, hg⟩ := glue (n := n) T fun v => if h : v ∈ T then (y ⟨v, h⟩).1 else 1
    have gK : g ∈ Kf K (Fin n) := AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => by
      rw [hg v]; split_ifs with h
      · exact (y ⟨v, h⟩).2
      · exact one_mem _
    rw [Measure.map_apply (measurable_const_mul y) hE, hρ, Measure.map_apply mp (measurable_const_mul y hE),
      Measure.map_apply mp hE, ← measure_preimage_mul κ ⟨g, gK⟩ (pT T ⁻¹' E)]
    congr 1
    ext k
    have : pT T (⟨g, gK⟩ * k) = y * pT T k := funext fun v => Subtype.ext (by
      change cp v.1 (g * k.1) = (y v).1 * cp v.1 k.1
      rw [map_mul, hg, if_pos v.2, dif_pos v.2])
    simp only [mem_preimage, this]⟩
  have r1 : ρ univ = 1 := by rw [hρ, Measure.map_apply mp MeasurableSet.univ, preimage_univ, measure_univ]
  have : ρ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior ρ univ isCompact_univ
    (by rw [interior_univ]; exact univ_nonempty) (by simp [r1]) (by simp [r1])
  exact haar_unique ρ _ (B := univ) (by rw [r1, measure_univ]) (by simp) (by simp)
theorem kf_int {E : Type} [RCLike E] (T : Finset (Pl K)) (G : ∀ v : Pl K, GL (Fin n) (Fv K v) → E)
    (hG : ∀ v, Continuous (G v)) :
    ∫ k, ∏ v ∈ T, G v (cp v k.1) ∂normalizedHaar (Kf K (Fin n)) univ =
      ∏ v ∈ T, ∫ k, G v k.1 ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) univ := by
  have mp := (pT_cont (n := n) T).measurable
  have e1 : ∀ k : Kf K (Fin n), ∏ v ∈ T, G v (cp v k.1) = ∏ v : T, G v.1 (pT T k v).1 := fun k =>
    (Finset.prod_coe_sort T fun v => G v (cp v k.1)).symm
  simp_rw [e1]
  have hf : Continuous fun y : (v : T) → IntegralGLSubgroup v.1 (Fin n) => ∏ v : T, G v.1 (y v).1 :=
    continuous_finset_prod _ fun v _ => (hG v.1).comp (continuous_subtype_val.comp (continuous_apply v))
  calc _ = ∫ y, (∏ v : T, G v.1 (y v).1) ∂((normalizedHaar (Kf K (Fin n)) univ).map (pT T)) :=
        (integral_map mp.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [kf_push, integral_fintype_prod_eq_prod (fun (v : T) (k : IntegralGLSubgroup v.1 (Fin n)) => G v.1 k.1)]
      exact Finset.prod_coe_sort T fun v => ∫ k, G v k.1 ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) univ
end RankinSelbergTheory.Eu
end
end
