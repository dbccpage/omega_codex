import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

abbrev ThetaQuotientGroup (T : ThetaVarietyData K Ω) : Type := T.M ⧸ T.Λ

abbrev cl (T : ThetaVarietyData K Ω) (X : T.M) : ThetaQuotientGroup T := QuotientAddGroup.mk X

variable (k) in
def Hom (T T' : ThetaVarietyData K Ω) : Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T') :=
  {u | ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → u (cl T (σ • X)) = cl T' (σ • X')) ∧
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X')}

variable (k) in
def IsBasePointFreeFamily (T : ThetaVarietyData K Ω) {N : ℕ} (n : ℕ) (A : T.M) (ψ : Fin N → T.M → Ω) : Prop :=
  2 ≤ n ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ j, ψ j ∈ T.Sec (k0 K k Ω) n A) ∧ ∀ X, ∃ j, ψ j X ≠ 0

def IsPolarDivisorOfFamily (E : IntermediateField k Ω) {ι : Type} (a : ι → E) (D : HDiv k E) : Prop :=
  ∀ (V : HPlace k E) (t : E), IsUnif V t →
    (∀ j, V.1.valuation (a j) ≤ V.1.valuation t ^ (-(D V))) ∧
      ∃ j, V.1.valuation (a j) = V.1.valuation t ^ (-(D V))

variable (k) in
def IsAlgebraicOverSimpleExtension (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) : Prop :=
  ∀ a ∈ T.fl y, IsAlgebraic (IntermediateField.adjoin k {τ}) a

variable (k) in
def IsHt (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) (x : ℚ) : Prop :=
  ∀ E : IntermediateField k Ω, IsFunField k E → τ ∈ E → (∀ a ∈ T.fl y, a ∈ E) →
    ∀ (n : ℕ) (A : T.M) (N : ℕ) (ψ : Fin N → T.M → Ω) (c : Ω) (a : Fin N → E) (D : HDiv k E),
      IsBasePointFreeFamily k T n A ψ → (∀ j, ψ j y = c * a j) → IsPolarDivisorOfFamily E a D →
        (2 * D.deg : ℚ) = n * x * (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ)

variable (k) in
def ht (T : ThetaVarietyData K Ω) (τ : Ω) (y : T.M) : ℚ :=
  if h : ∃ x, IsHt k T τ y x then Classical.choose h else 0

def jInl (T T' : ThetaVarietyData K Ω) : ThetaQuotientGroup T →+ ThetaQuotientGroup (T.prod T') :=
  QuotientAddGroup.map T.Λ (T.prod T').Λ (AddMonoidHom.inl T.M T'.M) fun _ hx =>
    AddSubgroup.mem_comap.2 (AddSubgroup.mem_prod.2 ⟨hx, T'.Λ.zero_mem⟩)

def jInr (T T' : ThetaVarietyData K Ω) : ThetaQuotientGroup T' →+ ThetaQuotientGroup (T.prod T') :=
  QuotientAddGroup.map T'.Λ (T.prod T').Λ (AddMonoidHom.inr T.M T'.M) fun _ hx =>
    AddSubgroup.mem_comap.2 (AddSubgroup.mem_prod.2 ⟨T.Λ.zero_mem, hx⟩)

def jFst (T T' : ThetaVarietyData K Ω) : ThetaQuotientGroup (T.prod T') →+ ThetaQuotientGroup T :=
  QuotientAddGroup.map (T.prod T').Λ T.Λ (AddMonoidHom.fst T.M T'.M) fun _ hx =>
    AddSubgroup.mem_comap.2 (AddSubgroup.mem_prod.1 hx).1

def jSnd (T T' : ThetaVarietyData K Ω) : ThetaQuotientGroup (T.prod T') →+ ThetaQuotientGroup T' :=
  QuotientAddGroup.map (T.prod T').Λ T'.Λ (AddMonoidHom.snd T.M T'.M) fun _ hx =>
    AddSubgroup.mem_comap.2 (AddSubgroup.mem_prod.1 hx).2

def HomClosedUnderOperations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' h'' : ℕ) (T T' T'' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' → T''.IsThetaVariety p k h'' →
    (∀ u ∈ Hom k T T', ∀ w ∈ Hom k T T', u + w ∈ Hom k T T' ∧ -u ∈ Hom k T T') ∧
    (∀ u ∈ Hom k T T', ∀ w ∈ Hom k T' T'', w.comp u ∈ Hom k T T'') ∧
    AddMonoidHom.id (ThetaQuotientGroup T) ∈ Hom k T T ∧ jInl T T' ∈ Hom k T (T.prod T') ∧
    jInr T T' ∈ Hom k T' (T.prod T') ∧ jFst T T' ∈ Hom k (T.prod T') T ∧
    jSnd T T' ∈ Hom k (T.prod T') T'

def PolarDivisorStatement : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (E E' : IntermediateField k Ω)
    (hE : E ≤ E') (ι : Type) [Finite ι] (a : ι → E), IsFunField k E → IsFunField k E' → a ≠ 0 →
    ∃ D : HDiv k E, (IsPolarDivisorOfFamily E a D ∧ ∀ D₁, IsPolarDivisorOfFamily E a D₁ → D₁ = D) ∧ 0 ≤ D.deg ∧
      (D.deg = 0 → ∀ i j, a i / a j ∈ Set.range (algebraMap k E)) ∧
      (∀ c : E, c ≠ 0 → ∀ D₁, IsPolarDivisorOfFamily E (c • a) D₁ → D₁.deg = D.deg) ∧
      (∀ (ι' : Type) [Finite ι'] (b : ι' → E) (D₂ : HDiv k E), IsPolarDivisorOfFamily E b D₂ →
        IsPolarDivisorOfFamily E (fun x : ι × ι' => a x.1 * b x.2) (D + D₂)) ∧
      ∀ D' : HDiv k E', IsPolarDivisorOfFamily E' (fun i => IntermediateField.inclusion hE (a i)) D' →
        D'.deg = (IntermediateField.relfinrank E E' : ℤ) * D.deg

def S5 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M) (A' : T'.M), 2 ≤ n → T.IsFixedOverSubfield L A → T'.IsFixedOverSubfield L A' →
    (∀ (f : T.M → Ω) (f' : T'.M → Ω), f ∈ T.Sec L n A → f' ∈ T'.Sec L n A' →
      (fun X : T.M × T'.M => f X.1 * f' X.2) ∈ (T.prod T').Sec L n ((A, A') : T.M × T'.M)) ∧
    ∀ f f' : T.M → Ω, f ∈ T.Sec L n 0 → f' ∈ T.Sec L n 0 →
      (fun X : T.M × T.M => f (X.1 + X.2) * f' (X.1 - X.2)) ∈ (T.prod T).Sec L (2 * n) 0

def HeightStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ τ : Ω, Transcendental k τ → ∀ y y' : T.M, IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T τ y' →
    IsHt k T τ y (ht k T τ y) ∧ 0 ≤ ht k T τ y ∧ (ht k T τ y = 0 → T.fl y ≤ k0 K k Ω) ∧
    (y - y' ∈ T.Λ → ht k T τ y = ht k T τ y') ∧
    ht k T τ (y + y') + ht k T τ (y - y') = 2 * ht k T τ y + 2 * ht k T τ y' ∧
    ∀ E : IntermediateField k Ω, IsFunField k E → τ ∈ E → (∀ a ∈ T.fl y, a ∈ E) →
      ∃ z : ℤ, ht k T τ y * (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) = z

def HeightAdditiveOnProducts : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ τ : Ω, Transcendental k τ → ∀ (y : T.M) (y' : T'.M), IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T' τ y' →
    ht k (T.prod T') τ ((y, y') : T.M × T'.M) = ht k T τ y + ht k T' τ y'

variable (k) in
def IsHeightPairingAdjoint {T T' : ThetaVarietyData K Ω} (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T) : Prop :=
  u ∈ Hom k T T' ∧ u' ∈ Hom k T' T ∧
    ∀ τ : Ω, Transcendental k τ → ∀ (y v : T.M) (y' v' : T'.M), IsAlgebraicOverSimpleExtension k T τ y → IsAlgebraicOverSimpleExtension k T' τ y' →
      u (cl T y) = cl T' v' → u' (cl T' y') = cl T v →
        ht k T' τ (v' + y') - ht k T' τ (v' - y') = ht k T τ (y + v) - ht k T τ (y - v)

variable (k) in
def HomsWithAdjoint (T T' : ThetaVarietyData K Ω) : Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T') := {u | ∃ u', IsHeightPairingAdjoint k u u'}

def AdjointClosedUnderOperations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' h'' : ℕ) (T T' T'' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' → T''.IsThetaVariety p k h'' →
    (∀ u ∈ Hom k T T', ∀ (τ : Ω) (y : T.M) (y' : T'.M), IsAlgebraicOverSimpleExtension k T τ y → u (cl T y) = cl T' y' →
      IsAlgebraicOverSimpleExtension k T' τ y') ∧
    (∀ (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T), IsHeightPairingAdjoint k u u' → IsHeightPairingAdjoint k u' u) ∧
    (∀ (u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (u' w' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T), IsHeightPairingAdjoint k u u' → IsHeightPairingAdjoint k w w' →
      IsHeightPairingAdjoint k (u + w) (u' + w') ∧ IsHeightPairingAdjoint k (-u) (-u')) ∧
    (∀ (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T) (w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T'') (w' : ThetaQuotientGroup T'' →+ ThetaQuotientGroup T'),
      IsHeightPairingAdjoint k u u' → IsHeightPairingAdjoint k w w' → IsHeightPairingAdjoint k (w.comp u) (u'.comp w')) ∧
    IsHeightPairingAdjoint k (AddMonoidHom.id (ThetaQuotientGroup T)) (AddMonoidHom.id (ThetaQuotientGroup T)) ∧ IsHeightPairingAdjoint k (jInl T T') (jFst T T') ∧
    IsHeightPairingAdjoint k (jInr T T') (jSnd T T')

variable (k) in
def PointsGenerateAfterReduction (T : ThetaVarietyData K Ω) {r : ℕ} (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M) : Prop :=
  (∀ i, IsFunField k (E i) ∧ (T.fl (z i) : Set Ω) ⊆ E i ∧
      ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ T.red s (z i) ∈ T.Λ) ∧
    AddSubgroup.closure {x | ∃ (s : Sp Ω) (i : Fin r), s.IsSpecializationOver (k0 K k Ω) ∧ x = T.red s (z i)} ⊔ T.Λ = ⊤

variable (k) in
def H₀ (T T' : ThetaVarietyData K Ω) {r : ℕ} (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M) :
    Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T') :=
  {u | u ∈ Hom k T T' ∧ ∀ i (y : T'.M), u (cl T (z i)) = cl T' y → (T'.fl y : Set Ω) ⊆ E i}

def JacobianPointsPassToProducts : Prop :=
  (∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    ∀ (C : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
      (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η i →
      ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P → ∀ z : T.M, (i z : C.Dv) = C.pnt P - C.pnt C.inf →
        PointsGenerateAfterReduction k T ![IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω)] ![z]) ∧
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
    ∀ (r r' : ℕ) (E : Fin r → IntermediateField k Ω) (E' : Fin r' → IntermediateField k Ω)
      (z : Fin r → T.M) (z' : Fin r' → T'.M), PointsGenerateAfterReduction k T E z → PointsGenerateAfterReduction k T' E' z' →
      PointsGenerateAfterReduction k (T.prod T') (Fin.append E E')
        (Fin.append (fun j => ((z j, 0) : T.M × T'.M)) (fun j => ((0, z' j) : T.M × T'.M)))

def H0 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M) (l : ℕ), PointsGenerateAfterReduction k T E z → ¬ p ∣ l →
    (0 ∈ H₀ k T T' E z ∧ ∀ u ∈ H₀ k T T' E z, ∀ w ∈ H₀ k T T' E z,
      u + w ∈ H₀ k T T' E z ∧ -u ∈ H₀ k T T' E z) ∧
    (∀ u ∈ Hom k T T', ∃ e : ℕ, p ^ e • u ∈ H₀ k T T' E z) ∧
    (∀ u ∈ Hom k T T', (∀ i (y : T'.M), u (cl T (z i)) = cl T' y → T'.fl y ≤ k0 K k Ω) → u = 0) ∧
    ∀ u ∈ H₀ k T T' E z, (∀ x : ThetaQuotientGroup T, l • x = 0 → u x = 0) → ∃ u' ∈ H₀ k T T' E z, u = l • u'

def ParallelogramBiadditivity : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : G → ℚ), (∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) →
    ∀ a a' b b' : G, q (a + a' + b) - q (a + a' - b) = (q (a + b) - q (a - b)) + (q (a' + b) - q (a' - b)) ∧
      q (a + (b + b')) - q (a - (b + b')) = (q (a + b) - q (a - b)) + (q (a + b') - q (a - b'))

end PadicSections.G.ZarhinThetaJacobians
