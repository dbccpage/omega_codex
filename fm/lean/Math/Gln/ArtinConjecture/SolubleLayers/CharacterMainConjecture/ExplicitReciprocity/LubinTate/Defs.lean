import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

variable (p) in
abbrev TensorAinf : Type := Qp p ⊗[ℤ_[p]] Ainf p

def ofA : Ainf p →+* TensorAinf p := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).toRingHom

def cmp (j : Γ p) : TensorAinf p →+* BdRPlus p :=
  letI : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap _ _)).toAlgebra
  (Algebra.TensorProduct.productMap (R := ℤ_[p]) ⟨(PadicHodge.G.fD p : Qp p →+* BdRPlus p).comp (j : Qp p →+* Qp p), fun a =>
    (congrArg (PadicHodge.G.fD p) ((j.restrictScalars ℤ_[p]).commutes a)).trans (PadicHodge.G.algClosureToBdRPlus_padicInt a)⟩ ⟨aD p, fun _ => rfl⟩).toRingHom

@[simp] theorem cmp_tmul (j : Γ p) (a : Qp p) (b : Ainf p) : cmp j (a ⊗ₜ b) = PadicHodge.G.fD p (j a) * aD p b := rfl

def th : TensorAinf p →+* ℂ_[p] := (thD p).comp (cmp 1)

def tiltEndomorphismMap (β : Fl p →+* Fl p) : TensorAinf p →ₐ[Qp p] TensorAinf p := algClosureTensorMap ⟨WittVector.map β, wittVector_map_padicInt _⟩

def Lat (E : PadicCoeffField p) : Subring (TensorAinf p) := (Algebra.TensorProduct.map (OE E).val (.id ℤ_[p] (Ainf p))).toRingHom.range

def CoefficientFieldInCp (E : PadicCoeffField p) : Subring ℂ_[p] := E.toSubalgebra.toSubring.map (algebraMap (Qp p) ℂ_[p])

def CoefficientIntegersInCp (E : PadicCoeffField p) : Subring ℂ_[p] := CoefficientFieldInCp E ⊓ padicComplexIntegers₄ p

variable (E) in
theorem isClosed_coefficientFieldInCp : IsClosed (CoefficientFieldInCp E : Set ℂ_[p]) := by
  have := FiniteDimensional.complete ℚ_[p] E
  convert ((UniformSpace.Completion.coe_isometry (α := Qp p)).comp (isometry_subtype_coe : Isometry ((↑) : E → Qp p))).isClosedEmbedding.isClosed_range
  exact Set.image_eq_range _ _

instance : IsRingOfIntegersOfClosed (CoefficientIntegersInCp E) := ⟨(isClosed_coefficientFieldInCp E).inter IsRingOfIntegersOfClosed.closed, inf_le_right, by
  rintro _ ⟨⟨a, ha, rfl⟩, h⟩ _ ⟨⟨b, hb, rfl⟩, k⟩ l
  exact ⟨⟨a / b, E.div_mem ha hb, map_div₀ _ _ _⟩, IsRingOfIntegersOfClosed.div _ h _ k l⟩⟩

def form (Φ : Ainf p →ₗ[ℤ_[p]] ℤ_[p]) : TensorAinf p →ₗ[Qp p] Qp p := (Algebra.linearMap ℤ_[p] (Qp p) ∘ₗ Φ).liftBaseChange _

def kappa (g : Γ p) : WittVectorsOfTilt p →ₗ[ℤ_[p]] ℤ_[p] := Classical.epsilon fun κ => ∀ w c, σW g w - w = algebraMap ℤ_[p] _ c → κ (φW w - w) = c

def kap (g : Γ p) (d : Ainf p) : TensorAinf p →ₗ[Qp p] Qp p :=
  form (kappa g ∘ₗ LinearMap.mulLeft ℤ_[p] (Ring.inverse (ainfToWittTilt d)) ∘ₗ ainfToWittTilt.toLinearMap)

variable (p) in
def xi0 : Ainf p := ∑ i ∈ Finset.range p, tm (ep p) ^ i

def InTeichmullerDigitSummand (f : ℕ) (u : TensorAinf p) : Prop := ∀ (t : Qp p) (y : Fl p), y ^ p ^ f = y → (t : ℂ_[p]) = y.untilt → t • u = ofA (tm y) * u

def HasDeg (f : ℕ) (γ : 𝒢) (β : Fl p →+* Fl p) (a : 𝒢) : Prop := ∃ l : Filter ℕ, l.NeBot ∧ Tendsto (γ ^ ·) l (𝓝 a) ∧
  ∀ (y : Fl p) (n : ℕ), 0 < n → y ^ p ^ n = y → ∀ᶠ m in l, β y = y ^ (p ^ f) ^ m

structure IsLang (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (f : ℕ) (γ : 𝒢) (u : Char p 𝒢 → TensorAinf p) : Prop where
  form_mem : ∀ Φ, (fun χ => (form Φ (u χ) : ℂ_[p])) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)
  unit : ∃ i ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ, th (u χ) * i χ = 1
  dig : ∀ χ, InTeichmullerDigitSummand f (u χ)
  act : ∀ β a, HasDeg f γ β a → ∀ χ, tiltEndomorphismMap β (u χ) = (χ a : Qp p) • u χ

structure IsEv (t : AddChar (PInvertedNaturals p) (Fl p)) (ev : D.holIn (CoefficientIntegersInCp E) →+* TensorAinf p) : Prop where
  mem : ∀ f, ev f ∈ Lat E
  const : ∀ f (c : Qp p), f.1 = (fun _ => (c : ℂ_[p])) → ev f = algebraMap _ _ c
  var : ∀ f b, f.1 = (fun x => D.T x 0 b) → ev f = ofA (tm (t b))

variable (U) in
def lubinTateCoordinateRatio (s : Γ p) (Z : X → ℂ_[p]) (x : X) : ℂ_[p] := emb K s U.π + Z x ^ (p ^ U.f - 1)

variable (U) in
structure Coord (s : Γ p) (v : L.X) (Z : L.X → ℂ_[p]) : Prop where
  mem : Z ∈ L.D.holIn (CoefficientIntegersInCp (K.map s.toAlgHom))
  sys : L.D.IsSys fun _ => Z
  zero : Z 0 = 0
  smul : ∀ x, Z (U.π • x) = emb K s U.π * Z x + Z x ^ p ^ U.f
  eq_iff : ∀ a b : K, Z (a • v) = Z (b • v) ↔ ‖a - b‖ < 1
  log : ∃ A ∈ L.D.holIn (CoefficientFieldInCp (K.map s.toAlgHom)), L.q (emb K s) = A * lubinTateCoordinateRatio U s Z ∧ ∀ a : K, ‖a‖ = 1 → A (a • v) ≠ 0

end ArtinSoluble.C.Rec.Leg
