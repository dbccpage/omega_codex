import Gln.AnabelianGeometry.HilbertianFields.Statement
set_option autoImplicit false
namespace HilbertianFields
open Polynomial IntermediateField Filter

def IsGenericallySeparable {R : Type} [CommRing R] (h : R[X]) : Prop := ∃ (a b : R[X]) (d : R), d ≠ 0 ∧ a * h + b * derivative h = C d

def HasRootlessSpecializations (K R S : Type) [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] : Prop :=
  ∀ (H : Finset R[X]) (g : R), g ≠ 0 → (∀ h ∈ H, h.Monic ∧ IsGenericallySeparable h ∧ ∀ x, ¬ h.IsRoot x) →
    ∃ φ : R →ₐ[K] S, φ g ≠ 0 ∧ ∀ h ∈ H, ∀ x, ¬ (h.map φ.toRingHom).IsRoot x

def RootlessHilbertian (K : Type) [Field K] : Prop := ∀ (H : Finset K[X][X]) (g : K[X]), g ≠ 0 →
  (∀ h ∈ H, h.Monic ∧ IsGenericallySeparable h ∧ ∀ x, ¬ h.IsRoot x) → ∃ a : K, g.eval a ≠ 0 ∧ ∀ h ∈ H, ∀ x, h.evalEval a x ≠ 0

def OneVariableHilbertian (K : Type) [Field K] : Prop := ∀ f : K[X][X], f.Monic → Irreducible f →
  (f.map (algebraMap _ (RatFunc K))).Separable → {a : K | Irreducible (f.map (evalRingHom a))}.Infinite

def IsGenericUltrafilter (K R : Type) [Field K] [CommRing R] [Algebra K R] (U : Ultrafilter (R →ₐ[K] K)) : Prop :=
  (∀ g : R, g ≠ 0 → ∀ᶠ φ : R →ₐ[K] K in U, φ g ≠ 0) ∧ ∀ (h : R[X]) (x : (R →ₐ[K] K) → K), h.Monic → IsGenericallySeparable h →
    (∀ᶠ φ : R →ₐ[K] K in U, (h.map φ.toRingHom).IsRoot (x φ)) → ∃ r : R, ∀ᶠ φ : R →ₐ[K] K in U, φ r = x φ

def ultrafilterNullIdeal₈ {I : Type} (U : Ultrafilter I) (E : Type) [Field E] : Ideal (I → E) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  add_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun i h => by simp [h.1, h.2]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' := fun c x hx => Eventually.mono hx fun i h => by simp [h]

instance isMaximal_nul_ultrafilter {I : Type} (U : Ultrafilter I) (E : Type) [Field E] : (ultrafilterNullIdeal₈ U E).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · obtain ⟨i, hi⟩ := Eventually.exists (f := (U : Filter I)) h
    simp at hi
  · have h1 : ∀ᶠ i in U, x i ≠ 0 := Ultrafilter.eventually_not.2 hx
    have h2 : (1 - (fun i => (x i)⁻¹) * x) ∈ ultrafilterNullIdeal₈ U E := h1.mono fun i h => by simp [h]
    simpa using J.add_mem (hJ h2) (J.mul_mem_left (fun i => (x i)⁻¹) hxJ)

abbrev FieldUltrapower₂ {I : Type} (U : Ultrafilter I) (E : Type) [Field E] : Type := (I → E) ⧸ ultrafilterNullIdeal₈ U E
noncomputable instance instFieldUltrapowerMk₂ {I : Type} (U : Ultrafilter I) (E : Type) [Field E] : Field (FieldUltrapower₂ U E) := Ideal.Quotient.field _
abbrev ultrapowerMk₂ {I : Type} (U : Ultrafilter I) {E : Type} [Field E] : (I → E) →+* FieldUltrapower₂ U E := Ideal.Quotient.mk _
theorem ultrapower_eq_iff {I : Type} (U : Ultrafilter I) {E : Type} [Field E] (x y : I → E) :
    ultrapowerMk₂ U x = ultrapowerMk₂ U y ↔ ∀ᶠ i in U, x i = y i :=
  Ideal.Quotient.eq.trans (by change (∀ᶠ i in U, x i - y i = 0) ↔ _; simp [sub_eq_zero])

def GenericallySeparableIffSeparable : Prop := ∀ (R F : Type) [CommRing R] [Field F] (ι : R →+* F) (h : R[X]), Function.Injective ι →
  (IsGenericallySeparable h ↔ (h.map ι).Separable)
def GenericUltrafilterExists : Prop := ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R], HasRootlessSpecializations K R K → ∃ U, IsGenericUltrafilter K R U
def RootlessSpecializationsTransitive : Prop := ∀ (K R S T : Type) [Field K] [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [CommRing T]
  [Algebra K R] [Algebra K S] [Algebra K T], HasRootlessSpecializations K R S → HasRootlessSpecializations K S T → HasRootlessSpecializations K R T
def MonicRootDegreeBound : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (h : S[X][X]) (ξ : S[X]) (D : ℕ), h.Monic →
  (∀ i, (h.coeff i).natDegree ≤ D) → h.IsRoot ξ → ξ.natDegree ≤ D
def RootlessSpecializationsAddVariable : Prop := ∀ (K R : Type) [Field K] [Infinite K] [CommRing R] [IsDomain R] [Algebra K R]
  (U : Ultrafilter (R →ₐ[K] K)), IsGenericUltrafilter K R U → HasRootlessSpecializations K R[X] K[X]
def RootlessSpecializationsManyVariables : Prop := ∀ (K : Type) [Field K], RootlessHilbertian K → Infinite K ∧ ∀ r : ℕ, HasRootlessSpecializations K (MvPolynomial (Fin r) K) K
def IrreducibleOverPrimaryExtension : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (f : F[X]),
  (∀ x : Ω, IsSeparable F x → x ∈ (⊥ : IntermediateField F Ω)) → Irreducible f → f.Separable →
  Irreducible (f.map (algebraMap F Ω))
def LosTheoremIrreducibility : Prop := ∀ (I K : Type) [Field K] (U : Ultrafilter I) (p : (I → K)[X]),
  Irreducible (p.map (ultrapowerMk₂ U)) ↔ ∀ᶠ i in U, Irreducible (p.map (Pi.evalRingHom (fun _ => K) i))
def AlgebraicallyClosedInUltrapower : Prop := ∀ (I E : Type) [Field E] (U : Ultrafilter I) (z : FieldUltrapower₂ U E), IsAlgebraic E z →
  z ∈ Set.range (algebraMap E (FieldUltrapower₂ U E))
def MonicLiftOfScaledMinpoly : Prop := ∀ (R F Ω : Type) [CommRing R] [Field F] [Field Ω] [Algebra F Ω] (ι : R →+* F) (x : Ω),
  Function.Injective ι → (∀ z : F, ∃ a b : R, z = ι a / ι b) → IsSeparable F x →
  ∃ (h : R[X]) (d : R), d ≠ 0 ∧ h.Monic ∧ IsGenericallySeparable h ∧ h.map ι = minpoly F (algebraMap F Ω (ι d) * x)
def GenericUltrafilterKeepsIrreducibility : Prop := ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R] (U : Ultrafilter (R →ₐ[K] K)) (f : R[X]),
  IsGenericUltrafilter K R U → Irreducible (f.map (algebraMap R (FractionRing R))) → (f.map (algebraMap R (FractionRing R))).Separable →
  ∀ᶠ φ : R →ₐ[K] K in U, Irreducible (f.map φ.toRingHom)
def SplittingFieldPrimitiveElement : Prop := ∀ (F : Type) [Field F] (H : Finset F[X]), (∀ h ∈ H, h.Separable) → ∃ θ : AlgebraicClosure F,
  IsSeparable F θ ∧ ∀ (d : F) (Ω : Type) [Field Ω] [Algebra F Ω], d ≠ 0 →
    Irreducible ((minpoly F (algebraMap F _ d * θ)).map (algebraMap F Ω)) →
    ∀ h ∈ H, ∀ x : Ω, aeval x h = 0 → x ∈ (⊥ : IntermediateField F Ω)
def RootlessHilbertianOfOneVariable : Prop := ∀ (K : Type) [Field K], OneVariableHilbertian K → RootlessHilbertian K
def OneVariableOfHilbertian : Prop := ∀ (K : Type) [Field K], Hilbertian K → OneVariableHilbertian K
def HilbertianOfRootlessHilbertian : Prop := ∀ (K : Type) [Field K], RootlessHilbertian K → Hilbertian K
def MemAdjoinOfFixedByStabilizer : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (G : Subgroup Gal(Ω/F)) (Y : Set Ω) (x : Ω),
  (∀ z, IsSeparable F z → (∀ a ∈ G, a z = z) → z ∈ (⊥ : IntermediateField F Ω)) → Y.Finite →
  (∀ y ∈ Y, IsSeparable F y) → IsSeparable F x → (∀ a ∈ G, (∀ y ∈ Y, a y = y) → a x = x) → x ∈ adjoin F Y
def ConjugateCombinationsAlgebraicIndependent : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra E Ω] [Algebra K Ω]
  [IsScalarTower K E Ω] [IsGalois K E] (K' : IntermediateField K E) (n : ℕ) (b : Module.Basis (Fin n) K K') (s : Fin n → Ω),
  AlgebraicIndependent K s → AlgebraicIndependent E (fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • s i) ∧
    ∀ i, s i ∈ Submodule.span E (Set.range fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • s i)
def RationalRootIsPolynomial : Prop := ∀ (E Ω : Type) [Field E] [Infinite E] [Field Ω] [Algebra E Ω] (E' : IntermediateField E Ω) (t x : Ω)
  (h : E[X][X]), (∀ z : Ω, IsAlgebraic E z → z ∈ Set.range (algebraMap E Ω)) → Transcendental E' t → x ∈ adjoin E' {t} →
  h.Monic → aevalAeval t x h = 0 → ∃ P : E[X], h.IsRoot P ∧ x = aeval t P
def PolynomialRootOfIndependentParameters : Prop := ∀ (E Ω J : Type) [Field E] [Infinite E] [Field Ω] [Algebra E Ω] (t : J → Ω) (j₀ : J) (Y : Set Ω) (x : Ω)
  (h : E[X][X]), (∀ z : Ω, IsAlgebraic E z → z ∈ Set.range (algebraMap E Ω)) → AlgebraicIndependent E t →
  (∀ y ∈ Y, ∃ j ≠ j₀, ∃ h' : E[X][X], h'.Monic ∧ aevalAeval (t j) y h' = 0) → x ∈ adjoin E (Set.range t ∪ Y) →
  h.Monic → aevalAeval (t j₀) x h = 0 → ∃ P : E[X], h.IsRoot P ∧ x = aeval (t j₀) P
def HaranTiedRootSpecialization : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (K' : IntermediateField K E)
  [FiniteDimensional K K'] (L : Finset E) (H : Finset E[X][X]) (g : E[X]), RootlessHilbertian K → g ≠ 0 →
  (∀ h ∈ H, h.Monic ∧ IsGenericallySeparable h ∧ ∀ i j, (h.coeff i).coeff j ∈ K') → ∃ t ∈ K', g.eval t ≠ 0 ∧ ∀ h ∈ H, ∀ x, h.evalEval t x = 0 →
    (∀ a : Gal(E/K), (∀ y ∈ L, a y = y) → (∀ c : Gal(E/K), (∃ y ∈ K', c y ≠ y) → a (c x) = c x) → a x = x) →
    ∃ P : E[X], h.IsRoot P ∧ x = P.eval t
def GaloisTiedConjugatesCriterion : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (M : IntermediateField K E)
  (S : Finset E), RootlessHilbertian K → (∀ y ∈ S, y ∈ M) → (∀ d : ℕ, ∃ L : Finset E, ∀ x ∈ M, (minpoly K x).natDegree ≤ d →
    ∀ a : Gal(E/K), (∀ y ∈ L, a y = y) → (∀ c : Gal(E/K), (∃ y ∈ S, c y ≠ y) → a (c x) = c x) → a x = x) → RootlessHilbertian M
def RootlessHilbertianPurelyInseparable : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M] [IsPurelyInseparable K M], RootlessHilbertian K → RootlessHilbertian M
def NormalCriterionOfGaloisCriterion : Prop := GaloisTiedConjugatesCriterion → RootlessHilbertianPurelyInseparable → (∀ (K : Type) [Field K], Hilbertian K ↔ RootlessHilbertian K) → TiedConjugatesCriterion

theorem hilbertian_iff_rootlessHilbertian_of_implications (a : OneVariableOfHilbertian) (b : RootlessHilbertianOfOneVariable) (c : HilbertianOfRootlessHilbertian) (K : Type) [Field K] : Hilbertian K ↔ RootlessHilbertian K := ⟨fun h => b K (a K h), c K⟩
theorem hilbertianIffOneVariable_of_implications (a : OneVariableOfHilbertian) (b : RootlessHilbertianOfOneVariable) (c : HilbertianOfRootlessHilbertian) : HilbertianIffOneVariable := fun K _ => ⟨a K, fun h => c K (b K h)⟩

end HilbertianFields
