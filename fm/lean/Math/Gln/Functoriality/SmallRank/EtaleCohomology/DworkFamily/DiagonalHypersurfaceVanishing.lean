import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LefschetzFormula
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
def DiagonalAutTrivialOffMiddle : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (a : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w) (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (α : X ⟶ X) (j₀ : Fin (M + 1))
  (ζ : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ), 2 ≤ M → 0 < m → IsUnit (m : UnitarySimilitudeShimura.LocalizedIntegers w) → (∀ k, IsUnit (a k)) → (l : Zb) ∉ v.P →
  Hyp M (fermatDiagonalForm M m a) i → ζ ^ m = 1 →
  (∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) b (φ : .of (UnitarySimilitudeShimura.LocalizedIntegers w) ⟶ B), IsHomogeneousCoords (g ≫ i) b →
    g ≫ i ≫ ProjSpace.π _ M = Spec.map φ →
    IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom ((Function.update (fun _ => (1 : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ)) j₀ ζ k : UnitarySimilitudeShimura.LocalizedIntegers w)) * b k)) →
  ∀ (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ), r ≠ M - 1 →
    (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) r = LinearMap.id
def FermatJacobiSums : Prop := ∀ (m s : ℕ) (a : Fin s → ZMod m) (P : Ideal Zb) (Q : ℕ), 0 < m → 2 ≤ s → P.IsMaximal →
  (m : Zb) ∉ P → (∃ p r : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ 0 < r ∧ Q = p ^ r) → Q ≡ 1 [MOD m] → ∑ i, a i = 0 →
  ((∀ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q * DworkFamily.fermatJacobiTwistedCount m s (-a) P Q = (Q : Qb) ^ (s - 2) ∧ DworkFamily.fermatJacobiTwistedCount m s a P Q ≠ 0) ∧
  ((∃ i, a i = 0) → (∃ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q = 0)
def PowerSumsDetermineMultiset₂ : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : Multiset K),
  ((∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum) → (∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) → A = B) ∧
  ∀ γ : K, γ ≠ 0 → (∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) →
    A.card = 1 ∧ B.card = 1
end T
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra

instance muFin (m : ℕ) [NeZero m] : Fintype (rootsOfUnity m Qb) := Fintype.ofFinite _

def chi {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) {m M : ℕ} (a : Fin (M + 1) → ZMod m)
    (ξ : Fin (M + 1) → rootsOfUnity m Qb) : Ql l :=
  ∏ i, j (((ξ i : Qbˣ) : Qb)) ^ (a i).val

structure FermatCohomologyData (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℚ_[l] V]
  fin : Module.Finite ℚ_[l] V
  ρ : (Fin (M + 1) → rootsOfUnity m Qb) →* Module.End ℚ_[l] V
  gal : G →* Module.End ℚ_[l] V
  gal_ρ : ∀ (g : G) (ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb),
    (∀ i, g ((ξ i : Qbˣ) : Qb) = ((ξ' i : Qbˣ) : Qb)) → gal g * ρ ξ = ρ ξ' * gal g
  cont : ∀ (x : V) (u : Module.Dual ℚ_[l] V), ContinuousOn (fun g => u (gal g x)) (Gal (cyc m))
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (cyc m), gal g = 1
  tr : ∀ (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ), P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P →
    IsFrob (cyc m) P φ → 1 ≤ r → (∃ i, a i ≠ 0) → ∑ i, a i = 0 →
    (-1) ^ (M - 1) * ∑ ξ, chi j a ξ *
        algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] V (ρ ξ * gal (φ⁻¹ ^ r))) =
      (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r))
  b : V →ₗ[ℚ_[l]] V →ₗ[ℚ_[l]] ℚ_[l]
  b_nondegenerate : ∀ x, (∀ y, b x y = 0) → x = 0
  b_ρ : ∀ ξ x y, b (ρ ξ x) (ρ ξ y) = b x y
  b_gal : ∀ (g : G) x y, eps l g ^ (M - 1) * algebraMap ℚ_[l] (Ql l) (b (gal g x) (gal g y)) =
    algebraMap ℚ_[l] (Ql l) (b x y)
  cris : ∀ (P : Ideal Zb) (r : Rep 1 (Ol l)), P.IsMaximal → (l : Zb) ∈ P → IsRep (loc (cyc m) P) r →
    UnitarySimilitudeShimura.SubQ (loc (cyc m) P) (fun g => gal g) (gen r) → TameTaylorWilesSystems.Box 1 (M - 1) (cyc m) P r

attribute [instance] FermatCohomologyData.addCommGroup₂ FermatCohomologyData.mod

def Eff {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M))
    (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (ψ : R' →+* R) (ξ : Fin (M + 1) → R) (α : X ⟶ X') : Prop :=
  α ≫ i' ≫ ProjSpace.π R' M = i ≫ ProjSpace.π R M ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ ∧
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
    g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i') (fun k => φ.hom (ξ k) * a k)

def gr {k : Fld} {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)} {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (α : X ⟶ X) (h : α ≫ f = f) : UnitarySimilitudeShimura.IntegralCorrespondence f where
  C := X
  g := f
  c₁ := α
  c₂ := 𝟙 X
  h₁ := h
  h₂ := Category.id_comp f
  fin := inferInstance
  fe := by
    have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [UnitarySimilitudeShimura.bcMap]
    rw [e]
    exact ⟨inferInstance, inferInstance⟩

namespace T
def JacobiCharactersOfFermatData : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l),
  (∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → Nonempty (FermatCohomologyData l j m M)) → Nonempty (DworkFamily.Jac l j)
def FermatSpecialPointsLift : Prop := ∀ (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)), 1 ≤ M → 0 < m → (m : Zb) ∉ v.P →
  Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∃ s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w), ∀ z, v.Red (s z) z
def LefschetzNumberAffineCount : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
  (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
  (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r Q : ℕ),
  1 ≤ M → 0 < m → (m : Zb) ∉ v.P → Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α → (∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) →
  (∀ k, η k ^ m = 1) → (∀ z, v.Red (s z) z) → 1 ≤ r → Q = Nat.card (NumberField.RingOfIntegers k ⧸ w.asIdeal) ^ r →
  Q ≡ 1 [MOD m] →
  (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) * ((Q : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l])
end T
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {R R' R'' A : Type} [CommRing R] [CommRing R'] [CommRing R''] [CommRing A] {M : ℕ}
  {X X' X'' T : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)}

theorem Eff.uniq [Mono i'] {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α β : X ⟶ X'}
    (h : Eff i i' ψ ξ α) (h' : Eff i i' ψ ξ β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphism.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2 B g a φ h3 hφ.symm
  have c' := h'.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i') ≫ ProjSpace.π R' M = (g ≫ β ≫ i') ≫ ProjSpace.π R' M := by
    simp only [Category.assoc, h.1, h'.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i']
  simpa only [Category.assoc] using this

theorem Eff.comp {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α : X ⟶ X'} {ψ' : R'' →+* R'} {ξ' : Fin (M + 1) → R'}
    {β : X' ⟶ X''} (h : Eff i i' ψ ξ α) (h' : Eff i' i'' ψ' ξ' β) :
    Eff i i'' (ψ.comp ψ') (fun k => ξ k * ψ (ξ' k)) (α ≫ β) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · simp only [Category.assoc]
    rw [h'.1, reassoc_of% h.1]
    simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · have c1 := h.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i' ≫ ProjSpace.π R' M = Spec.map (CommRingCat.ofHom ψ ≫ φ) := by
      rw [Category.assoc, h.1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp]
    have c2 := h'.2 B (g ≫ α) _ (CommRingCat.ofHom ψ ≫ φ) (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ k * ψ (ξ' k)) * a k) =
        fun k => (CommRingCat.ofHom ψ ≫ φ).hom (ξ' k) * (φ.hom (ξ k) * a k) := by
      funext k
      simp only [map_mul, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      ring
    rw [this]
    simpa only [Category.assoc] using c2

theorem Eff.id' : Eff i i (RingHom.id R) (fun _ => 1) (𝟙 X) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this]; simp
  · simpa using c

theorem eff_aut {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a k) F = φ v * eval₂Hom φ a F) :
    ∃ α : X ⟶ X, IsIso α ∧ Eff i i (RingHom.id R) (fun k => (ξ k : R)) α := by
  obtain ⟨α, h1, h2, h3⟩ := aut R M F X i ξ 1 v h (by simpa using hv)
  refine ⟨α, h1, ?_, fun B g a φ c e => ?_⟩
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, h2]; simp
  · simpa using h3 B g a φ c e

theorem scaling_effect_baseChange {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ψ : R →+* A) :
    ∃ i₂ : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ ⟶ Proj (HomogeneousGrading₂ A M), Hyp M (MvPolynomial.map ψ F) i₂ ∧
      i₂ ≫ ProjSpace.π A M = pullback.snd _ _ ∧ Eff i₂ i ψ (fun _ => 1) (pullback.fst _ _) ∧
      ∀ {R₂ : Type} [CommRing R₂] {T : Scheme.{0}} (iT : T ⟶ Proj (HomogeneousGrading₂ R₂ M)) (θ : A →+* R₂) (ξ : Fin (M + 1) → R₂)
        (t : T ⟶ UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ), t ≫ pullback.snd _ _ = iT ≫ ProjSpace.π R₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ θ →
        Eff iT i (θ.comp ψ) ξ (t ≫ pullback.fst _ _) → Eff iT i₂ θ ξ t := by
  obtain ⟨i₂, h1, h2, h3⟩ := bc R A M F X i ψ h
  have cond : pullback.fst (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ) ≫ i ≫ ProjSpace.π R M =
      pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ := pullback.condition
  obtain ⟨μ, m1, m2⟩ := HypersurfaceAutomorphism.gl (A := A) (pullback.fst (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ) ≫ i) (pullback.snd _ _)
    (fun B _ a => a) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)
  have mu : i₂ = μ := ext_loc _ _ fun x => by
    obtain ⟨B, g, a, u1, u2, u3⟩ := HypersurfaceAutomorphism.nb i₂ x
    refine ⟨_, g, u1, u2, ?_⟩
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ pullback.snd (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ))
    have := m2 B g a φ (by simpa only [Category.assoc] using h3 B g a u3) hφ.symm
    exact IsHomogeneousCoords.uniq u3 this (by simp only [Category.assoc, h2, m1])
  refine ⟨i₂, h1, h2, ⟨?_, fun B g a φ c e => ?_⟩, ?_⟩
  · rw [cond, ← Category.assoc i₂, h2]
  · have : (fun k => φ.hom (1 : A) * a k) = a := by funext k; simp
    simp only [this] at *
    exact h3 B g a c
  · intro R₂ _ T iT θ ξ t e1 e2
    refine ⟨by rw [h2, e1], fun B g a φ c e => ?_⟩
    have c1 := e2.2 B g a φ c e
    rw [mu]
    have := m2 B (g ≫ t) _ (CommRingCat.ofHom θ ≫ φ) (by simpa only [Category.assoc] using c1)
      (by rw [Category.assoc, e1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp])
    simpa only [Category.assoc] using this
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {R A : Type} [CommRing R] [CommRing A] {M m : ℕ} {X : Scheme.{0}}

structure HypersurfaceBaseChange (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ψ : R →+* A) where
  i₂ : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ ⟶ Proj (HomogeneousGrading₂ A M)
  mono : Mono i₂
  snd : i₂ ≫ ProjSpace.π A M = pullback.snd _ _
  fst : Eff i₂ i ψ (fun _ => 1) (pullback.fst _ _)
  lift : ∀ {R₂ : Type} [CommRing R₂] {T : Scheme.{0}} (iT : T ⟶ Proj (HomogeneousGrading₂ R₂ M)) (θ : A →+* R₂) (ξ : Fin (M + 1) → R₂)
    (t : T ⟶ UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ), t ≫ pullback.snd _ _ = iT ≫ ProjSpace.π R₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ θ →
    Eff iT i (θ.comp ψ) ξ (t ≫ pullback.fst _ _) → Eff iT i₂ θ ξ t

attribute [instance] HypersurfaceBaseChange.mono

theorem exists_hypersurfaceBaseChange {F : MvPolynomial (Fin (M + 1)) R} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (ψ : R →+* A) :
    ∃ B : HypersurfaceBaseChange i ψ, Hyp M (MvPolynomial.map ψ F) B.i₂ := by
  obtain ⟨i₂, h1, h2, h3, h4⟩ := scaling_effect_baseChange h ψ
  have := h1.1
  exact ⟨⟨i₂, inferInstance, h2, h3, fun iT θ ξ t e f => h4 iT θ ξ t e f⟩, h1⟩

theorem map_fermat_diagonalForm (ψ : R →+* A) : MvPolynomial.map ψ (fermatDiagonalForm M m (fun _ => (1 : R))) = fermatDiagonalForm M m (fun _ => (1 : A)) := by
  simp [fermatDiagonalForm, map_sum]

theorem eval_fermat_diagonalForm_scaling (ξ : Fin (M + 1) → Rˣ) (h : ∀ k, ξ k ^ m = 1) (B : Type) [CommRing B] (φ : R →+* B)
    (a : Fin (M + 1) → B) : eval₂Hom φ (fun k => φ (ξ k) * a k) (fermatDiagonalForm M m (fun _ => (1 : R))) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (fermatDiagonalForm M m (fun _ => (1 : R))) := by
  simp only [fermatDiagonalForm, map_sum, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C, Units.val_one, map_one, one_mul, mul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h k]
  simp

section GaloisMap₂
variable {Y : UnitarySimilitudeShimura.SmallScheme₃} {f : Y ⟶ UnitarySimilitudeShimura.Sp R} {φ : R →+* A} {σ : A →+* A}

theorem galMap_fst (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [UnitarySimilitudeShimura.galMap, h, pullback.map]
  exact pullback.lift_fst _ _ _

theorem galMap_snd (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ σ := by
  simp [UnitarySimilitudeShimura.galMap, h, pullback.map]
  exact pullback.lift_snd _ _ _
end GaloisMap₂

section tower
variable {X₀ : Scheme.{0}} {i₀ : X₀ ⟶ Proj (HomogeneousGrading₂ ℤ M)}
variable (toQ : A →+* Qb) (mA : HypersurfaceBaseChange i₀ (Int.castRingHom A)) (mQ : HypersurfaceBaseChange i₀ (Int.castRingHom Qb)) (B : HypersurfaceBaseChange mA.i₂ toQ)

theorem specMap_comp_intCast : UnitarySimilitudeShimura.spectrumMap₂ toQ ≫ UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom A) = UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom Qb) := by
  have : Int.castRingHom Qb = toQ.comp (Int.castRingHom A) := RingHom.ext_int _ _
  rw [this, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem fst_cond : (pullback.fst (mA.i₂ ≫ ProjSpace.π A M) (UnitarySimilitudeShimura.spectrumMap₂ toQ) ≫ pullback.fst (i₀ ≫ ProjSpace.π ℤ M)
    (UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom A))) ≫ i₀ ≫ ProjSpace.π ℤ M =
    pullback.snd (mA.i₂ ≫ ProjSpace.π A M) (UnitarySimilitudeShimura.spectrumMap₂ toQ) ≫ UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom Qb) := by
  rw [Category.assoc, pullback.condition, mA.snd.symm, ← specMap_comp_intCast toQ, ← Category.assoc, pullback.condition, Category.assoc]

def tau : UnitarySimilitudeShimura.bc (mA.i₂ ≫ ProjSpace.π A M) toQ ⟶ UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) :=
  pullback.lift _ _ (fst_cond toQ mA)

def tauInv : UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) ⟶ UnitarySimilitudeShimura.bc (mA.i₂ ≫ ProjSpace.π A M) toQ :=
  pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ toQ) (by
    rw [pullback.condition, Category.assoc, specMap_comp_intCast])) (pullback.snd _ _) (by
    rw [mA.snd]; exact pullback.lift_snd _ _ _)

theorem tau_fst : tau toQ mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
theorem tau_snd : tau toQ mA ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
theorem inv_snd : tauInv toQ mA ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
theorem inv_fst_fst : tauInv toQ mA ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [← Category.assoc, tauInv, pullback.lift_fst]; exact pullback.lift_fst _ _ _
theorem inv_fst_snd : tauInv toQ mA ≫ pullback.fst _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ toQ := by
  rw [← Category.assoc, tauInv, pullback.lift_fst]; exact pullback.lift_snd _ _ _

theorem tau_iso : IsIso (tau toQ mA) := by
  refine ⟨tauInv toQ mA, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, inv_fst_fst, tau_fst, Category.id_comp]
      · simp only [Category.assoc, inv_fst_snd, Category.id_comp]
        rw [reassoc_of% (tau_snd toQ mA), ← pullback.condition, ← mA.snd]
    · simp only [Category.assoc, inv_snd, tau_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, tau_fst, inv_fst_fst, Category.id_comp]
    · simp only [Category.assoc, tau_snd, inv_snd, Category.id_comp]

theorem tau_eff : Eff B.i₂ mQ.i₂ (RingHom.id _) (fun _ => 1) (tau toQ mA) := by
  refine mQ.lift _ _ _ _ ?_ ?_
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, Category.comp_id, B.snd]; exact tau_snd toQ mA
  · have e := Eff.comp B.fst mA.fst
    have e2 : (RingHom.id Qb).comp (Int.castRingHom Qb) = toQ.comp (Int.castRingHom A) := RingHom.ext_int _ _
    rw [e2]
    simp only [map_one, mul_one] at e
    rw [tau_fst]
    simpa using e

theorem tau_gal {g : Qb →+* Qb} (hg : g.comp toQ = toQ) :
    UnitarySimilitudeShimura.galMap (mA.i₂ ≫ ProjSpace.π A M) toQ g ≫ tau toQ mA =
      tau toQ mA ≫ UnitarySimilitudeShimura.galMap (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) g := by
  have hz : g.comp (Int.castRingHom Qb) = Int.castRingHom Qb := RingHom.ext_int _ _
  apply pullback.hom_ext
  · rw [Category.assoc, tau_fst, Category.assoc, galMap_fst hz, tau_fst, reassoc_of% (galMap_fst hg)]
  · rw [Category.assoc, tau_snd, Category.assoc, galMap_snd hz, galMap_snd hg, reassoc_of% (tau_snd toQ mA)]
end tower
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreRepresentation

section scheme
variable {R : Type} [CommRing R] {M : ℕ}

theorem exists_dworkHypersurface (hM : 1 ≤ M) (c τ : R) :
    ∃ (X : Scheme.{0}) (i : X ⟶ Proj (HomogeneousGrading₂ R M)), Hyp M (dwF M c τ) i :=
  hyp R M (M + 1) _ (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds R M hM).1 c τ).1
def dwX (hM : 1 ≤ M) (c τ : R) : Scheme.{0} := (exists_dworkHypersurface hM c τ).choose
def dwI (hM : 1 ≤ M) (c τ : R) : dwX hM c τ ⟶ Proj (HomogeneousGrading₂ R M) := (exists_dworkHypersurface hM c τ).choose_spec.choose
theorem dwH (hM : 1 ≤ M) (c τ : R) : Hyp M (dwF M c τ) (dwI hM c τ) :=
  (exists_dworkHypersurface hM c τ).choose_spec.choose_spec
def dworkStructureMap (hM : 1 ≤ M) (c τ : R) : dwX hM c τ ⟶ UnitarySimilitudeShimura.Sp R := dwI hM c τ ≫ ProjSpace.π R M

theorem map_dworkForm {A : Type} [CommRing A] (φ : R →+* A) (c τ : R) :
    MvPolynomial.map φ (dwF M c τ) = dwF M (φ c) (φ τ) := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, MvPolynomial.map_C, MvPolynomial.map_X, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

def IsSub {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R) (p : Equiv.Perm (Fin (M + 1)))
    (α : X ⟶ X) : Prop :=
  IsIso α ∧ α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
      g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * a (p k))
def sm {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R) (p : Equiv.Perm (Fin (M + 1))) : X ⟶ X :=
  if h : ∃ α, IsSub i ξ p α then h.choose else 𝟙 X
def pm (M : ℕ) (b : ZMod (M + 1)) : Equiv.Perm (Fin (M + 1)) :=
  if h : IsUnit b then ((ZMod.finEquiv (M + 1)).toEquiv.trans (Units.mulLeft h.unit)).trans
    (ZMod.finEquiv (M + 1)).symm.toEquiv else 1
theorem zmod_finEquiv_eq_val (k : Fin (M + 1)) : ZMod.finEquiv (M + 1) k = (k.val : ZMod (M + 1)) := by
  exact (ZMod.natCast_zmod_val (ZMod.finEquiv (M + 1) k)).symm
theorem mulPerm_val_cast₂ {b : ZMod (M + 1)} (h : IsUnit b) (k : Fin (M + 1)) :
    (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * (k.val : ZMod (M + 1)) := by
  rw [← zmod_finEquiv_eq_val, ← zmod_finEquiv_eq_val, pm, dif_pos h]
  simp [Units.mulLeft]
theorem mulPerm_zero₂ (b : ZMod (M + 1)) : pm M b 0 = 0 := by
  unfold pm
  split_ifs with h
  · simp [Units.mulLeft]
  · rfl
end scheme

variable (l : ℕ) [Fact l.Prime]

abbrev V (X : Scheme.{0}) (r : ℕ) : Type := Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H X r
def pb {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) : V l Y r →ₗ[Ql l] V l X r :=
  ((EtaleCohomologyTheory.W l).pull f r).baseChange (Ql l)
def Lat (X : Scheme.{0}) (r : ℕ) : Submodule (Ol l) (V l X r) :=
  Submodule.span (Ol l) {v | ∃ t : EtaleCohomologyTheory.IntegralAdicCohomology l X r, v = (1 : Ql l) ⊗ₜ[ℚ_[l]]
    (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)}

section act
variable {M : ℕ}
def DiagonalProductOneGroup (M : ℕ) : Set (Fin (M + 1) → Qb) := {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1}
structure Act (M : ℕ) (X : Scheme.{0}) where
  h : (Fin (M + 1) → Qb) → (X ⟶ X)
  p : ZMod (M + 1) → (X ⟶ X)
  d : Qb → (X ⟶ X)
def hAct {K : Type} [CommRing K] {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ K M)) (θ : Qb →+* K) : Act M X where
  h ξ := sm i (fun k => θ (ξ k)) 1
  p b := sm i (fun _ => 1) (pm M b)
  d z := sm i (Function.update (fun _ => 1) 0 (θ z)) 1

variable {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (n u r : ℕ)
def diagonalCharacterValue (ξ : Fin (M + 1) → Qb) : Ql l := ∏ k, j (ξ k) ^ a k
def Ech : V l X r →ₗ[Ql l] V l X r :=
  ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ • ∑ᶠ (ξ : Fin (M + 1) → Qb) (_ : ξ ∈ DiagonalProductOneGroup M), diagonalCharacterValue l j a ξ • pb l (A.h ξ) r
def PullbackSymmetrisation : V l X r →ₗ[Ql l] V l X r := ∑ m ∈ Finset.range n, pb l (A.p ((u : ZMod (M + 1)) ^ m)) r
def SymmetrisedEigenspace₃ : Submodule (Ql l) (V l X r) := LinearMap.range (PullbackSymmetrisation l A n u r ∘ₗ Ech l A j a r)
def SymmetrisedEigenlattice₃ : Submodule (Ol l) (V l X r) := Lat l X r ⊓ (SymmetrisedEigenspace₃ l A j a n u r).restrictScalars (Ol l)
def IsScalingEigenbasis (b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l A j a n u r)) : Prop :=
  ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n, pb l (A.d z) r (b m : V l X r) =
    (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : V l X r)
def bs : Option (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l A j a n u r)) :=
  if h : ∃ b, IsScalingEigenbasis l A j a n u r b then some h.choose
  else if h : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l A j a n u r)) then some h.some else none
end act

section mat
variable {W : Type} [AddCommGroup W] [Module (Ql l) W]
def Stab (L : Submodule (Ol l) W) (T : W →ₗ[Ql l] W) : Prop := Function.Bijective T ∧ ∀ v, T v ∈ L ↔ v ∈ L
def Stab.eqv {L : Submodule (Ol l) W} {T : W →ₗ[Ql l] W} (h : Stab l L T) : L ≃ₗ[Ol l] L :=
  LinearEquiv.ofBijective ((T.restrictScalars (Ol l)).restrict fun v hv => (h.2 v).2 hv)
    ⟨fun x y e => Subtype.ext (h.1.1 (congrArg Subtype.val e)), fun y => by
      obtain ⟨v, hv⟩ := h.1.2 (y : W)
      exact ⟨⟨v, (h.2 v).1 (hv ▸ y.2)⟩, Subtype.ext hv⟩⟩
def mxB {n : ℕ} {L : Submodule (Ol l) W} (b : Module.Basis (Fin n) (Ol l) L) (T : W →ₗ[Ql l] W) :
    GL (Fin n) (Ol l) :=
  if h : Stab l L T then Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (Stab.eqv l h)) else 1
def mxO {n : ℕ} {L : Submodule (Ol l) W} (b : Option (Module.Basis (Fin n) (Ol l) L)) (T : W →ₗ[Ql l] W) :
    GL (Fin n) (Ol l) := (b.map fun b => mxB l b T).getD 1
end mat

def mat {M : ℕ} {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (n u r : ℕ)
    (T : V l X r →ₗ[Ql l] V l X r) : GL (Fin n) (Ol l) := mxO l (bs l A j a n u r) T

section fibre
variable {M : ℕ} (hM : 1 ≤ M) (n u : ℕ)
def k0 (c τ : Qb) : Fld := DworkFamily.K0 (M + 1) n u ⊔ IntermediateField.adjoin ℚ {c, τ}
theorem c_mem (c τ : Qb) : c ∈ k0 (M := M) n u c τ :=
  (le_sup_right : _ ≤ k0 (M := M) n u c τ) (IntermediateField.subset_adjoin _ _ (by simp))
theorem t_mem (c τ : Qb) : τ ∈ k0 (M := M) n u c τ :=
  (le_sup_right : _ ≤ k0 (M := M) n u c τ) (IntermediateField.subset_adjoin _ _ (by simp))
abbrev fX (c τ : Qb) : Scheme.{0} :=
  dwX (R := k0 (M := M) n u c τ) hM ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩
abbrev ff (c τ : Qb) : fX hM n u c τ ⟶ UnitarySimilitudeShimura.Sp (k0 (M := M) n u c τ) := dworkStructureMap hM _ _
abbrev fe (c τ : Qb) : k0 (M := M) n u c τ →+* Qb := algebraMap _ Qb
abbrev geometricDworkFibre (c τ : Qb) : Scheme.{0} := UnitarySimilitudeShimura.bc (ff hM n u c τ) (fe (M := M) n u c τ)
theorem exists_dwork_baseChange (c τ : Qb) : ∃ B : FermatDiagonalActionJacobiCount.HypersurfaceBaseChange (dwI hM (R := k0 (M := M) n u c τ) ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩)
    (fe (M := M) n u c τ), Hyp M (dwF M c τ) B.i₂ := by
  obtain ⟨B, h⟩ := FermatDiagonalActionJacobiCount.exists_hypersurfaceBaseChange (dwH hM ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩) (fe (M := M) n u c τ)
  rw [map_dworkForm] at h
  exact ⟨B, h⟩
def dworkFibreBaseChangeData (c τ : Qb) : FermatDiagonalActionJacobiCount.HypersurfaceBaseChange (dwI hM (R := k0 (M := M) n u c τ) ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩)
    (fe (M := M) n u c τ) := (exists_dwork_baseChange hM n u c τ).choose
def iq (c τ : Qb) : geometricDworkFibre hM n u c τ ⟶ Proj (HomogeneousGrading₂ Qb M) := (dworkFibreBaseChangeData hM n u c τ).i₂
theorem iqH (c τ : Qb) : Hyp M (dwF M c τ) (iq hM n u c τ) := (exists_dwork_baseChange hM n u c τ).choose_spec
def gm (c τ : Qb) (g : G) : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c τ :=
  UnitarySimilitudeShimura.galMap (ff hM n u c τ) (fe (M := M) n u c τ) (g : Qb →+* Qb)
variable (j : Qb →+* Ql l)
def fA (c τ : Qb) : Act M (geometricDworkFibre hM n u c τ) := hAct (iq hM n u c τ) (RingHom.id Qb)
def fm (c τ : Qb) (T : V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibre hM n u c τ) (M - 1)) : GL (Fin n) (Ol l) :=
  mat l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T
def R (c τ : Qb) : AutomorphyLiftingStatement.Rep n (Ol l) := fun g =>
  if c ≠ 0 ∧ τ ^ (M + 1) ≠ c then fm l hM n u j c τ (pb l (gm hM n u c τ g) (M - 1)) else 1
def V0 (σ : G) (z : Qb) : GL (Fin n) (Ol l) :=
  fm l hM n u j 1 0 (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) ∘ₗ pb l (gm hM n u 1 0 σ) (M - 1))
end fibre
end DworkFibreRepresentation
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreRepresentation
section sys
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

def CharacterProjector (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) : W →ₗ[Ql l] W :=
  ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ • ∑ᶠ (ξ : Fin (M + 1) → Qb) (_ : ξ ∈ DiagonalProductOneGroup M), diagonalCharacterValue l j a ξ • D ξ
def SumOverPowers (n u : ℕ) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : W →ₗ[Ql l] W :=
  ∑ m ∈ Finset.range n, P ((u : ZMod (M + 1)) ^ m)
def SymmetrisedEigenspace (j : Qb →+* Ql l) (n u : ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) :
    Submodule (Ql l) W := LinearMap.range (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
def SymmetrisedEigenlattice (j : Qb →+* Ql l) (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Submodule (Ol l) W :=
  L ⊓ (SymmetrisedEigenspace l j n u D P).restrictScalars (Ol l)

structure Sys (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Prop where
  par : DworkFamily.Par (M + 1) n u
  lN : ¬ l ∣ M + 1
  fd : FiniteDimensional (Ql l) W
  fg : L.FG
  span : Submodule.span (Ql l) (L : Set W) = ⊤
  D1 : D (fun _ => 1) = LinearMap.id
  Dm : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ ξ' ∈ DiagonalProductOneGroup M, D (ξ * ξ') = D ξ ∘ₗ D ξ'
  DL : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v ∈ L, D ξ v ∈ L
  P1 : P 1 = LinearMap.id
  Pm : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → P (b * b') = P b ∘ₗ P b'
  PermMem : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v ∈ L, P b v ∈ L
  PD : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ P b = P b ∘ₗ D (fun k => ξ (pm M b k))
def Nrm (n u : ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) (s : ZMod (M + 1))
    (G : W →ₗ[Ql l] W) : Prop :=
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → G ∘ₗ P b = P b ∘ₗ G) ∧
    ∀ ξ ∈ DiagonalProductOneGroup M, G ∘ₗ D ξ = D (fun k => ξ k ^ s.val) ∘ₗ G
end sys
end DworkFibreRepresentation

namespace T
open DworkFibreRepresentation
def EigenProjectorBasicFacts : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys l n u L D P →
  let E := CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D
  let S := SumOverPowers l n u P
  E ∘ₗ E = E ∧ (∀ v ∈ L, E v ∈ L) ∧ (∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ E = (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • E) ∧
  (∀ v, E v = v → E (S v) = v) ∧
  (∀ v, v ∈ SymmetrisedEigenlattice l j n u L D P ↔ ∃ w ∈ L, E w = w ∧ S w = v)
def SymmetrisedLatticeFree : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys l n u L D P →
  Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P))) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)),
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace l j n u D P
def SymmetrisedLatticeAutTrace : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G G' : W →ₗ[Ql l] W), Sys l n u L D P → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u D P s G → Nrm l n u D P s' G' → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id →
  (∀ v ∈ L, G v ∈ L) → (∀ v ∈ L, G' v ∈ L) →
  Stab l (SymmetrisedEigenlattice l j n u L D P) G ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)),
    ((mxB l b G).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) W (P s' ∘ₗ G ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
def LatticeMatrixMultiplicativity : Prop := ∀ (l : ℕ) [Fact l.Prime] {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W']
  [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {m : ℕ}
  (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L'),
  (∀ T T' : W →ₗ[Ql l] W, Stab l L T → Stab l L T' → mxB l b (T ∘ₗ T') = mxB l b T * mxB l b T') ∧
  mxB l b LinearMap.id = 1 ∧
  (∀ T, Stab l L T → ∀ i, T (b i : W) = ∑ k, (((mxB l b T).val k i : Ol l) : Ql l) • (b k : W)) ∧
  ∀ e : W ≃ₗ[Ql l] W', (∀ v, e v ∈ L' ↔ v ∈ L) → ∃ X : GL (Fin m) (Ol l), ∀ (T : W →ₗ[Ql l] W) (T' : W' →ₗ[Ql l] W'),
    Stab l L T → (∀ v, T' (e v) = e (T v)) → mxB l b' T' = X * mxB l b T * X⁻¹
end T
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace T
open DworkFibreRepresentation
def LatticeMatrixContinuity : Prop := ∀ (l : ℕ) [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] [FiniteDimensional ℚ_[l] H]
  {Γ : Type} [TopologicalSpace Γ] (S : Set Γ) (ρ : Γ → Module.End ℚ_[l] H) (L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H))
  {m : ℕ} (b : Module.Basis (Fin m) (Ol l) L),
  LinearIndependent (Ql l) (fun i => (b i : Ql l ⊗[ℚ_[l]] H)) →
  (∀ g ∈ S, Stab l L ((ρ g).baseChange (Ql l))) →
  (∀ x (u : Module.Dual ℚ_[l] H), ContinuousOn (fun g => algebraMap ℚ_[l] (Ql l) (u (ρ g x))) S) →
  ContinuousOn (fun g => (mxB l b ((ρ g).baseChange (Ql l))).val.map (algebraMap (Ol l) (Ql l))) S
def SymmetrisedLatticePolarisation : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l),
  Sys l n u L D P → (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ x) (D ξ y) = B x y) →
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y) → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.MemPowersMod (M + 1) n u t →
  t * t' = 1 → Nrm l n u D P (-a) Gs → Gs ∘ₗ Gs' = LinearMap.id → Gs' ∘ₗ Gs = LinearMap.id →
  Nrm l n u D P t G → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id → (∀ x y, e * B (G x) (G y) = B x y) →
  e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) =
    LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
def ReducedTraceCyclotomic : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {H : Type} [AddCommGroup H] [Module ℚ_[l] H]
  {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} (D₀ : (Fin (M + 1) → Qb) → Module.End ℚ_[l] H)
  (P₀ : ZMod (M + 1) → Module.End ℚ_[l] H) (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G₀ G₀' : Module.End ℚ_[l] H)
  {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L (fun ξ => (D₀ ξ).baseChange (Ql l))
    (fun b => (P₀ b).baseChange (Ql l)))) (f : ℕ),
  Sys l n u L (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s (G₀.baseChange (Ql l)) →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s' (G₀'.baseChange (Ql l)) →
  G₀ * G₀' = 1 → G₀' * G₀ = 1 → (∀ v ∈ L, G₀.baseChange (Ql l) v ∈ L) → (∀ v ∈ L, G₀'.baseChange (Ql l) v ∈ L) →
  l ^ f ≡ 1 [MOD M + 1] →
  ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace ^ (l ^ f) =
    ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace
def SymmetrisedLatticeEigenbasis : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)), Sys l n u L D P →
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) → Z 1 = LinearMap.id →
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z') →
  (∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L) →
  Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n →
  (∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) →
  ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
    Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W)
end T
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkEigenspaceBasics
open DworkFibreRepresentation
variable (l : ℕ) [Fact l.Prime] {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W']
  [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {m : ℕ}

theorem stab_comp {T T' : W →ₗ[Ql l] W} (h : Stab l L T) (h' : Stab l L T') : Stab l L (T ∘ₗ T') :=
  ⟨h.1.comp h'.1, fun v => (h.2 _).trans (h'.2 v)⟩
theorem stab_id : Stab l L (LinearMap.id : W →ₗ[Ql l] W) := ⟨Function.bijective_id, fun _ => Iff.rfl⟩

theorem latticeMatrix_val (b : Module.Basis (Fin m) (Ol l) L) {T : W →ₗ[Ql l] W} (h : Stab l L T) :
    (mxB l b T).val = LinearMap.toMatrixAlgEquiv b (Stab.eqv l h : L →ₗ[Ol l] L) := by
  unfold mxB
  rw [dif_pos h]
  rfl

theorem eqv_apply {T : W →ₗ[Ql l] W} (h : Stab l L T) (x : L) : ((Stab.eqv l h x : L) : W) = T x := rfl

theorem latticeMatrix_comp (b : Module.Basis (Fin m) (Ol l) L) {T T' : W →ₗ[Ql l] W} (h : Stab l L T) (h' : Stab l L T') :
    mxB l b (T ∘ₗ T') = mxB l b T * mxB l b T' := by
  refine Units.ext ?_
  rw [Units.val_mul, latticeMatrix_val l b (stab_comp l h h'), latticeMatrix_val l b h, latticeMatrix_val l b h', ← map_mul]
  congr 1

theorem latticeMatrix_id (b : Module.Basis (Fin m) (Ol l) L) : mxB l b LinearMap.id = 1 := by
  refine Units.ext ?_
  rw [latticeMatrix_val l b (stab_id l), Units.val_one, ← map_one (LinearMap.toMatrixAlgEquiv b)]
  congr 1

theorem apply_basis_eq_sum_latticeMatrix (b : Module.Basis (Fin m) (Ol l) L) {T : W →ₗ[Ql l] W} (h : Stab l L T) (i : Fin m) :
    T (b i : W) = ∑ k, (((mxB l b T).val k i : Ol l) : Ql l) • (b k : W) := by
  rw [latticeMatrix_val l b h]
  have h2 := congrArg (Subtype.val) (b.sum_repr (Stab.eqv l h (b i)))
  rw [eqv_apply] at h2
  rw [← h2, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

def latE (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) : L ≃ₗ[Ol l] L' :=
  LinearEquiv.ofBijective
    (((e : W →ₗ[Ql l] W').restrictScalars (Ol l)).restrict fun v hv => (he v).2 hv)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun y =>
      ⟨⟨e.symm y, (he _).1 (by simp)⟩, Subtype.ext (by
        show e (e.symm y) = y
        simp)⟩⟩
theorem latticeEquiv_apply (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) (x : L) :
    ((latE l e he x : L') : W') = e x := rfl

theorem stab_conj (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) {T : W →ₗ[Ql l] W} {T' : W' →ₗ[Ql l] W'}
    (h : Stab l L T) (hT : ∀ v, T' (e v) = e (T v)) : Stab l L' T' := by
  have h1 : ∀ v, T' v = e (T (e.symm v)) := fun v => by rw [← hT]; simp
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩, fun v => ?_⟩
  · rw [h1, h1] at hxy
    exact e.symm.injective (h.1.1 (e.injective hxy))
  · obtain ⟨x, hx⟩ := h.1.2 (e.symm y)
    exact ⟨e x, by rw [hT, hx]; simp⟩
  · rw [h1, he, h.2]
    conv_rhs => rw [← e.apply_symm_apply v, he]

theorem repr_equiv (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L') (x : L) :
    b'.repr (b.equiv b' (Equiv.refl _) x) = b.repr x := by
  simp [Module.Basis.equiv]

theorem mat_transport (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L')
    (f : L →ₗ[Ol l] L) :
    LinearMap.toMatrixAlgEquiv b' (((b.equiv b' (Equiv.refl _)) : L →ₗ[Ol l] L') ∘ₗ f ∘ₗ
      (((b.equiv b' (Equiv.refl _)).symm : L' ≃ₗ[Ol l] L) : L' →ₗ[Ol l] L)) = LinearMap.toMatrixAlgEquiv b f := by
  ext i k
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply]
  have h : (b.equiv b' (Equiv.refl _)).symm (b' k) = b k := by
    rw [LinearEquiv.symm_apply_eq, Module.Basis.equiv_apply]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, repr_equiv]

theorem mat_units (b' : Module.Basis (Fin m) (Ol l) L') (g : L' ≃ₗ[Ol l] L') :
    ∃ X : GL (Fin m) (Ol l), X.val = LinearMap.toMatrixAlgEquiv b' (g : L' →ₗ[Ol l] L') ∧
      (X⁻¹).val = LinearMap.toMatrixAlgEquiv b' (g.symm : L' →ₗ[Ol l] L') := by
  refine ⟨⟨_, _, ?_, ?_⟩, rfl, rfl⟩
  · rw [← map_mul, ← map_one (LinearMap.toMatrixAlgEquiv b')]
    congr 1
    exact LinearMap.ext fun x => g.apply_symm_apply x
  · rw [← map_mul, ← map_one (LinearMap.toMatrixAlgEquiv b')]
    congr 1
    exact LinearMap.ext fun x => g.symm_apply_apply x
end DworkEigenspaceBasics

open DworkFibreRepresentation DworkEigenspaceBasics in
theorem latticeMatrixMultiplicativity_holds : T.LatticeMatrixMultiplicativity := by
  intro l _ W W' _ _ _ _ L L' m b b'
  refine ⟨fun T T' h h' => latticeMatrix_comp l b h h', latticeMatrix_id l b, fun T h i => apply_basis_eq_sum_latticeMatrix l b h i, fun e he => ?_⟩
  obtain ⟨X, hX, hX'⟩ := mat_units l b' ((b.equiv b' (Equiv.refl _)).symm.trans (latE l e he))
  refine ⟨X, fun T T' h hT => ?_⟩
  have h' := stab_conj l e he h hT
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hX, hX', latticeMatrix_val l b' h', latticeMatrix_val l b h, ← mat_transport l b b', ← map_mul,
    ← map_mul]
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨z, rfl⟩ := (latE l e he).surjective x
  generalize b.equiv b' (Equiv.refl _) = c
  have e1 : (c.symm ≪≫ₗ latE l e he).symm (latE l e he z) = c z := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, c.symm_apply_apply]
  change T' ((latE l e he z : L') : W') = ((latE l e he (c.symm (c (Stab.eqv l h (c.symm
    ((c.symm ≪≫ₗ latE l e he).symm (latE l e he z)))))) : L') : W')
  rw [e1, c.symm_apply_apply, c.symm_apply_apply, latticeEquiv_apply, latticeEquiv_apply, eqv_apply, hT]
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreLabels
open DworkFibreRepresentation

section H
variable {M : ℕ}

theorem prim (M : ℕ) : ∃ ζ : Qb, IsPrimitiveRoot ζ (M + 1) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot Qb (M + 1)

theorem H_ne {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (k) : ξ k ≠ 0 := fun e => by
  have := h.1 k
  rw [e, zero_pow (Nat.succ_ne_zero _)] at this
  exact zero_ne_one this

theorem H_one : (1 : Fin (M + 1) → Qb) ∈ DiagonalProductOneGroup M := ⟨fun _ => by simp, by simp⟩

theorem H_mul {ξ ξ' : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (h' : ξ' ∈ DiagonalProductOneGroup M) : ξ * ξ' ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [Pi.mul_apply, mul_pow, h.1, h'.1, one_mul], by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, h.2, h'.2, one_mul]⟩

theorem H_inv {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) : ξ⁻¹ ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [Pi.inv_apply, inv_pow, h.1, inv_one], by
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, h.2, inv_one]⟩

theorem H_comp {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (p : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (p k)) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => h.1 _, by rw [Equiv.prod_comp p ξ]; exact h.2⟩

abbrev T (M : ℕ) : Type := ↥(Polynomial.nthRootsFinset (M + 1) (1 : Qb))

theorem T_mem {z : Qb} : z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb) ↔ z ^ (M + 1) = 1 :=
  Polynomial.mem_nthRootsFinset (Nat.succ_pos _) _

theorem T_card (M : ℕ) : Nat.card (T M) = M + 1 := by
  obtain ⟨ζ, hζ⟩ := prim M
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hζ.card_nthRootsFinset]

def Heq (M : ℕ) : DiagonalProductOneGroup M ≃ (Fin M → T M) where
  toFun ξ := fun i => ⟨ξ.1 i.succ, T_mem.2 (ξ.2.1 _)⟩
  invFun η := ⟨Fin.cons (∏ i, (η i : Qb))⁻¹ (fun i => (η i : Qb)), by
    have h1 : ∀ i, (η i : Qb) ^ (M + 1) = 1 := fun i => T_mem.1 (η i).2
    have h2 : ∀ i, (η i : Qb) ≠ 0 := fun i e => by
      have := h1 i
      rw [e, zero_pow (Nat.succ_ne_zero _)] at this
      exact zero_ne_one this
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cons_zero, inv_pow, ← Finset.prod_pow, h1, Finset.prod_const_one, inv_one]
      · simpa using h1 i
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => h2 i)⟩
  left_inv ξ := by
    refine Subtype.ext (funext fun k => ?_)
    refine Fin.cases ?_ (fun i => ?_) k
    · have h := ξ.2.2
      rw [Fin.prod_univ_succ] at h
      simp only [Fin.cons_zero]
      exact (eq_inv_of_mul_eq_one_left h).symm
    · simp
  right_inv η := by
    funext i
    exact Subtype.ext (by simp)

instance finite_diagonal_symmetry_group (M : ℕ) : Finite (DiagonalProductOneGroup M) := Finite.of_equiv _ (Heq M).symm

theorem diagonalProductOneGroup_finite (M : ℕ) : (DiagonalProductOneGroup M).Finite := Set.toFinite _

theorem H_card (M : ℕ) : Nat.card (DiagonalProductOneGroup M) = (M + 1) ^ M := by
  rw [Nat.card_congr (Heq M), Nat.card_fun, T_card, Nat.card_eq_fintype_card, Fintype.card_fin]

def DiagonalProductOneFinset (M : ℕ) : Finset (Fin (M + 1) → Qb) := (diagonalProductOneGroup_finite M).toFinset

theorem mem_HF {ξ : Fin (M + 1) → Qb} : ξ ∈ DiagonalProductOneFinset M ↔ ξ ∈ DiagonalProductOneGroup M := Set.Finite.mem_toFinset _

theorem HF_card (M : ℕ) : (DiagonalProductOneFinset M).card = Nat.card (DiagonalProductOneGroup M) := by
  rw [Nat.card_eq_card_finite_toFinset (diagonalProductOneGroup_finite M)]; rfl

theorem sum_mulL {X : Type*} [AddCommMonoid X] {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalProductOneGroup M)
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalProductOneFinset M, f (ξ0 * ξ) = ∑ ξ ∈ DiagonalProductOneFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ => ξ0 * ξ) (fun ξ => ξ0⁻¹ * ξ) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_mul h0 (mem_HF.1 h))
  · exact fun ξ h => mem_HF.2 (H_mul (H_inv h0) (mem_HF.1 h))
  · intro ξ _
    funext k
    simp [H_ne h0 k]
  · intro ξ _
    funext k
    simp [H_ne h0 k]
  · exact fun _ _ => rfl

theorem sum_diagonalProductOneFinset_comp_perm {X : Type*} [AddCommMonoid X] (p : Equiv.Perm (Fin (M + 1)))
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalProductOneFinset M, f (fun k => ξ (p k)) = ∑ ξ ∈ DiagonalProductOneFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ k => ξ (p k)) (fun ξ k => ξ (p.symm k)) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_comp (mem_HF.1 h) p)
  · exact fun ξ h => mem_HF.2 (H_comp (mem_HF.1 h) p.symm)
  · intro ξ _
    funext k
    simp
  · intro ξ _
    funext k
    simp
  · exact fun _ _ => rfl
end H

section chv
variable (l : ℕ) [Fact l.Prime] {M : ℕ} (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ)

theorem diagonalCharacter_mul₂ (ξ ξ' : Fin (M + 1) → Qb) : diagonalCharacterValue l j a (ξ * ξ') = diagonalCharacterValue l j a ξ * diagonalCharacterValue l j a ξ' := by
  simp only [diagonalCharacterValue, Pi.mul_apply, map_mul, mul_pow, Finset.prod_mul_distrib]

theorem diagonalCharacter_ne_zero {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) : diagonalCharacterValue l j a ξ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ((map_ne_zero j).2 (H_ne h k))

theorem diagonalCharacter_comp_perm (p : Equiv.Perm (Fin (M + 1))) (ξ : Fin (M + 1) → Qb) :
    diagonalCharacterValue l j (fun k => a (p k)) (fun k => ξ (p k)) = diagonalCharacterValue l j a ξ :=
  Equiv.prod_comp p (fun k => j (ξ k) ^ a k)

theorem mem_integers_of_pow_succ_eq_one {x : Ql l} {N : ℕ} (h : x ^ (N + 1) = 1) : x ∈ Ol l := by
  rcases (Ol l).mem_or_inv_mem x with h1 | h1
  · exact h1
  · have hx : x ≠ 0 := fun e => by
      rw [e, zero_pow (Nat.succ_ne_zero _)] at h
      exact zero_ne_one h
    have : x = x⁻¹ ^ N := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', h]
    rw [this]
    exact pow_mem h1 _

theorem diagonalCharacter_mem_integers {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) : diagonalCharacterValue l j a ξ ∈ Ol l :=
  prod_mem fun k _ => pow_mem (mem_integers_of_pow_succ_eq_one l (N := M) (by rw [← map_pow, h.1, map_one])) _

theorem inv_card_diagonalGroup_mem_integers (hl : ¬ l ∣ M + 1) : ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ ∈ Ol l := by
  have h1 : ‖((M + 1 : ℕ) : Ql l)‖ = 1 := by
    have : ((M + 1 : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) ((M + 1 : ℕ) : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl)
  have h2 : ‖(((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ql l))⁻¹‖ = 1 := by
    rw [H_card, norm_inv, Nat.cast_pow, norm_pow, h1, one_pow, inv_one]
  have h3 : (Valued.v : Valuation (Ql l) NNReal) (((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ql l))⁻¹ = 1 := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.coe_injective (by simpa using h2)
  exact (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h3)
end chv

section ops
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem comp_sum' {ι : Type*} (s : Finset ι) (g : W →ₗ[Ql l] W) (f : ι → (W →ₗ[Ql l] W)) :
    g ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, g ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_comp' {ι : Type*} (s : Finset ι) (g : W →ₗ[Ql l] W) (f : ι → (W →ₗ[Ql l] W)) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x
  simp [LinearMap.sum_apply]

variable {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ)

theorem characterAverage_eq_smul_sum (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) :
    CharacterProjector l j a D = ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalProductOneFinset M, diagonalCharacterValue l j a ξ • D ξ := by
  unfold CharacterProjector
  rw [finsum_mem_eq_finite_toFinset_sum _ (diagonalProductOneGroup_finite M)]
  rfl

variable (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ ξ' ∈ DiagonalProductOneGroup M, D (ξ * ξ') = D ξ ∘ₗ D ξ')
include hD

theorem operator_comp_projector {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalProductOneGroup M) :
    D ξ0 ∘ₗ CharacterProjector l j a D = (diagonalCharacterValue l j a ξ0)⁻¹ • CharacterProjector l j a D := by
  rw [characterAverage_eq_smul_sum, LinearMap.comp_smul, smul_comm, comp_sum']
  congr 1
  rw [← sum_mulL h0 (fun ξ => diagonalCharacterValue l j a ξ • D ξ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.comp_smul, ← hD ξ0 h0 ξ (mem_HF.1 hξ), diagonalCharacter_mul₂, smul_smul,
    inv_mul_cancel_left₀ (diagonalCharacter_ne_zero l j a h0)]

theorem projector_comp_operator {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalProductOneGroup M) :
    CharacterProjector l j a D ∘ₗ D ξ0 = (diagonalCharacterValue l j a ξ0)⁻¹ • CharacterProjector l j a D := by
  rw [← operator_comp_projector j a hD h0, characterAverage_eq_smul_sum, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp',
    comp_sum']
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← hD _ (mem_HF.1 hξ) _ h0, ← hD _ h0 _ (mem_HF.1 hξ),
    mul_comm]

theorem projector_idempotent : CharacterProjector l j a D ∘ₗ CharacterProjector l j a D = CharacterProjector l j a D := by
  have h1 : ∀ ξ ∈ DiagonalProductOneFinset M, (diagonalCharacterValue l j a ξ • D ξ) ∘ₗ CharacterProjector l j a D = CharacterProjector l j a D := fun ξ hξ => by
    rw [LinearMap.smul_comp, operator_comp_projector j a hD (mem_HF.1 hξ), smul_smul, mul_inv_cancel₀ (diagonalCharacter_ne_zero l j a (mem_HF.1 hξ)),
      one_smul]
  have hc : (Nat.card (DiagonalProductOneGroup M) : Ql l) ≠ 0 := by
    rw [H_card]
    exact_mod_cast pow_ne_zero _ (Nat.succ_ne_zero _)
  conv_lhs => enter [1]; rw [characterAverage_eq_smul_sum]
  rw [LinearMap.smul_comp, sum_comp', Finset.sum_congr rfl h1, Finset.sum_const, HF_card,
    ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem E_orth (a' : Fin (M + 1) → ℕ) {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalProductOneGroup M)
    (hne : diagonalCharacterValue l j a' ξ0 ≠ diagonalCharacterValue l j a ξ0) : CharacterProjector l j a' D ∘ₗ CharacterProjector l j a D = 0 := by
  have h1 := congrArg (fun T => T ∘ₗ CharacterProjector l j a D) (projector_comp_operator j a' hD h0)
  simp only [LinearMap.smul_comp, LinearMap.comp_assoc, operator_comp_projector j a hD h0, LinearMap.comp_smul] at h1
  have h2 : ((diagonalCharacterValue l j a ξ0)⁻¹ - (diagonalCharacterValue l j a' ξ0)⁻¹) • (CharacterProjector l j a' D ∘ₗ CharacterProjector l j a D) = 0 := by
    rw [sub_smul, h1, sub_self]
  refine (smul_eq_zero.1 h2).resolve_left fun e => hne ?_
  exact (inv_injective (sub_eq_zero.1 e)).symm
end ops

end DworkFibreLabels
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkRationalTraces
open DworkFibreRepresentation

section lin5
variable {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] [FiniteDimensional ℚ_[l] H]
  {Γ : Type} [TopologicalSpace Γ]

theorem func_expand (c : (Ql l ⊗[ℚ_[l]] H) →ₗ[Ql l] Ql l) (q : Ql l) (x : H) :
    c (q ⊗ₜ[ℚ_[l]] x) = q * ∑ s, algebraMap ℚ_[l] (Ql l) ((Module.finBasis ℚ_[l] H).coord s x) *
      c ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] H) s) := by
  have e1 : q ⊗ₜ[ℚ_[l]] x = q • ((1 : Ql l) ⊗ₜ[ℚ_[l]] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e1, map_smul, smul_eq_mul]
  congr 1
  conv_lhs => rw [← (Module.finBasis ℚ_[l] H).sum_repr x]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul (Ql l), map_smul, smul_eq_mul]
  rfl

theorem cont_func (S : Set Γ) (ρ : Γ → Module.End ℚ_[l] H)
    (hc : ∀ x (u : Module.Dual ℚ_[l] H), ContinuousOn (fun g => algebraMap ℚ_[l] (Ql l) (u (ρ g x))) S)
    (c : (Ql l ⊗[ℚ_[l]] H) →ₗ[Ql l] Ql l) (w : Ql l ⊗[ℚ_[l]] H) :
    ContinuousOn (fun g => c ((ρ g).baseChange (Ql l) w)) S := by
  induction w using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add x y hx hy =>
    refine (hx.add hy).congr fun g _ => ?_
    simp only [map_add, Pi.add_apply]
  | tmul q h =>
    have e : ∀ g, c ((ρ g).baseChange (Ql l) (q ⊗ₜ[ℚ_[l]] h)) = q * ∑ s, algebraMap ℚ_[l] (Ql l)
        ((Module.finBasis ℚ_[l] H).coord s (ρ g h)) * c ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] H) s) := fun g => by
      rw [LinearMap.baseChange_tmul, func_expand c]
    refine ContinuousOn.congr ?_ fun g _ => e g
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun s _ => ?_)
    exact (hc h _).mul continuousOn_const
end lin5

theorem latticeMatrixContinuity_holds₂ : T.LatticeMatrixContinuity := by
  intro l _ H _ _ _ Γ _ S ρ L m b hb hst hc
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination (Ql l) (fun i => (b i : Ql l ⊗[ℚ_[l]] H)))
    (LinearMap.ker_eq_bot.2 hb.fintypeLinearCombination_injective)
  have hcoord : ∀ (v : Fin m → Ql l) k, g (∑ i, v i • (b i : Ql l ⊗[ℚ_[l]] H)) k = v k := by
    intro v k
    have := LinearMap.congr_fun hg v
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply] at this
    rw [this]
  refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun i => ?_
  refine (cont_func S ρ hc ((LinearMap.proj k).comp g) (b i : Ql l ⊗[ℚ_[l]] H)).congr fun x hx => ?_
  have := DworkEigenspaceBasics.apply_basis_eq_sum_latticeMatrix l b (hst x hx) i
  simp only [Matrix.map_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact ((congrArg (fun w => g w k) this).trans
    (hcoord (fun k => (((mxB l b ((ρ x).baseChange (Ql l))).val k i : Ol l) : Ql l)) k)).symm

section tr
variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem aeval_restrict (L : Submodule (Ol l) W) (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L)
    (q : Polynomial (Ol l)) (v : L) :
    ((Polynomial.aeval (R := Ol l) (((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L) q v : L) : W) =
      Polynomial.aeval T (q.map (algebraMap (Ol l) (Ql l))) (v : W) := by
  induction q using Polynomial.induction_on' generalizing v with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    have hp : ∀ (n : ℕ) (v : L), (((((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L) ^ n) v : W) = (T ^ n) (v : W) := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [Submodule.coe_smul, hp]
    rfl

theorem eig_mem (L : Submodule (Ol l) W) (fg : L.FG) (span : Submodule.span (Ql l) (L : Set W) = ⊤)
    (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L) {μ : Ql l} {w : W} (h : Module.End.HasEigenvector T μ w) :
    μ ∈ Ol l := by
  have : Module.Finite (Ol l) L := Module.Finite.iff_fg.2 fg
  obtain ⟨p, hm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero (Ol l)
    (((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L)
  have h0 : Polynomial.aeval T (p.map (algebraMap (Ol l) (Ql l))) = 0 := by
    refine LinearMap.ext_on_range (v := fun v : L => (v : W)) ?_ ?_
    · simpa using span
    · intro v
      rw [← aeval_restrict L T hT, hp]
      simp
  have h1 := Module.End.aeval_apply_of_hasEigenvector h (p := p.map (algebraMap (Ol l) (Ql l)))
  rw [h0, LinearMap.zero_apply] at h1
  have h2 : (p.map (algebraMap (Ol l) (Ql l))).eval μ = 0 := by
    rcases smul_eq_zero.1 h1.symm with e | e
    · exact e
    · exact absurd e h.2
  have h3 : IsIntegral (Ol l) μ := ⟨p, hm, by rwa [Polynomial.eval_map] at h2⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hy]
  exact y.2

theorem trace_mem [FiniteDimensional (Ql l) W] (L : Submodule (Ol l) W) (fg : L.FG)
    (span : Submodule.span (Ql l) (L : Set W) = ⊤) (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L) :
    LinearMap.trace (Ql l) W T ∈ Ol l := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine multiset_sum_mem _ fun μ hμ => ?_
  have h1 : Module.End.HasEigenvalue T μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).2 (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨w, hw⟩ := h1.exists_hasEigenvector
  exact eig_mem L fg span T hT hw
end tr
end DworkRationalTraces
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkRationalTraces
open DworkFibreRepresentation IsLocalRing

section res
variable (l : ℕ) [Fact l.Prime]

theorem mem_integers_iff_norm_le_one₁₅ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem res_l : residue (Ol l) (l : Ol l) = 0 := by
  refine (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 fun hu => ?_)
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : (l : Ql l) * (y : Ql l) = 1 := by
    have := congrArg (Subtype.val) hy
    simpa using this
  have h2 : ‖(l : Ql l)‖ < 1 := by
    have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans_lt ?_
    exact Padic.norm_p_lt_one
  have h3 : ‖(y : Ql l)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₅ l _).1 y.2
  have h4 : ‖(l : Ql l)‖ * ‖(y : Ql l)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg (l : Ql l), norm_nonneg (y : Ql l)]

instance charP_kl : CharP (kl l) l :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue (Ol l)) l]; exact res_l l)

instance expChar_kl : ExpChar (kl l) l := ExpChar.prime Fact.out

def Fr (f : ℕ) : Subring (Ol l) :=
  RingHom.eqLocus ((iterateFrobenius (kl l) l f).comp (residue (Ol l))) (residue (Ol l))

variable {l} {f : ℕ}

theorem mem_Fr {x : Ol l} : x ∈ Fr l f ↔ residue (Ol l) x ^ (l ^ f) = residue (Ol l) x := by
  change (iterateFrobenius (kl l) l f) (residue (Ol l) x) = _ ↔ _
  rw [iterateFrobenius_def]

theorem Fr_of_res {x : Ol l} {n : ℕ} (h : residue (Ol l) x = n) : x ∈ Fr l f := by
  rw [mem_Fr, h, ← iterateFrobenius_def, map_natCast]

theorem Fr_inv {x y : Ol l} (hx : x ∈ Fr l f) (h : x * y = 1) : y ∈ Fr l f := by
  rw [mem_Fr] at hx ⊢
  have h1 : residue (Ol l) x * residue (Ol l) y = 1 := by rw [← map_mul, h, map_one]
  have h2 : residue (Ol l) x ≠ 0 := fun e => by
    rw [e, zero_mul] at h1
    exact zero_ne_one h1
  have h3 : residue (Ol l) x * residue (Ol l) y ^ (l ^ f) = residue (Ol l) x * residue (Ol l) y := by
    conv_lhs => rw [← hx]
    rw [← mul_pow, h1, one_pow]
  exact mul_left_cancel₀ h2 h3

theorem Fr_root {N : ℕ} (hf : l ^ f ≡ 1 [MOD N + 1]) {x : Ol l} (h : x ^ (N + 1) = 1) : x ∈ Fr l f := by
  have hl : 1 ≤ l ^ f := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hl).1 hf.symm
  have e : l ^ f = (N + 1) * q + 1 := by omega
  rw [mem_Fr, ← map_pow, e, pow_succ, pow_mul, h, one_pow, one_mul]

theorem Fr_padic (τ : ℚ_[l]) (h : algebraMap ℚ_[l] (Ql l) τ ∈ Ol l) :
    (⟨_, h⟩ : Ol l) ∈ Fr l f := by
  have hn : ‖τ‖ ≤ 1 := by
    have := (mem_integers_iff_norm_le_one₁₅ l _).1 h
    rwa [show ‖algebraMap ℚ_[l] (Ql l) τ‖ = ‖τ‖ from PadicAlgCl.norm_extends l _] at this
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[l], (t : ℚ_[l]) = τ := ⟨⟨τ, hn⟩, rfl⟩
  have hm := PadicInt.sub_zmodRepr_mem t
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  have e0 : t = (PadicInt.zmodRepr t : ℕ) + (l : ℤ_[l]) * y := by linear_combination hy
  have e0' : τ = ((PadicInt.zmodRepr t : ℕ) : ℚ_[l]) + (l : ℚ_[l]) * (y : ℚ_[l]) := by
    rw [← ht]
    conv_lhs => rw [e0]
    simp
  have hyO : algebraMap ℚ_[l] (Ql l) (y : ℚ_[l]) ∈ Ol l := by
    refine (mem_integers_iff_norm_le_one₁₅ l _).2 ?_
    rw [show ‖algebraMap ℚ_[l] (Ql l) (y : ℚ_[l])‖ = ‖(y : ℚ_[l])‖ from PadicAlgCl.norm_extends l _]
    exact y.2
  have e1 : (⟨_, h⟩ : Ol l) = ((PadicInt.zmodRepr t : ℕ) : Ol l) + (l : Ol l) * ⟨_, hyO⟩ := by
    refine Subtype.ext ?_
    change algebraMap ℚ_[l] (Ql l) τ = _
    conv_lhs => rw [e0']
    simp
  refine Fr_of_res (n := PadicInt.zmodRepr t) ?_
  rw [e1, map_add, map_mul, res_l, zero_mul, add_zero, map_natCast]
end res
end DworkRationalTraces
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open DworkFibreRepresentation
def PullbackPreservesLattice : Prop := ∀ (l : ℕ) [Fact l.Prime],
  (∀ (X : Scheme.{0}) (r : ℕ), pb l (𝟙 X) r = LinearMap.id) ∧
  (∀ {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ), pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r) ∧
  ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (v : V l Y r), v ∈ Lat l Y r → pb l f r v ∈ Lat l X r
def SubstitutionAutomorphismUnique : Prop := ∀ {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R)
  (p : Equiv.Perm (Fin (M + 1))) (α : X ⟶ X), IsClosedImmersion i → IsSub i ξ p α → sm i ξ p = α
def DworkCohomologySystem : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} (c τ : Qb) {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)),
  1 ≤ M → DworkFamily.Par (M + 1) n u → ¬ l ∣ M + 1 → c ≠ 0 → τ ^ (M + 1) ≠ c → Hyp M (dwF M c τ) i →
  UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) ∧ ∀ r,
    Sys l n u (Lat l X r) (fun ξ => pb l ((hAct i (RingHom.id Qb)).h ξ) r) (fun b => pb l ((hAct i (RingHom.id Qb)).p b) r)
def SmoothDworkFibreRank (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∀ c τ : Qb, c ≠ 0 → τ ^ (M + 1) ≠ c →
    Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n ∧
    ∀ r, r ≠ M - 1 → Ech l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) r = 0
end T
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreRepresentation
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {M : ℕ}
  {X X' X'' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)}

def ScalesAndPermutesCoordinates (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (ψ : R' →+* R) (ξ : Fin (M + 1) → R)
    (p : Equiv.Perm (Fin (M + 1))) (α : X ⟶ X') : Prop :=
  α ≫ i' ≫ ProjSpace.π R' M = i ≫ ProjSpace.π R M ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ ∧
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
    g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i') (fun k => φ.hom (ξ k) * a (p k))

theorem ScalesAndPermutesCoordinates.of_eff {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α : X ⟶ X'} (h : Eff i i' ψ ξ α) :
    ScalesAndPermutesCoordinates i i' ψ ξ 1 α := h

theorem ScalesAndPermutesCoordinates.uniq [Mono i'] {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X'}
    (h : ScalesAndPermutesCoordinates i i' ψ ξ p α) (h' : ScalesAndPermutesCoordinates i i' ψ ξ p β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphism.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2 B g a φ h3 hφ.symm
  have c' := h'.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i') ≫ ProjSpace.π R' M = (g ≫ β ≫ i') ≫ ProjSpace.π R' M := by
    simp only [Category.assoc, h.1, h'.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i']
  simpa only [Category.assoc] using this

theorem ScalesAndPermutesCoordinates.comp {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X'}
    {ψ' : R'' →+* R'} {ξ' : Fin (M + 1) → R'} {p' : Equiv.Perm (Fin (M + 1))} {β : X' ⟶ X''}
    (h : ScalesAndPermutesCoordinates i i' ψ ξ p α) (h' : ScalesAndPermutesCoordinates i' i'' ψ' ξ' p' β) :
    ScalesAndPermutesCoordinates i i'' (ψ.comp ψ') (fun k => ξ (p' k) * ψ (ξ' k)) (p * p') (α ≫ β) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · simp only [Category.assoc]
    rw [h'.1, reassoc_of% h.1]
    simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · have c1 := h.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i' ≫ ProjSpace.π R' M = Spec.map (CommRingCat.ofHom ψ ≫ φ) := by
      rw [Category.assoc, h.1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp]
    have c2 := h'.2 B (g ≫ α) _ (CommRingCat.ofHom ψ ≫ φ) (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ (p' k) * ψ (ξ' k)) * a ((p * p') k)) =
        fun k => (CommRingCat.ofHom ψ ≫ φ).hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k))) := by
      funext k
      simp only [map_mul, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Equiv.Perm.coe_mul,
        Function.comp_apply]
      ring
    rw [this]
    simpa only [Category.assoc] using c2

theorem ScalesAndPermutesCoordinates.id' : ScalesAndPermutesCoordinates i i (RingHom.id R) (fun _ => 1) 1 (𝟙 X) := FermatDiagonalActionJacobiCount.Eff.id'

theorem specMap_ringHom_id₃ : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]

theorem isSub_iff {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} :
    IsSub i ξ p α ↔ IsIso α ∧ ScalesAndPermutesCoordinates i i (RingHom.id R) ξ p α := by
  unfold IsSub ScalesAndPermutesCoordinates
  rw [specMap_ringHom_id₃]
  simp

theorem substitutionMap_isSubstitution {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} (h : ∃ α, IsSub i ξ p α) :
    IsSub i ξ p (sm i ξ p) := by
  unfold sm
  rw [dif_pos h]
  exact h.choose_spec

theorem substitutionMap_unique [Mono i] {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X}
    (h : ScalesAndPermutesCoordinates i i (RingHom.id R) ξ p α) (hi : IsIso α) : sm i ξ p = α :=
  ScalesAndPermutesCoordinates.uniq (isSub_iff.1 (substitutionMap_isSubstitution ⟨α, isSub_iff.2 ⟨hi, h⟩⟩)).2 h

theorem eval_dworkForm_substitution {c τ : R} (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, (ξ k : R) = τ) (B : Type) [CommRing B] (φ : R →+* B)
    (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (ξ k) * a (p k)) (dwF M c τ) = φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  have hx' : ∀ k, φ (ξ k) ^ (M + 1) = 1 := fun k => by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx k]; simp
  have e1 : ∑ k, φ (if k = 0 then c else 1) * a (p k) ^ (M + 1) =
      ∑ k, φ (if k = 0 then c else 1) * a k ^ (M + 1) := by
    rw [← Equiv.sum_comp p (fun k => φ (if k = 0 then c else 1) * a k ^ (M + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : p k = 0 ↔ k = 0 := ⟨fun h => p.injective (h.trans h0.symm), fun h => h ▸ h0⟩
    simp only [this]
  have e2 : ∏ k, a (p k) = ∏ k, a k := Equiv.prod_comp p a
  have e3 : φ τ * ∏ k, φ (ξ k) = φ τ := by
    rw [← map_prod, ← map_mul, ht]
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', mul_pow, hx', one_mul,
    Finset.prod_mul_distrib, map_one, Units.val_one]
  rw [e1, e2, ← mul_assoc, mul_assoc (φ _) (φ τ), e3]

section Q
variable {c τ : Qb} {X₁ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem substitutionMap_isSubstitution_dwork (h : Hyp M (dwF M c τ) i₁) (ξ : Fin (M + 1) → Qb) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, ξ k = τ) : IsSub i₁ ξ p (sm i₁ ξ p) := by
  have hne : ∀ k, ξ k ≠ 0 := fun k e => by
    have := hx k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  obtain ⟨α, h1, h2, h3⟩ := aut Qb M _ X₁ i₁ (fun k => Units.mk0 (ξ k) (hne k)) p 1 h
    (fun B _ φ a => eval_dworkForm_substitution _ p h0 (fun k => Units.ext (by simpa using hx k)) (by simpa using ht) B φ a)
  exact substitutionMap_isSubstitution ⟨α, h1, h2, fun B g a φ c e => by simpa using h3 B g a φ c e⟩

end Q

section gal
variable (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb)

theorem fix_k0 {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    (g : Qb →+* Qb).comp (fe (M := M) n u c τ) = fe (M := M) n u c τ := by
  ext x
  exact mem_Gal.1 hg _ x.2
end gal
end DworkFibreRepresentation
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open DworkFibreRepresentation
def CoefficientActionOnFibre : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb), DworkFamily.Par (M + 1) n u →
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) (fun _ => 1) 1 (gm hM n u c τ g)) ∧
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ g' ∈ Gal (k0 (M := M) n u c τ),
    gm hM n u c τ (g * g') = gm hM n u c τ g ≫ gm hM n u c τ g') ∧
  gm hM n u c τ 1 = 𝟙 _ ∧
  ∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ s, DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s → ∀ r, Nrm l n u
    (fun ξ => pb l ((fA hM n u c τ).h ξ) r) (fun b => pb l ((fA hM n u c τ).p b) r) s (pb l (gm hM n u c τ g) r)
def FirstCoordinateScalings : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c : Qb), DworkFamily.Par (M + 1) n u → ∀ r,
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u (fun ξ => pb l ((fA hM n u c 0).h ξ) r) (fun b => pb l ((fA hM n u c 0).p b) r) 1
    (pb l ((fA hM n u c 0).d z) r)) ∧
  pb l ((fA hM n u c 0).d 1) r = LinearMap.id ∧
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 →
    pb l ((fA hM n u c 0).d (z * z')) r = pb l ((fA hM n u c 0).d z) r ∘ₗ pb l ((fA hM n u c 0).d z') r) ∧
  ∀ g ∈ Gal (k0 (M := M) n u c 0), ∀ z : Qb, z ^ (M + 1) = 1 →
    pb l (gm hM n u c 0 g) r ∘ₗ pb l ((fA hM n u c 0).d z) r = pb l ((fA hM n u c 0).d (g z)) r ∘ₗ pb l (gm hM n u c 0 g) r
def DworkFibreRescalingIso : Prop := ∀ {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ lam : Qb), DworkFamily.Par (M + 1) n u → c ≠ 0 → lam ≠ 0 →
  ∃ e : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u (c * lam ^ (M + 1)) (τ * lam), IsIso e ∧
    (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).h ξ = (fA hM n u c τ).h ξ ≫ e) ∧
    (∀ b, IsUnit b → e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).p b = (fA hM n u c τ).p b ≫ e) ∧
    (∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) → g lam = lam →
      gm hM n u c τ g ≫ e = e ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g) ∧
    (τ = 0 → ∀ z : Qb, z ^ (M + 1) = 1 →
      e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d z = (fA hM n u c τ).d z ≫ e) ∧
    (τ = 0 → ∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) →
      gm hM n u c τ g ≫ e =
        e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d (lam / g lam) ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g)
def DworkSmoothModel : Prop := ∀ {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (k : Fld) [FiniteDimensional ℚ k] (c τ : Qb) (P : Ideal Zb)
  (cb τb : Zb ⧸ P), DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb →
  ∃ (w : HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (X' : Scheme.{0})
    (i' : X' ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w)
    (e : UnitarySimilitudeShimura.bc (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ⟶ geometricDworkFibre hM n u c τ),
    v.P = P ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = c ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = τ ∧ Hyp M (dwF M c' τ') i' ∧
    IsUnit c' ∧ IsUnit (τ' ^ (M + 1) - c') ∧ IsUnit ((M + 1 : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) ∧
    UnitarySimilitudeShimura.SP (M - 1) (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) ∧ IsIso e ∧
    (∀ g ∈ Gal k, UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb) ≫ e = e ≫ gm hM n u c τ g) ∧
    ∀ (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (α : X' ⟶ X') (hα : α ≫ i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M = i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M),
      ScalesAndPermutesCoordinates i' i' (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) 1 α →
      (∀ k, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) ^ (M + 1) = 1) → τ * ∏ k, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = τ →
      UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα ≫ e = e ≫ sm (iq hM n u c τ) (fun k => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k)) 1
def SymmetrySystemTransport : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W W' : Type} [AddCommGroup W] [Module (Ql l) W]
  [AddCommGroup W'] [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'}
  {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  {D' : (Fin (M + 1) → Qb) → (W' →ₗ[Ql l] W')} {P' : ZMod (M + 1) → (W' →ₗ[Ql l] W')} (j : Qb →+* Ql l) (e : W ≃ₗ[Ql l] W'),
  (∀ v, e v ∈ L' ↔ v ∈ L) → (∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, D' ξ (e v) = e (D ξ v)) →
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, P' b (e v) = e (P b v)) →
  (∀ v, e v ∈ SymmetrisedEigenspace l j n u D' P' ↔ v ∈ SymmetrisedEigenspace l j n u D P) ∧ (∀ v, e v ∈ SymmetrisedEigenlattice l j n u L' D' P' ↔ v ∈ SymmetrisedEigenlattice l j n u L D P)
def DworkCohomologySystemOverField : Prop := ∀ (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {M n u : ℕ} (θ : Qb →+* K) (c τ : K) {X : Scheme.{0}}
  (i : X ⟶ Proj (HomogeneousGrading₂ K M)), 1 ≤ M → DworkFamily.Par (M + 1) n u → ¬ l ∣ M + 1 → Hyp M (dwF M c τ) i →
  ∀ r, Module.Finite ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r) → FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H X r) →
    Sys l n u (Lat l X r) (fun ξ => pb l ((hAct i θ).h ξ) r) (fun b => pb l ((hAct i θ).p b) r)
end T
end DworkFamily.G
end
end
