import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Module Function Matrix TensorProduct ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.FourPuncturedLine.A
section
variable {l : ℕ} [Fact l.Prime] {G Z R : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] [CommRing R] [Algebra ℚ_[l] R] (C : Cy l G Z) (ac : G → R →ₐ[ℚ_[l]] R) (φ : R →ₐ[ℚ_[l]] R) (χ : G → ℚ_[l])
def CharacterPeriods : Set R := {t | (∀ σ ∈ C.H, ac σ t = χ σ • t) ∧ φ t = l ^ 2 • t}
def IsBoundedLogarithmOnCover (lg : Z →ₗ[ℚ_[l]] R) (ε : ℤˣ) (s : R) (u : ℚ_[l]) : Prop := s * s = algebraMap _ _ u ∧ φ s = s ∧ (∀ z, φ (lg z) = (ε * l : ℤ) • lg z) ∧ (∀ σ ∈ (C.H : Set G) ∪ C.I, ac σ s = s ∧ ∀ z, lg (C.t σ z) = ac σ (lg z)) ∧
  (∀ t ∈ CharacterPeriods C ac φ χ, t ≠ 0 → ∀ t' ∈ CharacterPeriods C ac φ χ, ∃ a b : ℚ_[l], t' = a • t + b • s * t) ∧ ∀ (M : Type) [AddCommGroup M] [Module ℚ_[l] M] (g : G → End ℚ_[l] M) n (e : Basis (Fin n) ℚ_[l] M), (∀ σ ∈ C.H, Bijective (g σ)) →
    (∀ m (w : Fin m → M →ₗ[ℚ_[l]] R), (∀ i x, φ (w i x) = (ε * l : ℤ) • w i x ∧ ∀ σ ∈ C.H, w i (g σ x) = ac σ (w i x)) → LinearIndependent ℚ_[l] w → m ≤ 2 * n) ∧
    (C.AttainsHomBound g → ∃ j : Fin n → M →ₗ[ℚ_[l]] Z, (∀ i, j i ∈ C.EquivariantMaps₂ g) ∧ (Matrix.of fun i k => lg (j i (e k))).det ≠ 0)
variable {S : Type} [CommRing S] [Algebra ℚ_[l] S] (W : Matrix (Fin 2) (Fin 2) (S ⊗[ℚ_[l]] R))
def MatrixIntertwiningCondition (f : R →ₐ[ℚ_[l]] R) (r a : Matrix (Fin 2) (Fin 2) S) : Prop := W * r.map (algebraMap _ _) = a.map (algebraMap _ _) * W.map (Algebra.TensorProduct.map (.id ℚ_[l] _) f)
variable {w : ℕ} {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l])) {L : IntermediateField ℚ_[l] (PadicAlgCl l)} (η : (Fin 2 → L) →ₗ[ℚ_[l]] Fin w → ℚ_[l]) (β : Basis (Fin 2) ℂ_[l] (pl a))
def HasPlaneMatrix (B : End ℚ_[l] (Fin w → ℚ_[l])) (r : Matrix (Fin 2) (Fin 2) L) : Prop := (∀ v, B (η v) = η (r *ᵥ v)) ∧ ActsOnPlaneAs a B (toLin β β (r.map (algebraMap _ _)))
def Fr : Prop := FiniteDimensional ℚ_[l] L ∧ Injective η ∧ η.range = (a 1).range ∧ (∀ u : ℤ_[l]ˣ, IsSquare (algebraMap ℚ_[l] L u.1) → IsSquare u) ∧ (∀ B, (∀ e, Commute B (a e)) → ∃ r, HasPlaneMatrix a η β B r) ∧
  ∀ c : L, ∃ B ∈ Submodule.span ℚ_[l] (Set.range a), HasPlaneMatrix a η β B (c • 1)
end
def CoverAuxiliaryStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (w m : ℕ) (E : Subfield ℂ_[l]) (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l])) (θ : ℂ_[l]), l ≠ 2 → HasRankTwoOverNumberField a → IsPrimitiveRoot θ (l ^ (m + 1)) → E = Subfield.closure {θ + θ⁻¹} → ∃ L η β, Fr (L := L) a η β
def ForAllPlanesWithPeriods (T : ∀ (l : ℕ) [Fact l.Prime] (G Z R : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] [CommRing R] [Algebra ℚ_[l] R] (_ : Cy l G Z) (_ : G → R →ₐ[ℚ_[l]] R) (_ : R →ₐ[ℚ_[l]] R) (L : IntermediateField ℚ_[l] (PadicAlgCl l)),
    (G → Matrix (Fin 2) (Fin 2) L) → Set R → Prop) : Prop :=
  ForallWeightedModuleData fun l _ _ G Z _ _ _ C g _ a _ _ => ∀ (R : Type) [CommRing R] [Algebra ℚ_[l] R] ac φ χ lg ε s (u : ℤ_[l]ˣ) L η β r, IsBoundedLogarithmOnCover C ac φ χ lg ε s u.1 → ¬ IsSquare u → Fr (L := L) a η β →
    (∀ σ ∈ (C.H : Set G) ∪ C.I, HasPlaneMatrix a η β (g σ) (r σ)) → (∀ σ ∈ C.H, (r σ).det = algebraMap _ _ (χ σ)) → T l G Z R C ac φ L r (CharacterPeriods C ac φ χ)
def DeterminantStatement₃ : Prop := ForAllPlanesWithPeriods fun l _ _ _ R _ _ _ _ _ C ac _ L r T => ∃ W : Matrix (Fin 2) (Fin 2) (L ⊗[ℚ_[l]] R), (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) (r σ) 1) ∧ ∃ t ∈ T, t ≠ 0 ∧ ∃ c : (L ⊗[ℚ_[l]] R)ˣ, W.det = c.1 * 1 ⊗ₜ t
def InertiaOnPeriods : Prop := ForAllPlanesWithPeriods fun l _ G _ R _ _ _ _ _ C ac φ _ r T => ∃ (W : Matrix (Fin 2) (Fin 2) (PadicAlgCl l ⊗[ℚ_[l]] R)) (b : G → _), (∀ t ∈ T, t ≠ 0 → W.det ∣ 1 ⊗ₜ t) ∧ (∃ c ≠ (0 : PadicAlgCl l), W.map (Algebra.TensorProduct.map (.id ℚ_[l] _) φ) = c • W) ∧
  (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) ((r σ).map (↑)) 1) ∧
  (∀ σ ∈ C.I, MatrixIntertwiningCondition W (ac σ) ((r σ).map (↑)) (b σ)) ∧ ∀ v ≠ 0, ∃ σ ∈ C.I, ∀ c : PadicAlgCl l, b σ *ᵥ v ≠ c • v
end ProPGrothendieck.GrothendieckReductions
