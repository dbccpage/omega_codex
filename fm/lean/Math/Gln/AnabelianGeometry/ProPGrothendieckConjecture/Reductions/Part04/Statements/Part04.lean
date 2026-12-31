import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.R
open Module Function Matrix TensorProduct Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.FourPuncturedLine ProPGrothendieck.FourPuncturedLine.K
open ProPGrothendieck.AbsoluteGenusZero.N (Cy ConstantPreservingAutomorphisms CarriesFunctionTo)
open scoped commutatorElement
def SatisfiesCoverEquations {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (l m : ℕ) (x ζ : Ω) (u y : F) (d : RingAut F) : Prop := adjoin Ω {u, y} = ⊤ ∧ Transcendental Ω u ∧ IsPrimitiveRoot ζ (l ^ (m + 1)) ∧
  (∀ c, d (algebraMap Ω F c) = algebraMap Ω F c) ∧ d u = u ∧ d y = ζ • y ∧ ∃ e : Fin 3 → ℕ, (∀ i, e i ≡ 1 [MOD l ^ m]) ∧ y ^ l ^ (m + 1) = u ^ e 0 * (u - 1) ^ e 1 * (u - algebraMap _ _ x) ^ e 2
def TwoTails : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : ℚ_[l]), l = 3 → x ≠ 0 → ‖x‖ < 1 → ∀ᶠ m in Filter.atTop, ∀ (F : Type) [Field F] [Algebra (PadicAlgCl l) F] ζ (u y : F) d (P : F → ValuationSubring F → Prop),
  SatisfiesCoverEquations l m (algebraMap _ (PadicAlgCl l) x) ζ u y d → (∀ r U, P r U ↔ ∀ c : PadicAlgCl l, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) →
    ∃ (σ : Fin 2 → Gp l) (c : Fin 2 → ℕ), (∀ k, σ k (ζ + ζ⁻¹) = ζ + ζ⁻¹ ∧ ∀ e, ‖e‖ ≤ 1 → ‖σ k e - e‖ < 1) ∧ ¬ c 0 ≡ c 1 [MOD l ^ (m + 1)] ∧ ∀ k, ∃ r s : F, Transcendental (PadicAlgCl l) r ∧ d r = r ∧
      (∃ c : PadicAlgCl l, ‖c‖ < 1 ∧ (d ^ l ^ m) s = 1 + s + c • s) ∧ (∃ U, P r U ∧ s ∈ U) ∧ (∀ U, P r U → s ∈ U → U.valuation (s ^ l - s - r ^ 2) < 1) ∧
      ∀ n : RingAut F, n u = u → n y = y → (∀ e, n (algebraMap _ F e) = algebraMap _ F (⁅σ 0, σ 1⁆ e)) → (d ^ c k * n) r = r ∧ (d ^ c k * n) s = s
section
variable {l : ℕ} [Fact l.Prime] {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) {L : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : G → Matrix (Fin 2) (Fin 2) L) (ρ : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl l))
def InertiaNormalisesDeepGroup : Prop := ∀ h ∈ C.H, (∀ i, Commute (C.t h) (C.q i)) ∧ ∀ σ ∈ C.I, σ * h * σ⁻¹ ∈ C.H ∧ C.t (σ * h * σ⁻¹) * C.t σ = C.t σ * C.t h
def CommutatorHasTwoEigenvectors : Prop := FiniteDimensional ℚ_[l] L ∧ ρ 1 = 1 ∧ (∀ σ ∈ C.H ⊔ C.I, ∀ σ' ∈ C.H ⊔ C.I, ρ (σ * σ') = ρ σ * ρ σ') ∧ (∀ σ ∈ C.H, ρ σ = (r σ).map (↑)) ∧ ∃ s ∈ ⁅C.I, C.I⁆, (∃ c : PadicAlgCl l, ρ s = c • (r s).map (↑)) ∧
  ∃ (N : Submodule L (Fin 2 → L)) (j : Fin 2 → N →ₗ[ℚ_[l]] Z) (a : Fin 2 → Lˣ), a 0 ≠ a 1 ∧ (∀ σ ∈ insert s (C.H : Set G), ∀ v ∈ N, r σ *ᵥ v ∈ N) ∧ ∀ k, j k ≠ 0 ∧ ∀ v v' : N,
    (∀ σ ∈ C.H, v'.1 = r σ *ᵥ v → j k v' = C.t σ (j k v)) ∧ (v'.1 = a k • r s *ᵥ v → j k v' = C.t s (j k v))
variable {w : ℕ} (m : ℕ) (δ : End ℚ_[l] (Fin w → ℚ_[l])) (κ : (Fin 2 → L) →ₗ[ℚ_[l]] Fin w → ℚ_[l])
def NewPartIsPlane : Prop := Injective κ ∧ κ.range = (δ ^ l ^ m - 1).range ∧ ∃ θ : L, IsPrimitiveRoot θ (l ^ (m + 1)) ∧ L = ℚ_[l]⟮θ.1⟯ ∧ ∀ v, δ (κ v) = κ (θ • v)
end
def ForAllPlaneRepresentations (T : ∀ (l : ℕ) [Fact l.Prime] (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (_ : Cy l G Z) (L : IntermediateField ℚ_[l] (PadicAlgCl l)), (G → Matrix (Fin 2) (Fin 2) L) → (G → Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] C L r ρ, InertiaNormalisesDeepGroup C → CommutatorHasTwoEigenvectors (L := L) C r ρ → T l G Z C L r ρ
def FullWithNoStableLine : Prop := ForAllPlaneRepresentations fun l _ _ _ _ _ _ C _ r _ => C.AttainsHomBound fun σ => (r σ).mulVecLin.restrictScalars ℚ_[l]
def ThirdLocalStatement : Prop := ForAllPlaneRepresentations fun _ _ G _ _ _ _ C _ _ ρ => Nl ρ ((C.H : Set G) ∪ C.I)
def PlanePeriods : Prop := ForAllPlaneRepresentations fun l _ G _ _ _ _ C L r ρ => ∀ (R : Type) [CommRing R] [Algebra ℚ_[l] R] ac φ χ lg ε s (u : ℚ_[l]), IsBoundedLogarithmOnCover C ac φ χ lg ε s u → ¬ IsSquare (algebraMap _ L u) → (∀ σ ∈ C.H, (r σ).det = algebraMap _ _ (χ σ)) →
  (∃ W : Matrix (Fin 2) (Fin 2) (L ⊗[ℚ_[l]] R), (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) (r σ) 1) ∧ ∃ t ∈ CharacterPeriods C ac φ χ, t ≠ 0 ∧ ∃ c : (L ⊗[ℚ_[l]] R)ˣ, W.det = c.1 * 1 ⊗ₜ t) ∧
  ∃ (W : Matrix (Fin 2) (Fin 2) (PadicAlgCl l ⊗[ℚ_[l]] R)) (b : G → _), (∀ t ∈ CharacterPeriods C ac φ χ, t ≠ 0 → W.det ∣ 1 ⊗ₜ t) ∧ (∃ c ≠ (0 : PadicAlgCl l), W.map (Algebra.TensorProduct.map (.id ℚ_[l] _) φ) = c • W) ∧
    (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) (ρ σ) 1) ∧ (∀ σ ∈ C.I, MatrixIntertwiningCondition W (ac σ) (ρ σ) (b σ)) ∧ Nl b C.I
def FibreCovering : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω F : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E) V e (u : F)
  (x θ ω : PadicAlgCl p) h m ψ, p = 3 → m ≠ 0 → x ≠ 0 → x ≠ 1 → Cv (PadicAlgCl p)⟮u⟯ ∅ → IsFibreQuotientMap X j V e u (algebraMap _ F x) h → IsPrimitiveRoot θ (p ^ (m + 1)) → ω ^ 3 = 1 → IsMemberCharacter X θ ω ψ →
    ∃ (ζ : PadicAlgCl p) (y : F) (n : Fin 3 → ℕ) (d : _) (o : AbsoluteGenusZero.N.PadicH1OfSubfield p (PadicAlgCl p)⟮u, y⟯ ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ), IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ Cv (PadicAlgCl p)⟮u, y⟯ ∅ ∧ h d = X.A.N.S.c 3 (ofAdd 1) ∧ d.1 y = ζ • y ∧
      (∀ i, n i ≡ 1 [MOD p ^ m]) ∧ y ^ p ^ (m + 1) = u ^ n 0 * (u - 1) ^ n 1 * (u - algebraMap _ F x) ^ n 2 ∧ (∀ s, s.1 y = y ↔ ψ (h s) = 1) ∧ ∀ (a : ConstantPreservingAutomorphisms (PadicAlgCl p) F) (k : X.Q → X.Q),
        (∀ z, a.1.1 z ∈ (PadicAlgCl p)⟮u, y⟯ ↔ z ∈ (PadicAlgCl p)⟮u, y⟯) → (∀ z, a.1.1 z ∈ (PadicAlgCl p)⟮u⟯ ↔ z ∈ (PadicAlgCl p)⟮u⟯) → CarriesFunctionTo a.1.1 (k ∘ h) h → ∀ l l', CarriesFunctionTo a.1.1 l.1 l'.1 ↔ CarriesClassTo (fun y z => z = k y) (o l) (o l')
def RigidPlaneInBasis : Prop := A3 fun p _ _ _ _ χ X => LoopTrivialOnCuspPairs X → ∀ m θ ω r ψ, IsRigidPlaneOfLevel X (m + 1) θ ω r → IsMemberCharacter X θ ω ψ → DeterminantInverseUpToFiniteOrder X (m + 1) ψ → ∀ w (η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ) δ,
  K.ActsInCoordinatesAs η (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) δ → ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (κ : _) (P : GL (Fin 2) (PadicAlgCl p)), ∃ N ≠ 0, NewPartIsPlane (L := L) m δ κ ∧
    ∀ d T, (p : ℤ_[p]) ^ (m + 1) ∣ χ (X.M.π (X.A.N.π d)) - 1 → K.ActsInCoordinatesAs η (fun y z => X.A.N.j z = d * X.A.N.j y * d⁻¹) T → ∃ (B : Matrix (Fin 2) (Fin 2) L) (c : PadicAlgCl p), c ^ N = 1 ∧
      (∀ v, ((χ (X.M.π (X.A.N.π d)) : ℤ_[p]) : ℚ_[p]) • T (κ v) = κ (B *ᵥ v)) ∧ P.1 * r (X.A.N.π d) * P⁻¹.1 = c • B.map (↑)
def OfY : Prop := (FullWithNoStableLine → ThirdLocalStatement ∧ PlanePeriods) ∧ (MemberPlaneIsRigidPlane → RigidPlaneInBasis)
end ProPGrothendieck.GrothendieckReductions.R
