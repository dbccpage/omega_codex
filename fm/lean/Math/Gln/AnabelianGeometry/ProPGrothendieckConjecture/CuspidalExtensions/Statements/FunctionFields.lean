import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily IsCanonicalGeneratorAt₂ Ine)
structure FunctionFieldGaloisData where
  (k M Ω L : Type)
  [i1 : Field k] [i2 : CharZero k] [i3 : IsAlgClosed k] [i4 : Field M] [i5 : Algebra (RatFunc k) M] [i6 : FiniteDimensional (RatFunc k) M]
  [i7 : Algebra k M] [i8 : IsScalarTower k (RatFunc k) M] [i9 : Field Ω] [i10 : Algebra M Ω] [i11 : IsAlgClosure M Ω] [i12 : Field L]
  [i13 : Algebra L M] [i14 : Algebra L Ω] [i15 : IsScalarTower L M Ω] [i16 : IsGalois L Ω] [i17 : Normal L M]
  kp : ∀ (γ : Ω ≃ₐ[L] Ω) (c : k), ∃ c', γ (algebraMap M Ω (algebraMap k M c)) = algebraMap M Ω (algebraMap k M c')
attribute [instance] FunctionFieldGaloisData.i1 FunctionFieldGaloisData.i2 FunctionFieldGaloisData.i3 FunctionFieldGaloisData.i4 FunctionFieldGaloisData.i5 FunctionFieldGaloisData.i6 FunctionFieldGaloisData.i7 FunctionFieldGaloisData.i8 FunctionFieldGaloisData.i9 FunctionFieldGaloisData.i10 FunctionFieldGaloisData.i11 FunctionFieldGaloisData.i12 FunctionFieldGaloisData.i13 FunctionFieldGaloisData.i14 FunctionFieldGaloisData.i15 FunctionFieldGaloisData.i16 FunctionFieldGaloisData.i17
abbrev FunctionFieldGaloisData.G (C : FunctionFieldGaloisData) : Type := C.Ω ≃ₐ[C.L] C.Ω
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
  {χ : B →* ℤ_[p]ˣ} (M : ProPGrothendieck.CuspidalExtension.Mx χ g n F E)
def IsProPCurveGroup₂ (C : FunctionFieldGaloisData) (i : C.G →* E) : Prop := Continuous i ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M = g ∧ (∀ γ, χ (M.π (i γ)) = cy p C.L C.Ω γ) ∧
  ∃ (S : Finset (Place C.k C.M)) (b : Fin n → Place C.k C.M) (ε : ℕ → C.k) (π : (C.Ω ≃ₐ[C.M] C.Ω) →* F), AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε ∧ Grp p S π ∧
    IsCuspGeneratorFamily p ε S π b (fun c => M.S.c c (ofAdd 1)) ∧ ∀ γ, i (γ.restrictScalars C.L) = M.j (π γ)
def IsImageOfCurveGroupOver (J : Subgroup B) : Prop := ∃ (C : FunctionFieldGaloisData) (i : C.G →* E), IsProPCurveGroup₂ M C i ∧ i.range = J.comap M.π.toMonoidHom
def Lc {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (ρ : B →* Ω ≃ₐ[K] Ω) : Prop := ∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v →
  ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ IsImageOfCurveGroupOver M (J.comap ρ)
end
def CurveOverPNextLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (ρ : B →* Ω ≃ₐ[K] Ω), 2 < 2 * g + n → Continuous ρ → Function.Surjective ρ → χ = (cy p K Ω).comp ρ → Lc M ρ →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (A : AddedCusp M (MonoidHom.id E) P E'), Lc A.N (ρ.comp M.π.toMonoidHom)
def WeightsZeroOneGiveLocalCurve : Prop := ∀ (l : ℕ) [Fact l.Prime] (g n : ℕ) (k F E : Type) [Field k] [NumberField k] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (M : Mx (cy l k (AlgebraicClosure k)) g (n + 1) F E), l ≠ 2 → 1 < 2 * g + n →
  (∀ (ι : AlgebraicClosure k →+* AbsoluteGrothendieck.L0.Qb l) (x : Fin (n + 1) → (AbsoluteGrothendieck.LocalLinesDensityOne.prG M.π.toMonoidHom l ι).rangeRestrict.ker),
    (∀ c, (x c).1.1.1 = M.j (M.S.c c (ofAdd 1))) → AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne l (AbsoluteGrothendieck.LocalLinesDensityOne.prG M.π.toMonoidHom l ι).rangeRestrict ∧
      AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension l (AbsoluteGrothendieck.LocalLinesDensityOne.prG M.π.toMonoidHom l ι).rangeRestrict x) → Lc M (MonoidHom.id _)
def ExistsCurveExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (M : Mx (cy p ℚ (AlgebraicClosure ℚ)) 0 (n + 3) F E), ∀ J : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsClosed J.carrier → IsImageOfCurveGroupOver M J
def TwoSurfaceGroupsLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (T : ProPSurfaceGroup p g n' P) (S : ProPSurfaceGroup p g n F)
  (φ : P →ₜ* F), ∃ u : ℤ_[p], (∀ i, φ (T.c i (ofAdd 1)) ∈ closure (Subgroup.normalClosure (Set.range fun i' => S.c i' (ofAdd 1)) : Set F)) →
    (∀ l m : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → (∀ i t, m (S.c i t) = 1) → T.om (l ∘ φ) (m ∘ φ) = u * S.om l m) ∧
    (Function.Surjective φ → 0 < g → IsUnit u) ∧ ∀ (v : ℤ_[p]) (s : Fin n ↪ Fin n'), 0 < n → 0 < g →
      (∀ i, IsConj (S.c i (ofAdd v)) (φ (T.c (s i) (ofAdd 1)))) → (∀ i, i ∉ Set.range s → φ (T.c i (ofAdd 1)) = 1) → u = v
def ExistsConstantFieldExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : FunctionFieldGaloisData), ∃ (C' : FunctionFieldGaloisData) (κ : C.k →+* C'.k) (b₁ b₂ : C'.G →* C.G) (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω))
  (β : Place C.k C.M ↪ Place C'.k C'.M) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω), Continuous b₁ ∧ Continuous b₂ ∧ Continuous b₀ ∧ Function.Surjective b₀ ∧
  AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C'.k C'.M = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M ∧ (∀ γ, b₁ γ = 1 ↔ ∃ δ : C'.Ω ≃ₐ[C'.M] C'.Ω, δ.restrictScalars C'.L = γ) ∧
  (∀ δ, b₂ (δ.restrictScalars C'.L) = (b₀ δ).restrictScalars C.L) ∧ (∀ γ (z : C.M), b₁ γ (algebraMap _ _ z) = b₂ γ (algebraMap _ _ z)) ∧
  (∀ γ, cy p C.L C.Ω (b₁ γ) = cy p C'.L C'.Ω γ) ∧ η ∉ Set.range β ∧ O.comap (algebraMap C'.M C'.Ω) = η.1 ∧
  (∀ x, ∃ γ, b₁ γ = x ∧ b₂ γ = x ∧ ∀ z, z ∈ O ↔ γ z ∈ O) ∧ (∀ V O' δ, V ∉ Set.range β → Ine V O' δ → b₀ δ = 1) ∧
  (∀ V O' δ, Ine (β V) O' δ → ∃ O'', Ine V O'' (b₀ δ)) ∧ (∀ ε V δ, IsCanonicalGeneratorAt₂ p (κ ∘ ε) (β V) δ → IsCanonicalGeneratorAt₂ p ε V (b₀ δ)) ∧
  ∀ (γ : C'.G) V V', (∀ z z' : C.M, b₂ γ (algebraMap _ _ z) = algebraMap _ _ z' → (z ∈ V.1 ↔ z' ∈ V'.1)) →
    ∀ z z' : C'.M, γ (algebraMap _ _ z) = algebraMap _ _ z' → (z ∈ (β V).1 ↔ z' ∈ (β V').1)
def PlaceValuationRingLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : FunctionFieldGaloisData) (V : Place C.k C.M) (O : ValuationSubring C.Ω), O.comap (algebraMap C.M C.Ω) = V.1 →
  (∀ γ : C.G, ∃ (m : ℕ) (δ : C.Ω ≃ₐ[C.M] C.Ω), 0 < m ∧ ∀ z, z ∈ O ↔ (γ ^ m * δ.restrictScalars C.L) z ∈ O) ∧
  ∀ (γ : C.G) (δ : C.Ω ≃ₐ[C.M] C.Ω) (U : Subgroup C.G) (a : ℕ), (∀ z, z ∈ O ↔ γ z ∈ O) → Ine V O δ → IsOpen (U : Set C.G) → U.Normal →
    δ.restrictScalars C.L ^ p ^ a ∈ U →
    γ * δ.restrictScalars C.L * γ⁻¹ * (δ.restrictScalars C.L ^ (PadicInt.toZModPow a (cy p C.L C.Ω γ : ℤ_[p])).val)⁻¹ ∈ U
def FunctionFieldExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (C : FunctionFieldGaloisData) (i : C.G →* E), 2 < 2 * g + n → IsProPCurveGroup₂ M C i →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (A : AddedCusp M i P E'), IsImageOfCurveGroupOver A.N ⊤
def FunctionFieldExtensionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (B' P E' : Type) [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B' →* E) (A : AddedCusp M r P E')
  (x : B'), 2 < 2 * g + n → r x = 1 → (∀ q, ∃ y, r y = M.j q ∧ x * y * x⁻¹ * y⁻¹ ∈ A.Z) → x ∈ A.Z
def FunctionFieldExtensionLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (B' P E' : Type) [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B' →* E) (A : AddedCusp M r P E')
  (H : Subgroup E), 2 < 2 * g + n → Continuous r → r.range = H → (∀ x, r x = 1 → x ∈ A.Z) → IsImageOfCurveGroupOver A.N ⊤ →
  ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E'') (A' : AddedCusp M H.subtype P E''), IsImageOfCurveGroupOver A'.N ⊤
def FunctionFieldExtensionLemma3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (J : Subgroup B), 2 < 2 * g + n → Continuous χ → (∃ x ∈ J, ¬ IsOfFinOrder (χ x)) → IsImageOfCurveGroupOver M J →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (A : AddedCusp M (J.comap M.π.toMonoidHom).subtype P E'), IsImageOfCurveGroupOver A.N ⊤
def FunctionFieldExtensionLemma4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (H : Subgroup E) (P E' P' E'' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E']
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] (A : AddedCusp M H.subtype P E') (A' : AddedCusp M (MonoidHom.id E) P' E'') (α : P ≃ₜ* P'),
  2 < 2 * g + n → IsAddedCuspEquivariantIso A A' Subtype.val ⊤ α → IsImageOfCurveGroupOver A.N ⊤ → IsImageOfCurveGroupOver A'.N H
end ProPGrothendieck.CuspidalExtension
