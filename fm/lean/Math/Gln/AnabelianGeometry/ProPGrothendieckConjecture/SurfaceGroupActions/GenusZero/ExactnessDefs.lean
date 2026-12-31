import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.BracketSymbolStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
def IsExactOverFractionField {A b S T : Type} [CommRing A] [Fintype b] (U : S → b → A) (F : T → b → A) : Prop := ∀ x, (∀ t, F t ⬝ᵥ x = 0) → ∃ s : A, s ≠ 0 ∧ s • x ∈ Submodule.span A (Set.range U)
def ExactnessIsOpenCondition : Prop := ∀ (A b S T : Type) [CommRing A] [IsDomain A] [Fintype b] (U : S → b → A) (F : T → b → A), (∀ s t, F t ⬝ᵥ U s = 0) →
  (∀ (K : Type) [CommRing K] [IsDomain K] (φ : A →+* K), IsExactOverFractionField (φ ∘ U ·) (φ ∘ F ·) → IsExactOverFractionField U F) ∧
  (IsExactOverFractionField U F → ∃ d ≠ 0, ∀ (K : Type) [CommRing K] [IsDomain K] (φ : A →+* K), φ d ≠ 0 → IsExactOverFractionField (φ ∘ U ·) (φ ∘ F ·))
abbrev HasIndependentPowers {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (Y : Matrix n n A) : Prop := LinearIndependent A fun m : Fin (Fintype.card n) => Y ^ (m : ℕ)
def RegularMatrixCommutant : Prop := ∀ (A n : Type) [CommRing A] [IsDomain A] [Fintype n] [DecidableEq n] (Y : Matrix n n A),
  (HasIndependentPowers Y → (∀ Z, Z * Y = Y * Z → ∃ s : A, s ≠ 0 ∧ s • Z ∈ Submodule.span A (Set.range fun m : ℕ => Y ^ m)) ∧ (∀ a b : A, b ≠ 0 → HasIndependentPowers (a • 1 + b • Y)) ∧ (∀ Z, Z * Y = 1 → HasIndependentPowers Z) ∧
    ∃ d ≠ 0, ∀ (K : Type) [CommRing K] [IsDomain K] (φ : A →+* K), φ d ≠ 0 → HasIndependentPowers (Y.map φ)) ∧ ∀ (K : Type) [CommRing K] [IsDomain K] (φ : A →+* K), HasIndependentPowers (Y.map φ) → HasIndependentPowers Y
def ExistsTwoMatrixGenerators : Prop := ∀ (C n : Type) [Field C] [CharZero C] [Fintype n] [DecidableEq n], ∃ D J : Matrix n n ℤ, HasIndependentPowers (D.map (Int.castRingHom C)) ∧
  ∀ A : Matrix n n C, A.trace = 0 → A ∈ LieSubalgebra.lieSpan C _ {D.map (Int.castRingHom C), J.map (Int.castRingHom C)}
def SymbolsHomogeneousScalarInvariant : Prop := ∀ (R : Type) [CommRing R] (k : ℕ) (o : Fin k) v c, sz1 o v c ∈ Submodule.span R (Set.range (FreeAlgebra.ι R : Fin k → _)) ^ v.length ∧
  ∀ (S A : Type) [CommRing S] [Ring A] [Algebra R A] [Algebra S A] (y : Fin k → A), FreeAlgebra.lift R y (sz1 o v c) = FreeAlgebra.lift S y (sz1 o v c)
def FramedAlgebraDerivationBrackets : Prop := ∀ (K R : Type) [Field K] [Ring R] [Algebra K R] (k : ℕ) (o : Fin k) (ξ z : Fin k → R) (T : FreeMagma {c // c ≠ o} → R →ₗ[K] R) (J : Submodule K R),
  J = Submodule.span K (Set.range ξ) * (Algebra.adjoin K (Set.range ξ)).toSubmodule → (∀ a x y, T (.of a) (x * y) = T (.of a) x * y + x * T (.of a) y) → (∀ v w, T (v * w) = T v * T w - T w * T v) →
  ∀ b : FreeMagma {c // c ≠ o} → K, (∀ v w, b (v * w) = b v * b w) → ∀ P : FreeMagma {c // c ≠ o} → Prop,
  (∀ v, P v ↔ ∀ c, ∃ U, T v (z c) = U * z c ∧ T v (ξ c) = U * ξ c - ξ c * U ∧ U - b v • FreeAlgebra.lift K ξ (sz1 o v c) ∈ J ^ (v.length + 1)) → (∀ a, P (.of a)) → ∀ v, P v
def CornerAlgebra : Prop := ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] (k : ℕ) (r x y : Fin k ⊕ Fin k → Matrix n n A), (∀ i, IsUnit (r i)) → IsLinearMap A (cz r x) ∧ IsLinearMap A (cz r · y) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), cz (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (cz r x y)) ∧
  (IsLinearMap A fun t : Fin 3 → Fin k ⊕ Fin k → Matrix n n A => (cz (du r (t 0)) (du x (t 1)) (du y (t 2))).snd) ∧
  (∀ Z (W : Fin k ⊕ Fin k → _), (∀ c, W (.inl c) = Z) → (cz (du r fun i => Z * r i - r i * W i) (du x fun i => Z * x i - x i * W i) (du y fun i => Z * y i - y i * W i)).snd = 0) ∧
  ((∀ c, r (.inr c) = 1 ∧ x (.inl c) = ⁅x (.inr c), r (.inl c)⁆ ∧ y (.inl c) = ⁅y (.inr c), r (.inl c)⁆) →
    cz r x y = ∑ c, (x (.inl c) * y (.inr c) * Ring.inverse (r (.inl c))).trace + cz r (Sum.elim (x ∘ .inl) 0) (Sum.elim (y ∘ .inl) 0))
def FunctionsLinearOnLine : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : MarkedLineFrame _) w w' D, IsFamilyDerivation ρ D → (IsInnerUpToScalar₂ (ρ.comp M.f) (D ∘ M.f) → M.dF ρ w w' D = 0) ∧
  ∀ D' (a : PS p σ), IsFamilyDerivation ρ D' → IsFamilyDerivation ρ (D + a • D') ∧ M.dF ρ w w' (D + a • D') = M.dF ρ w w' D + a * M.dF ρ w w' D'
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
def MarkedLineFrame.MovesFramesBy (ζ : Fin M.k → Matrix n n (PS p σ)) (D : X.Q → Matrix n n (PS p σ)) : Prop := IsFamilyDerivation ρ D ∧ ∀ c, D (M.z (.inr c)) = ζ c * ρ (M.z (.inr c)) ∧ D (M.z (.inl c)) = ⁅ζ c, ρ (M.z (.inl c))⁆
def MarkedLineFrame.In (u : Fin M.k × n × n → PS p σ) : Prop := ∃ Z, Commute Z (ρ (M.x none)) ∧ ∀ c, Commute ((of fun a b => u (c, a, b)) - Z) (ρ (M.z (.inl c)))
def MarkedLineFrame.Up : Option (Fin M.k) × ℕ → Fin M.k × n × n → PS p σ
  | (none, m), j => (ρ (M.x none) ^ m) j.2.1 j.2.2
  | (some c, m), j => if j.1 = c then (ρ (M.z (.inl c)) ^ m) j.2.1 j.2.2 else 0
def MarkedLineFrame.WordFrameCoordinate (i : ℕ) (w : {w : WordCombination X // HasOrderWithLeadingTerm w i 0}) (j : Fin M.k × n × n) : PS p σ := (cw (ev w.1) ρ (M.z (.inr j.1)) * ρ (M.z (.inr j.1))⁻¹) j.2.1 j.2.2
variable (D : Fin M.k × n × n → X.Q → Matrix n n (PS p σ))
def MarkedLineFrame.IsFrameDerivationBasis : Prop := ∀ j, M.MovesFramesBy ρ (Pi.single j.1 (single j.2.1 j.2.2 1)) (D j)
def MarkedLineFrame.DerivationBasisEntry (a : n × n) (j : Fin M.k × n × n) : PS p σ := D j (M.x none) a.1 a.2
def MarkedLineFrame.Fd (w : WordCombination X × WordCombination X) (j : Fin M.k × n × n) : PS p σ := M.dF ρ w.1 w.2 (D j)
def MarkedLineFrame.IsExactFramePair (i : ℕ) {S : Type} (U : S → Fin M.k × n × n → PS p σ) : Prop := IsExactOverFractionField U (Sum.elim (M.DerivationBasisEntry D) (M.Fd ρ D)) ∧ IsExactOverFractionField (Sum.elim U (M.WordFrameCoordinate ρ i)) (M.DerivationBasisEntry D)
end
def GoodInCoordinates : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : MarkedLineFrame _) i, (∀ ζ, ∃! D, M.MovesFramesBy ρ ζ D) ∧ (∀ s, M.In ρ (M.Up ρ s)) ∧ ∀ D, M.IsFrameDerivationBasis ρ D →
  (∀ u : _ → PS p σ, M.MovesFramesBy ρ (fun c => of fun a b => u (c, a, b)) (∑ j, u j • D j) ∧ (∀ w, M.dF ρ w.1 w.2 (∑ j, u j • D j) = M.Fd ρ D w ⬝ᵥ u) ∧
    (M.In ρ u → (∀ a, M.DerivationBasisEntry D a ⬝ᵥ u = 0) ∧ ∀ w, M.Fd ρ D w ⬝ᵥ u = 0)) ∧ (∀ a w, M.DerivationBasisEntry D a ⬝ᵥ M.WordFrameCoordinate ρ i w = 0) ∧ (M.Gd ρ i → M.IsExactFramePair ρ D i (M.Up ρ)) ∧
  ∀ (S : Type) (U : S → _), (∀ s, M.In ρ (U s)) → HasScalarCommutant₃ (ρ.comp M.f) → (∀ c, HasIndependentPowers (ρ (M.x c))) → M.IsExactFramePair ρ D i U → M.Gd ρ i
def IK : Prop := ForAllFreeProPFrames fun p _ X => ∀ (V : Subgroup X.Q) (l : X.F) (σ n : Type) [Unique σ] [Fintype n] [DecidableEq n] (g : n → X.Q), IsOpen (V : Set X.Q) → IsZeroExtendedHom V l →
  Function.Bijective (fun a => (g a : X.Q ⧸ V)) → ∃ (c : ℂ_[p]) (P : GL n (PS p σ)) (ρ : X.Q →* Matrix n n (PS p σ)), c ≠ 0 ∧ IsIntegralFamily₂ ρ ∧ HasFiniteImageAtOrigin₂ ρ ∧
    ∀ q a b I, (P.1 * ρ q * P⁻¹.1) a b I = if (g a)⁻¹ * q * g b ∈ V then (c * l ((g a)⁻¹ * q * g b)) ^ I default / (I default).factorial else 0
def HomsSeparateCosets : Prop := ForAllFreeProPFrames fun _ _ X => ∀ (V N : Subgroup X.Q) g, IsOpen (N : Set X.Q) → N.Normal → N ≤ V → g ∉ V → ∃ l : X.F, IsZeroExtendedHom V l ∧ ∃ q ∈ N, l (g⁻¹ * q * g) ≠ l q
def UnramifiedHomomorphismExists : Prop := ForAllFreeProPFrames fun p _ X => ∀ g m (α β : Fin g → X.Q) (x : Fin m → X.Q) (O : OpenNormalSubgroup X.Q) y, CuspedSurfaceGroupWeights.MarkSys p α β x → AvoidsConjugacyClasses (⋃ c, ProcyclicUniformWeights.Cyc (x c)) O.toSubgroup y →
  ∃ (V : Subgroup X.Q) (l : X.F), IsOpen (V : Set X.Q) ∧ 3 ≤ V.index ∧ IsZeroExtendedHom V l ∧ l y ≠ 0 ∧ ∀ c q (j : ℕ), l (q⁻¹ * x c ^ j * q) = 0
end ProPGrothendieck.SurfaceGroupOuterActions.K
