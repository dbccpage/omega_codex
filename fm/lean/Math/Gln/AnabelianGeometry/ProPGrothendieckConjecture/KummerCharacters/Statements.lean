import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module
open scoped Pointwise commutatorElement
@[ext] structure WeightedHeisenbergGroup (n n' : ℕ) {U R : Type} [CommGroup U] [CommRing R] (φ : U →* R) where
  (a b c : R)
  u : U
section
variable {n n' : ℕ} {U R : Type} [CommGroup U] [CommRing R] {φ : U →* R}
instance : Mul (WeightedHeisenbergGroup n n' φ) := ⟨fun x y => ⟨x.a + φ x.u ^ n * y.a, x.b + φ x.u ^ n' * y.b, x.c + φ x.u ^ n * φ x.u ^ n' * y.c + x.a * φ x.u ^ n' * y.b, x.u * y.u⟩⟩
instance : One (WeightedHeisenbergGroup n n' φ) := ⟨⟨0, 0, 0, 1⟩⟩
instance : Inv (WeightedHeisenbergGroup n n' φ) := ⟨fun x => ⟨-φ x.u⁻¹ ^ n * x.a, -φ x.u⁻¹ ^ n' * x.b, φ x.u⁻¹ ^ n * φ x.u⁻¹ ^ n' * (x.a * x.b - x.c), x.u⁻¹⟩⟩
theorem WeightedHeisenbergGroup.mul_def (x y : WeightedHeisenbergGroup n n' φ) : x * y = ⟨x.a + φ x.u ^ n * y.a, x.b + φ x.u ^ n' * y.b, x.c + φ x.u ^ n * φ x.u ^ n' * y.c + x.a * φ x.u ^ n' * y.b, x.u * y.u⟩ := rfl
theorem WeightedHeisenbergGroup.one_def : (1 : WeightedHeisenbergGroup n n' φ) = ⟨0, 0, 0, 1⟩ := rfl
theorem WeightedHeisenbergGroup.inv_def (x : WeightedHeisenbergGroup n n' φ) : x⁻¹ = ⟨-φ x.u⁻¹ ^ n * x.a, -φ x.u⁻¹ ^ n' * x.b, φ x.u⁻¹ ^ n * φ x.u⁻¹ ^ n' * (x.a * x.b - x.c), x.u⁻¹⟩ := rfl
instance : Group (WeightedHeisenbergGroup n n' φ) := Group.ofLeftAxioms
  (fun x y z => by simp only [WeightedHeisenbergGroup.mul_def, map_mul, mul_pow, WeightedHeisenbergGroup.mk.injEq, mul_assoc x.u, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring)
  (fun x => by simp [WeightedHeisenbergGroup.mul_def, WeightedHeisenbergGroup.one_def]) fun x => by simp only [WeightedHeisenbergGroup.mul_def, WeightedHeisenbergGroup.inv_def, WeightedHeisenbergGroup.one_def, WeightedHeisenbergGroup.mk.injEq, inv_mul_cancel, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring
end
section
variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] (R : Type) [CommRing R]
def TranslateSumZeroFunctions₂ (p : ℕ) (γ : H) : Submodule R (H → R) := ⨅ x, LinearMap.ker (∑ i ∈ Finset.range p, LinearMap.proj (x * γ ^ i) : (H → R) →ₗ[R] R)
def lt (g : H) : End R (H → R) := LinearMap.funLeft R R (g⁻¹ * ·)
def rt (g : H) : End R (H → R) := LinearMap.funLeft R R (· * g)
variable {R}
def ContinuousCocycles₂ [TopologicalSpace R] (π : Γ → H) (S : Submodule R (H → R)) : Submodule R (Γ → H → R) :=
  Submodule.span R {Z | (∀ x, Continuous (Z · x)) ∧ (∀ g, Z g ∈ S) ∧ ∀ g h, Z (g * h) = Z g + lt R (π g) (Z h)}
variable (p : ℕ) [Fact p.Prime]
variable (Γ) in
def FinitelyManyOrderPCharactersOnOpen : Prop := ∀ U : OpenSubgroup Γ, Finite (U →ₜ* Multiplicative (ZMod p))
variable (n n' : ℕ)
abbrev PadicHeisenbergGroup : Type := WeightedHeisenbergGroup n n' (Units.coeHom ℤ_[p])
abbrev FiniteLevelHeisenbergGroup (j s : ℕ) : Type := WeightedHeisenbergGroup n n' ((ZMod.castHom (pow_dvd_pow p (j.le_add_right (s + 2))) (ZMod (p ^ j))).toMonoidHom.comp (Units.coeHom (ZMod (p ^ (j + (s + 2))))))
variable {p n n'}
def rd (j s : ℕ) (x : PadicHeisenbergGroup p n n') : FiniteLevelHeisenbergGroup p n n' j s := ⟨PadicInt.toZModPow j x.a, PadicInt.toZModPow j x.b, PadicInt.toZModPow j x.c, Units.map (PadicInt.toZModPow _).toMonoidHom x.u⟩
def HeisenbergValuedMapCondition {X : Type} [TopologicalSpace X] (h : X → PadicHeisenbergGroup p n n') : Prop := Continuous fun g => ((h g).a, (h g).b, (h g).c, (h g).u)
def GeneratesLastUnitStep {j s : ℕ} (γ : FiniteLevelHeisenbergGroup p n n' j s) : Prop := γ.a = 0 ∧ γ.b = 0 ∧ γ.c = 0 ∧ orderOf γ.u = p
variable (p n n')
def AlgebraicFunctionsHeisenberg (N N' m : ℕ) : Submodule ℚ_[p] (PadicHeisenbergGroup p n n' → ℚ_[p]) := Submodule.span _ {f | ∃ i e l t : ℕ, i < N ∧ e + l < N ∧ l < N' ∧ m ≤ t ∧ t < m + (p - 1) * N ∧
  f = fun x => ((x.a ^ i * x.b ^ e * x.c ^ l * (x.u⁻¹ : ℤ_[p]ˣ) ^ t : ℤ_[p]) : ℚ_[p])}
def Kx (k N N' : ℕ) (u : ℤ_[p]ˣ) : Submodule (ZMod (p ^ k)) (PadicHeisenbergGroup p n n' → ZMod (p ^ k)) := Submodule.span _ {f | (∃ j s, f.FactorsThrough (rd j s)) ∧
  ∀ y ∈ ({(⟨1, 0, 0, 1⟩, N), (⟨0, 1, 0, 1⟩, N), (⟨0, 0, 1, 1⟩, N'), (⟨0, 0, 0, u⟩, N)} : Set (PadicHeisenbergGroup p n n' × ℕ)), ((rt (ZMod (p ^ k)) y.1 - 1) ^ y.2) f = 0}
end
def ForallHeisenbergHom (T : ∀ (p : ℕ) [Fact p.Prime] (n n' : ℕ) (Γ : Type) [Group Γ] [TopologicalSpace Γ], (Γ →* PadicHeisenbergGroup p n n') → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n n' : ℕ) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] (h : Γ →* PadicHeisenbergGroup p n n'), p ≠ 2 → HeisenbergValuedMapCondition h → T p n n' Γ h
def FirstKummerCharacterStatement : Prop := ∀ (R : Type) [Ring R] (p k : ℕ) (A B C : R), Commute B C → A = B + p * C → ∃ D, A ^ p ^ k = B ^ p ^ k + p ^ k * D
def HeisenbergReductionStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (n n' j s : ℕ), (∀ x y : PadicHeisenbergGroup p n n', rd j s (x * y) = rd j s x * rd j s y) ∧ Function.Surjective (rd j s : PadicHeisenbergGroup p n n' → _) ∧ Finite (FiniteLevelHeisenbergGroup p n n' j s) ∧
  ∀ γ : FiniteLevelHeisenbergGroup p n n' j s, p ≠ 2 → GeneratesLastUnitStep γ → γ ∈ Subgroup.center _ ∧ ∀ (K : Type) [Field K], finrank K (TranslateSumZeroFunctions₂ K p γ) = p ^ (4 * j + s) * (p - 1) ^ 2
def LengthGrowsAsDimension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ H : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] [Group H] [Finite H] (π : Γ →* H) (γ : H), FinitelyManyOrderPCharactersOnOpen Γ p → IsLocallyConstant π → orderOf γ = p →
  FiniteDimensional ℚ_[p] (ContinuousCocycles₂ π (TranslateSumZeroFunctions₂ ℚ_[p] p γ)) ∧ ∃ C, ∀ k, Finite (ContinuousCocycles₂ π (TranslateSumZeroFunctions₂ (ZMod (p ^ k)) p γ)) ∧ Nat.card (ContinuousCocycles₂ π (TranslateSumZeroFunctions₂ (ZMod (p ^ k)) p γ)) ≤ p ^ (k * finrank ℚ_[p] (ContinuousCocycles₂ π (TranslateSumZeroFunctions₂ ℚ_[p] p γ)) + C)
def SecondKummerCharacterStatement : Prop := ForallHeisenbergHom fun p _ n n' _ _ _ h => ∀ (j s k N N' : ℕ) (u : ℤ_[p]ˣ) (γ : FiniteLevelHeisenbergGroup p n n' j s), (u : ℤ_[p]) = 1 + p → GeneratesLastUnitStep γ → p ^ (k + j + s) * (p - 1) ∣ N → p ^ (k + j) ∣ N' → Finite (ContinuousCocycles₂ (rd j s ∘ h) (TranslateSumZeroFunctions₂ (ZMod (p ^ k)) p γ)) →
  Finite (ContinuousCocycles₂ h (Kx p n n' k N N' u)) ∧ Nat.card (ContinuousCocycles₂ h (Kx p n n' k N N' u)) ≤ Nat.card (ContinuousCocycles₂ (rd j s ∘ h) (TranslateSumZeroFunctions₂ (ZMod (p ^ k)) p γ)) ^ (N ^ 3 * N' / (p ^ (4 * j + s) * (p - 1)))
def ThirdKummerCharacterStatement : Prop := ForallHeisenbergHom fun p _ n n' _ _ _ h => ∀ (k N N' m d : ℕ) (u : ℤ_[p]ˣ), (u : ℤ_[p]) = 1 + p → p ^ (2 * k) ∣ N → d ≤ Module.rank ℚ_[p] (ContinuousCocycles₂ h (AlgebraicFunctionsHeisenberg p n n' N N' m)) → Finite (ContinuousCocycles₂ h (Kx p n n' k N N' u)) →
  p ^ (k * d) ≤ Nat.card (ContinuousCocycles₂ h (Kx p n n' k N N' u))
def HasEnoughAlgebraicCocycles {p : ℕ} [Fact p.Prime] {n n' : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] (h : Γ →* PadicHeisenbergGroup p n n') : Prop :=
  ∀ N N', ∃ m, (3 * ((p - 1) / 2) * N ^ 2 * (N - N') * N' : ℕ) ≤ Module.rank ℚ_[p] (ContinuousCocycles₂ h (AlgebraicFunctionsHeisenberg p n n' N N' m))
def ThreeHalvesStatement : Prop := ForallHeisenbergHom fun p _ n n' Γ _ _ h => FinitelyManyOrderPCharactersOnOpen Γ p → HasEnoughAlgebraicCocycles h → ∀ j s (γ : FiniteLevelHeisenbergGroup p n n' j s), GeneratesLastUnitStep γ → 3 * finrank ℚ (TranslateSumZeroFunctions₂ ℚ p γ) ≤ 2 * finrank ℚ_[p] (ContinuousCocycles₂ (rd j s ∘ h) (TranslateSumZeroFunctions₂ ℚ_[p] p γ))
section
variable {G H : Type} [Group G] [Group H]
def IsSide₂ (V : Subgroup G) (D : Set G) (β : G → H) : Prop := β 1 = 1 ∧ ∀ g t, t ∈ V ∨ g ∈ D → β (g * t) = β t * β g
def FixesProportionAtLeast (A : Set H) (M : Submodule ℚ (H → ℚ)) (c : H) (δ : ℚ) : Prop := ∀ L ≤ M, (∀ a ∈ A, L.map (lt ℚ a) ≤ L) → δ * finrank ℚ L ≤ finrank ℚ ↥(L ⊓ (lt ℚ c).eqLocus 1)
def SidesDisjoint (V : Fin 2 → Subgroup G) (β : Fin 2 → G → H) (z z₀ : H) : Prop := ∀ i i' g, i' ≠ i ∨ g ∉ V i → ∃ σ, (∀ l y, y⁻¹ * σ * y ∈ V l ∧ β l (y⁻¹ * σ * y) ∈ Subgroup.zpowers z) ∧
  β i' (g⁻¹ * σ * g) = 1 ∧ z₀ ∈ Subgroup.zpowers (β i σ)
variable [Fintype G] [Fintype H]
def ex (β : Fin 2 → G → H) (φ : Fin 2 × H × G → ℚ) (m : H → ℚ) (g : G) : ℚ := ∑ y, φ y * m ((β y.1 (g * y.2.2⁻¹))⁻¹ * y.2.1)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (lg : ℂ_[p] → ℂ_[p]) (ι : F →+* ℂ_[p])
def UnitLogarithmAnnihilator (β : (F ≃ₐ[ℚ] F) → H) : Submodule ℂ_[p] (H → ℂ_[p]) := ⨅ (ε : (𝓞 F)ˣ) (x : H), LinearMap.ker (∑ g : F ≃ₐ[ℚ] F, lg (ι (g ((ε : 𝓞 F) : F))) • LinearMap.proj ((β g)⁻¹ * x) : (H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def bc (M : Submodule ℚ (H → ℚ)) : Submodule ℂ_[p] (H → ℂ_[p]) := Submodule.span _ ((fun (m : H → ℚ) x => ((m x : ℚ) : ℂ_[p])) '' M)
def LeopoldtForFixedNormOneUnits (W : Set (F ≃ₐ[ℚ] F)) (d : F ≃ₐ[ℚ] F) : Prop := ∀ (r : ℕ) (ε : Fin r → (𝓞 F)ˣ) (L : Fin r → (F ≃ₐ[ℚ] F) → ℂ_[p]), (∀ i g, L i g = lg (ι (g ((ε i : 𝓞 F) : F)))) →
  (∀ i g, (∀ w ∈ W, L i (g * w) = L i g) ∧ ∑ e ∈ Finset.range p, L i (g * d ^ e) = 0) → LinearIndependent ℚ L → LinearIndependent ℂ_[p] L
end
def ForallFieldLogarithmData (T : ∀ (p : ℕ) [Fact p.Prime] (F H : Type) [Field F] [NumberField F] [Group H] [Fintype H], (ℂ_[p] → ℂ_[p]) → (F →+* ℂ_[p]) → (F ≃ₐ[ℚ] F) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F H : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Group H] [Fintype H] lg ι (c : F ≃ₐ[ℚ] F), IsPadicLogOnNormOne lg → IsComplexConjugationMap c → T p F H lg ι c
def MinkowskiUnitExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (c : F ≃ₐ[ℚ] F), IsComplexConjugationMap c → ∃ ε : (𝓞 F)ˣ, ∀ a : (F ≃ₐ[ℚ] F) → ℤ,
  IsOfFinOrder (∏ g : F ≃ₐ[ℚ] F, g ((ε : 𝓞 F) : F) ^ a g) ↔ ∃ k, ∀ g, a g + a (g * c) = k
def FullSideAnnihilator : Prop := ForallFieldLogarithmData fun p _ _ H _ _ _ _ lg ι c => ∀ (β : _ → H) d, IsSide₂ ⊤ ∅ β → β d ∈ Subgroup.center H → orderOf (β d) = p → LeopoldtForFixedNormOneUnits lg ι {g | β g = 1} d → ∀ M ≤ TranslateSumZeroFunctions₂ ℚ p (β d), (∀ g, M.map (lt ℚ (β g)) ≤ M) →
  finrank ℂ_[p] ↥(bc M ⊓ UnitLogarithmAnnihilator lg ι β) + finrank ℚ ↥(M ⊓ (lt ℚ (β c)).eqLocus 1) = finrank ℚ M
def ZeroBlockCodimension : Prop := ∀ (p : ℕ) (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H] (V : Fin 2 → Subgroup G) (β : Fin 2 → G → H) (c : G) (z z₀ : H) (δ : Fin 2 → ℚ), c * c = 1 → (∀ i, IsSide₂ (V i) ∅ (β i)) →
  SidesDisjoint V β z z₀ → orderOf z₀ = p → (Subgroup.zpowers z₀).Normal → ∀ M : Fin 2 → Submodule ℚ (H → ℚ), (∀ i, M i ≤ TranslateSumZeroFunctions₂ ℚ p z₀ ∧ (∀ t ∈ V i, (M i).map (lt ℚ (β i t)) ≤ M i) ∧ 0 ≤ δ i ∧ 2 * δ i ≤ 1 ∧
    ∀ y, y⁻¹ * c * y ∈ V i → FixesProportionAtLeast (β i '' V i) (M i) (β i (y⁻¹ * c * y)) (δ i)) → ∀ P ≤ M 0 ⊓ M 1, ∀ Φ : Submodule ℚ (Fin 2 × H × G → ℚ), (∀ φ ∈ Φ, ∀ m ∈ P, ∃ k, ∀ g, ex β φ m g + ex β φ m (g * c) = k) →
      (∑ i, min 2 ((V i).index : ℚ) * δ i) * finrank ℚ P + finrank ℚ Φ ≤ Fintype.card (Fin 2 × H × G)
def KummerRankStatement : Prop := ForallFieldLogarithmData fun p _ F H _ _ _ _ lg ι c => LogarithmMatrixZeroBlockBound p → ∀ (β : Fin 2 → _ → H) (M : Submodule ℚ (H → ℚ)) (v : ℚ), 0 ≤ v → (∀ P ≤ M, ∀ Φ : Submodule ℚ (Fin 2 × H × (F ≃ₐ[ℚ] F) → ℚ),
  (∀ φ ∈ Φ, ∀ m ∈ P, ∃ k, ∀ g, ex β φ m g + ex β φ m (g * c) = k) → v * finrank ℚ P + finrank ℚ Φ ≤ Fintype.card (Fin 2 × H × (F ≃ₐ[ℚ] F))) →
  (1 + v) * finrank ℂ_[p] ↥(bc M ⊓ UnitLogarithmAnnihilator lg ι (β 0) ⊓ UnitLogarithmAnnihilator lg ι (β 1)) ≤ finrank ℚ M
def HS : Prop := ∀ (p : ℕ) [Fact p.Prime] (n n' j s : ℕ) (A : Subgroup (FiniteLevelHeisenbergGroup p n n' j s)) (γ z₀ : FiniteLevelHeisenbergGroup p n n' j s), p ≠ 2 → Odd n → Odd n' → GeneratesLastUnitStep γ → z₀ = ⟨0, 0, p ^ (j - 1), 1⟩ → z₀ ≠ 1 →
  (∃ x ∈ A, ∃ y ∈ A, x.u = 1 ∧ y.u = 1 ∧ z₀ ∈ Subgroup.zpowers ⁅x, y⁆) → ∃ δ : ℚ, 1 / 3 ≤ δ ∧ δ < 1 / 2 ∧ ∀ c ∈ A, c * c = 1 → FixesProportionAtLeast A (TranslateSumZeroFunctions₂ ℚ p z₀) c δ ∧ (c ≠ 1 →
    ∃ M ≤ TranslateSumZeroFunctions₂ ℚ p γ ⊓ TranslateSumZeroFunctions₂ ℚ p z₀, M ≠ ⊥ ∧ (∀ a ∈ A, M.map (lt ℚ a) ≤ M) ∧ finrank ℚ ↥(M ⊓ (lt ℚ c).eqLocus 1) = δ * finrank ℚ M) ∧
      finrank ℚ (TranslateSumZeroFunctions₂ ℚ p γ) ≤ 2 * finrank ℚ ↥(TranslateSumZeroFunctions₂ ℚ p γ ⊓ (lt ℚ c).eqLocus 1)
def FiniteLevelConclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] lg (ι : F →+* ℂ_[p]) (n n' j s : ℕ) (V : Fin 2 → Subgroup (F ≃ₐ[ℚ] F)) (β : Fin 2 → _ → FiniteLevelHeisenbergGroup p n n' j s) γ z₀,
  p ≠ 2 → LogarithmMatrixZeroBlockBound p → IsPadicLogOnNormOne lg → Odd n → Odd n' → GeneratesLastUnitStep γ → z₀ = ⟨0, 0, p ^ (j - 1), 1⟩ → z₀ ≠ 1 → V 0 = ⊤ → SidesDisjoint V β ⟨0, 0, 1, 1⟩ z₀ → (∀ i, IsSide₂ (V i) ∅ (β i) ∧
    (∃ x ∈ V i, ∃ y ∈ V i, (β i x).u = 1 ∧ (β i y).u = 1 ∧ z₀ ∈ Subgroup.zpowers ⁅β i x, β i y⁆) ∧ (V i = ⊤ → ∃ d, β i d = γ ∧ LeopoldtForFixedNormOneUnits lg ι {g | β i g = 1} d)) →
  2 * finrank ℂ_[p] ↥(TranslateSumZeroFunctions₂ ℂ_[p] p γ ⊓ UnitLogarithmAnnihilator lg ι (β 0) ⊓ UnitLogarithmAnnihilator lg ι (β 1)) < finrank ℚ (TranslateSumZeroFunctions₂ ℚ p γ)
def ForallPrimesAndRationalAlgebras (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω], p ≠ 2 → T p Ω
def A2 : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ lg, IsPadicLogOnNormOne lg → ∃ a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p], IsAdditiveCharacterType a ∧ ∀ (F : IntermediateField ℚ Ω) [NumberField F] f (τ : (F →+* ℂ_[p]) → Ω →+* ℂ_[p]) (ε : (𝓞 F)ˣ),
  IsFiniteRankAdditiveMap F.fixingSubgroup f → (∀ σ (x : F), τ σ x = σ x) → ∑ σ : F →+* ℂ_[p], a f (τ σ) * lg (σ ((ε : 𝓞 F) : F)) = 0
def FourthKummerCharacterStatement : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ U : OpenSubgroup (Ω ≃ₐ[ℚ] Ω), {φ : U →ₜ* Multiplicative (ZMod p) | ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g : U, g.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → φ g = 1}.Finite
def WeightMapOnInertiaAwayFromP : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenSubgroup (Ω ≃ₐ[ℚ] Ω)) (q : Ideal (𝓞 Ω)) (f : U → ℚ_[p]) (m : ℕ), q.IsMaximal → (p : 𝓞 Ω) ∉ q → Continuous f → 2 ≤ m →
  (∀ g h : U, g.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → (h.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → f (g * h) = f g + f h) ∧ (h.1 • q = q → f (h * g * h⁻¹) = ((cy p ℚ Ω h : ℤ_[p]) : ℚ_[p]) ^ m * f g)) → ∀ g : U, g.1 ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → f g = 0
def CompactModuleFiniteEigenvalues : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Group X] [TopologicalSpace X] [Pf X] (t : X →ₜ* X) (S : Set X), t '' S = S → (∀ U : OpenNormalSubgroup X, ∃ k, ∀ x, ∃ y, t^[p ^ k] x * (y * x * y⁻¹)⁻¹ ∈ U) →
  {φ : X →ₜ* Multiplicative (ZMod p) | (∀ x, φ (t x) = φ x) ∧ ∀ x ∈ S, φ x = 1}.Finite → ∀ E : Set ℂ_[p], E = {e | ∃ f : X → ℂ_[p], IsFiniteRankAdditiveMap ⊤ f ∧ f ≠ 0 ∧ (∀ x ∈ S, f x = 0) ∧ ∀ x, f (t x) = e * f x} →
  (∃ e ∉ E, ‖e - 1‖ < 1 ∧ IsAlgebraic ℚ_[p] e) → E.Finite
def LocallyTrivialCyclotomicMaps : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), ∀ d ∈ U, ¬ IsOfFinOrder (cy p ℚ Ω d) → {e : ℂ_[p] | ∃ f : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) → ℂ_[p], IsFiniteRankAdditiveMap ⊤ f ∧ f ≠ 0 ∧
  (∀ (w : Ideal (𝓞 Ω)) g, w.IsMaximal → ((p : 𝓞 Ω) ∈ w ∧ g.1 • w = w ∨ g.1 ∈ w.inertia (Ω ≃ₐ[ℚ] Ω)) → f g = 0) ∧ ∀ g g', g'.1 = d * g.1 * d⁻¹ → f g' = e * f g}.Finite
def KummerCharacterStatement₂ : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)) lg (ι : Ω →+* ℂ_[p]), IsPadicLogOnNormOne lg → ∃ r₀, ∀ r ≥ r₀, ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (e : F →+* Ω) (ϱ : (Ω ≃ₐ[ℚ] Ω) →* (F ≃ₐ[ℚ] F)), (∀ g x, e (ϱ g x) = g (e x)) → ∀ d ∈ U,
  PadicInt.toZModPow r (cy p ℚ Ω d : ℤ_[p]) = 1 → LeopoldtForFixedNormOneUnits lg (ι.comp e) (ϱ '' {g ∈ U | PadicInt.toZModPow (r + 1) (cy p ℚ Ω g : ℤ_[p]) = 1}) (ϱ d)
def CocyclesGiveTwoSidedKilledVectors : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (Γ H : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] [Group H] [Fintype H] (π : Γ →* H) (V : Fin 2 → Subgroup (Ω ≃ₐ[ℚ] Ω)) (b : Fin 2 → (Ω ≃ₐ[ℚ] Ω) → Γ) lg (ι : Ω →+* ℂ_[p]) w d
  (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (e : F →+* Ω) (ϱ : (Ω ≃ₐ[ℚ] Ω) →* (F ≃ₐ[ℚ] F)) (β : Fin 2 → (F ≃ₐ[ℚ] F) → H), (∀ g x, e (ϱ g x) = g (e x)) → IsPadicLogOnNormOne lg → IsPlaceOfEmbedding₃ ι w → d • w = w → π (b 0 d) ∈ Subgroup.center H → Dense (Subgroup.closure (⋃ i, Set.range (b i)) : Set Γ) → IsLocallyConstant π →
  (∀ i, IsSide₂ (V i) {g | g • w = w} (b i) ∧ Continuous (b i) ∧ ϱ.ker ≤ V i ∧ ∀ g, π (b i g) = β i (ϱ g) ∧ g⁻¹ * d * g ∈ V i ∧ (g • w = w → b i g = b 0 g)) →
  finrank ℚ_[p] (ContinuousCocycles₂ π (TranslateSumZeroFunctions₂ ℚ_[p] p (π (b 0 d)))) ≤ finrank ℚ (TranslateSumZeroFunctions₂ ℚ p (π (b 0 d))) + finrank ℂ_[p] ↥(TranslateSumZeroFunctions₂ ℂ_[p] p (π (b 0 d)) ⊓ UnitLogarithmAnnihilator lg (ι.comp e) (β 0) ⊓ UnitLogarithmAnnihilator lg (ι.comp e) (β 1))
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (la : Γ →* ℤ_[p]ˣ) (V : Fin 2 → Subgroup (Ω ≃ₐ[ℚ] Ω)) (b : Fin 2 → (Ω ≃ₐ[ℚ] Ω) → Γ) (w : Ideal (𝓞 Ω))
def IsTwoSides : Prop := w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w ∧ V 0 = ⊤ ∧ (∀ i, IsSide₂ (V i) {g | g • w = w} (b i) ∧ Continuous (b i)) ∧ (∀ g, la (b 0 g) = (cy p ℚ Ω g)⁻¹ ∧ (g • w = w → b 1 g = b 0 g)) ∧
  (∃ U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω), ∀ g ∈ U, g ∈ V 1 ∧ la (b 1 g) = la (b 0 g)) ∧ (∀ t, (∀ g, la (b 1 (g * t)) = la (b 1 t) * la (b 1 g)) → t ∈ V 1) ∧ ∃ g, la (b 1 g) ≠ la (b 0 g)
end
def ForallGaloisMapPairsAndPrimes (T : ∀ (p : ℕ) [Fact p.Prime] (Ω Γ : Type) [Field Ω] [Algebra ℚ Ω] [Group Γ] [TopologicalSpace Γ], (Γ →* ℤ_[p]ˣ) → (Fin 2 → Subgroup (Ω ≃ₐ[ℚ] Ω)) → (Fin 2 → (Ω ≃ₐ[ℚ] Ω) → Γ) → Ideal (𝓞 Ω) → Prop) : Prop :=
  ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] (la : Γ →* ℤ_[p]ˣ) V b w, Continuous la → IsTwoSides la V b w → T p Ω Γ la V b w
def SmallGroupReduction : Prop := ForallGaloisMapPairsAndPrimes fun p _ Ω _ _ _ _ _ la V b w => ∀ ν, IsWeightedWordExpansion (fun i => 2 * i + 3) la ν → ∃ (Γ' : Type) (_ : Group Γ') (_ : TopologicalSpace Γ') (_ : Pf Γ') (la' : Γ' →* ℤ_[p]ˣ) (ν' : _) (b' : Fin 2 → (Ω ≃ₐ[ℚ] Ω) → Γ'),
  Continuous la' ∧ IsTwoSides la' V b' w ∧ IsWeightedWordExpansion (fun i => 2 * i + 3) la' ν' ∧ FinitelyManyOrderPCharactersOnOpen Γ' p ∧ Dense (Subgroup.closure (⋃ i, Set.range (b' i)) : Set Γ') ∧ ∀ l g, ν' l (b' 0 g) = ν l (b 0 g)
def SU : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] (la : Γ →* ℤ_[p]ˣ) ν (i i' : ℕ), p ≠ 2 → Continuous la → IsWeightedWordExpansion (fun i => 2 * i + 3) la ν → i ≠ i' → (∃ g, ¬ IsOfFinOrder (la g)) →
  (∃ i₀, ∀ l ≥ i₀, ∃ g, la g = 1 ∧ ν [l] g ≠ 0) → ∃ (h : Γ →* PadicHeisenbergGroup p (2 * i + 3) (2 * i' + 3)) (e : ℕ), HeisenbergValuedMapCondition h ∧ HasEnoughAlgebraicCocycles h ∧ ∀ g, (h g).u = la g ∧ (h g).a = p ^ e * ν [i] g ∧ (h g).b = p ^ e * ν [i'] g
def ForallTwoSides (T : ∀ (p : ℕ) [Fact p.Prime] (n n' : ℕ) (Ω Γ : Type) [Field Ω] [Algebra ℚ Ω] [Group Γ] [TopologicalSpace Γ], (Γ →* PadicHeisenbergGroup p n n') → (Fin 2 → Subgroup (Ω ≃ₐ[ℚ] Ω)) → (Fin 2 → (Ω ≃ₐ[ℚ] Ω) → Γ) → Prop) : Prop :=
  ForallGaloisMapPairsAndPrimes fun p _ Ω Γ _ _ _ _ la V b w => ∀ n n' (h : Γ →* PadicHeisenbergGroup p n n'), n ≠ n' → n ≡ 1 [MOD p - 1] → n' ≡ 1 [MOD p - 1] → HeisenbergValuedMapCondition h → (∀ g, (h g).u = la g) →
    (∃ g g', g • w = w ∧ g' • w = w ∧ cy p ℚ Ω g = 1 ∧ cy p ℚ Ω g' = 1 ∧ (h (b 0 g)).a ≠ 0 ∧ (h (b 0 g')).b ≠ 0) → T p n n' Ω Γ h V b
def SidesDisjointStatement : Prop := ForallTwoSides fun p _ _ _ _ _ _ _ _ _ h V b => ∃ j₀, ∀ j ≥ j₀, ∀ s z₀, z₀ = ⟨0, 0, p ^ (j - 1), 1⟩ → SidesDisjoint V (fun i g => rd j s (h (b i g))) ⟨0, 0, 1, 1⟩ z₀ ∧
  ∀ i, ∃ x ∈ V i, ∃ y ∈ V i, (h (b i x)).u = 1 ∧ (h (b i y)).u = 1 ∧ z₀ ∈ Subgroup.zpowers ⁅rd j s (h (b i x)), rd j s (h (b i y))⁆
def KummerCoreStatement : Prop := ForallTwoSides fun p _ _ _ _ Γ _ _ _ _ h _ b => LogarithmMatrixZeroBlockBound p → FinitelyManyOrderPCharactersOnOpen Γ p → HasEnoughAlgebraicCocycles h → ¬ Dense (Subgroup.closure (⋃ i, Set.range (b i)) : Set Γ)
def E1 : Prop := ForallGaloisMapPairsAndPrimes fun p _ _ _ _ _ _ _ la _ b _ => ∀ ν, LogarithmMatrixZeroBlockBound p → IsWeightedWordExpansion (fun i => 2 * i + 3) la ν → ¬ OddWeightCharactersNonzero fun i g => ν [i] (b 0 g⁻¹)
def OfE : Prop := (FirstKummerCharacterStatement → HeisenbergReductionStatement → SecondKummerCharacterStatement ∧ ThirdKummerCharacterStatement) ∧ (HeisenbergReductionStatement → LengthGrowsAsDimension → SecondKummerCharacterStatement → ThirdKummerCharacterStatement → ThreeHalvesStatement) ∧ (MinkowskiUnitExists → FullSideAnnihilator ∧ KummerRankStatement) ∧ (HeisenbergReductionStatement → FullSideAnnihilator → ZeroBlockCodimension → KummerRankStatement → HS → FiniteLevelConclusion) ∧ (A2 → CocyclesGiveTwoSidedKilledVectors) ∧ (FourthKummerCharacterStatement → CompactModuleFiniteEigenvalues → LocallyTrivialCyclotomicMaps) ∧ (LocallyTrivialCyclotomicMaps → KummerCharacterStatement₂) ∧ (FourthKummerCharacterStatement → WeightMapOnInertiaAwayFromP → SmallGroupReduction) ∧
  (HeisenbergReductionStatement → ThreeHalvesStatement → FiniteLevelConclusion → KummerCharacterStatement₂ → CocyclesGiveTwoSidedKilledVectors → SidesDisjointStatement → KummerCoreStatement) ∧ (SmallGroupReduction → SU → KummerCoreStatement → E1) ∧ (E1 → ExponentsAgree)
end ProPGrothendieck.KummerCharacters₂.E
