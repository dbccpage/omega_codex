import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsProPSurfacePresentation {Γ : Type} [Group Γ] [TopologicalSpace Γ] (g : ℕ) (a b : Fin g → (⊤ : Subgroup Γ)) : Prop :=
  (List.ofFn fun i : Fin g => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P,
      (List.ofFn fun i : Fin g => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 →
      ∃! t : (⊤ : Subgroup Γ) →* P, IsLocallyConstant t ∧ (∀ i : Fin g, t (a i) = α i) ∧ ∀ i : Fin g, t (b i) = β i

def Quo {F Γ : Type} [Group F] [TopologicalSpace F] [Group Γ] [TopologicalSpace Γ] (V N : Subgroup F)
    (π : V →* Γ) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ∀ v : V, π v = 1 ↔ (v : F) ∈ N

def IsProPSurfaceQuotient {F : Type} [Group F] [TopologicalSpace F] (V N : Subgroup F) (g : ℕ) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ)
    (_ : T2Space Γ) (_ : TotallyDisconnectedSpace Γ) (π : V →* Γ) (a b : Fin g → (⊤ : Subgroup Γ)), Quo V N π ∧ IsProPSurfacePresentation p g a b

def IsContinuousHomKilling {F : Type} [Group F] [TopologicalSpace F] (V N : Subgroup F) (l : F → ℤ_[p]) : Prop :=
  IsHom p V l ∧ ∀ y ∈ N, l y = 0

def FreeQuotientIsSurfaceGroup : Prop := ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
    [TotallyDisconnectedSpace Φ] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ]
    (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ)) (q : Φ →* Γ) (β₀ : Φ → ZMod p), ProP p Φ → FreeSys p ⊤ d x →
    Continuous q → Function.Surjective q → (∀ l : Φ → ℤ_[p], IsHom p ⊤ l → ∀ r ∈ q.ker, l r = 0) →
    (∀ (U : Subgroup Φ) [U.Normal], IsOpen (U : Set Φ) → q.ker ≤ U → DualityKoszulLatticeNorm.HasPoincareDualityClassAtLevel p q.ker β₀ U) →
    (∃ r ∈ q.ker, β₀ r ≠ 0) → ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup Γ)), 1 ≤ g ∧ IsProPSurfacePresentation p g a b

def IsLocallyConstantCharacter₂ {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (l : G → ZMod p) : Prop :=
  IsLocallyConstant (fun u : U => l u) ∧ ∀ y ∈ U, ∀ z ∈ U, l (y * z) = l y + l z
def TateLe {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (x : G) : Prop :=
  ∀ l : Fin 3 → G → ZMod p, (∀ i : Fin 3, IsLocallyConstantCharacter₂ p U (l i) ∧ ∀ y ∈ U, l i (x * y * x⁻¹) = l i y) →
    ∃ (c : Fin 3 → ZMod p) (μ : G → ZMod p), c ≠ 0 ∧ IsLocallyConstantCharacter₂ p U μ ∧
      ∀ y ∈ U, ∑ i : Fin 3, c i * l i y = ∑ j ∈ Finset.range p, μ (x ^ j * y * (x ^ j)⁻¹)

def AuxiliaryStatement₂ : Prop := p ≠ 2 → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (U : Subgroup G) (g : ℕ) (a b : Fin g → U) (x : G), ProP p G → OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p ⊤ U → SurfSys p U g a b → x ∉ U →
    (∀ y : G, y ∉ U → y ^ p ≠ 1) → TateLe p U x

def HasOpenStabilizers {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [Module (ZMod p) M]
    (r : Representation (ZMod p) G M) : Prop := ∀ m : M, IsOpen {y : G | r y m = m}

def HasFoxDerivativePresentation (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] : Prop :=
  ∃ (d : ℕ) (a : Fin d → Γ) (ρ : Fin d → MonoidAlgebra (ZMod p) Γ),
    (Subgroup.closure (Set.range a)).topologicalClosure = ⊤ ∧
    (∀ (M : Type) [AddCommGroup M] [Module (ZMod p) M] (r : Representation (ZMod p) Γ M), HasOpenStabilizers p r →
      ∀ m : Fin d → M, ∑ i : Fin d, r.asAlgebraHom (ρ i) (m i) = 0 ↔
        ∃ c : Γ → M, IsLocallyConstant c ∧ (∀ y z : Γ, c (y * z) = c y + r y (c z)) ∧ ∀ i : Fin d, c (a i) = m i) ∧
    ∀ (r : Representation (ZMod p) Γ (LocallyConstant Γ (ZMod p))),
      (∀ (z y : Γ) (f : LocallyConstant Γ (ZMod p)), r z f y = f (y * z)) →
      ∀ f : LocallyConstant Γ (ZMod p), ∃ φ : Fin d → LocallyConstant Γ (ZMod p),
        ∑ i : Fin d, r.asAlgebraHom (ρ i) (φ i) = f

def IdIsNormOfEndomorphism {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M] (U : Subgroup G) (x : G)
    (r : Representation (ZMod p) G M) : Prop :=
  ∃ e : Module.End (ZMod p) M, (∀ u ∈ U, e * r u = r u * e) ∧
    ∑ j ∈ Finset.range p, r (x ^ j) * e * r (x ^ j)⁻¹ = 1

abbrev ModuleClass (G : Type) [Group G] : Type 1 :=
  ∀ (M : Type) [AddCommGroup M] [Module (ZMod p) M], Representation (ZMod p) G M → Prop

def Thick {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (x : G) (T : ModuleClass p G) : Prop :=
  (∀ (M : Type) [AddCommGroup M] [Module (ZMod p) M] (r : Representation (ZMod p) G M), HasOpenStabilizers p r → IdIsNormOfEndomorphism p U x r →
    T M r) ∧
  ∀ (A B C : Type) [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C]
    [Module (ZMod p) C] (rA : Representation (ZMod p) G A) (rB : Representation (ZMod p) G B)
    (rC : Representation (ZMod p) G C) (i : A →ₗ[ZMod p] B) (π : B →ₗ[ZMod p] C), HasOpenStabilizers p rA → HasOpenStabilizers p rB → HasOpenStabilizers p rC →
    Function.Injective i → Function.Surjective π → Function.Exact i π →
    (∀ (y : G) (m : A), i (rA y m) = rB y (i m)) → (∀ (y : G) (m : B), π (rB y m) = rC y (π m)) →
    (T A rA → T B rB → T C rC) ∧ (T A rA → T C rC → T B rB) ∧ (T B rB → T C rC → T A rA)

def Fox_Cut : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup Γ)), ProP p Γ → SurfSys p ⊤ g a b → HasFoxDerivativePresentation p Γ
def Ten_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (U : Subgroup G) (x : G), ProP p G → OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p ⊤ U → HasFoxDerivativePresentation p U → x ∉ U → (∀ y : G, y ∉ U → y ^ p ≠ 1) →
    ∀ T : ModuleClass p G, Thick p U x T → T (ZMod p) (Representation.trivial (ZMod p) G (ZMod p))
def Sig_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (U : Subgroup G) (x : G), ProP p G → OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p ⊤ U → HasFoxDerivativePresentation p U → x ∉ U →
    ∃ T : ModuleClass p G, Thick p U x T ∧ (T (ZMod p) (Representation.trivial (ZMod p) G (ZMod p)) → TateLe p U x)

def Nrm_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (V W N N' : Subgroup F) (m : ℕ) (x : F), ProP p F → IsOpen (V : Set F) → OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p V W → 1 ≤ m →
    N ≤ W → N ≤ N' → N' ≤ V → (∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N) → IsProPSurfaceQuotient p W N (1 + p * m) → IsProPSurfaceQuotient p V N' (1 + m) →
    ¬ N' ≤ W → (∀ l : F → ℤ_[p], IsContinuousHomKilling p V N l → IsContinuousHomKilling p V N' l) → x ∈ V → x ∉ W →
    (∀ l : F → ℤ_[p], IsContinuousHomKilling p W N l → ∀ y ∈ W, (p : ℤ_[p]) ∣ ∑ j ∈ Finset.range p, l (x ^ j * y * (x ^ j)⁻¹)) ∧
    ∃ l : F → ℤ_[p], IsContinuousHomKilling p W N l ∧ ∃ y ∈ W, l (x * y * x⁻¹) ≠ l y

def Core_Cut : Prop := AuxiliaryStatement₂ p → Nrm_Cut p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (g n : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N : Subgroup F → Subgroup F), ProP p F → SurfSys p ⊤ g a b → 1 ≤ n →
    (∀ V : Subgroup F, IsOpen (V : Set F) → IsClosed (N V : Set F) ∧ N V ≤ V ∧
      (∀ t : F, (∀ y : F, t * y * t⁻¹ ∈ V ↔ y ∈ V) → ∀ y ∈ N V, t * y * t⁻¹ ∈ N V) ∧
      IsProPSurfaceQuotient p V (N V) (1 + V.index * n)) →
    (∀ W V : Subgroup F, IsOpen (W : Set F) → IsOpen (V : Set F) → N W ≤ V →
      N W ≤ N V ∧ ∀ l : F → ℤ_[p], IsContinuousHomKilling p V (N W) l → IsContinuousHomKilling p V (N V) l) → g ≤ 1 + n

end
end AbsoluteGrothendieck.UniformWeights
