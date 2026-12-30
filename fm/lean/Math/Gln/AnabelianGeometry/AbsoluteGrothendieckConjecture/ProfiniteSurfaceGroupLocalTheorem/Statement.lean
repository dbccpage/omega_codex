import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightFreeStatement

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
noncomputable section

abbrev tp {F : Type} [Group F] {g : ℕ} (α : Fin g → F) : Fin g → (⊤ : Subgroup F) :=
  fun i : Fin g => ⟨α i, Subgroup.mem_top (α i)⟩

variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
def H2E (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  ∀ (e : E) (l l' : π.ker → ℤ_[p]), IsHom p ⊤ l → IsHom p ⊤ l' →
    AbsoluteGrothendieck.SecondMomentModules.om p a b (fun z : π.ker => l (MulAut.conjNormal e z)) (fun z : π.ker => l' (MulAut.conjNormal e z)) =
      ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * AbsoluteGrothendieck.SecondMomentModules.om p a b l l'
def OvI (π : E →* Γ) (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) : Prop :=
  IsOpen (Γ3 : Set (padicAbsGaloisGroup p)) ∧ Γ3 ≤ Γ ∧ ∃ s : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* E, Continuous s ∧
    (∀ σ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∧
    ∀ (σ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3) (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹
def HasHodgeTateJetsSection (π : E →* Γ) : Prop :=
  ∃ (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker), OvI p π Γ3 ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
def HasHodgeTateJetsSectionG1 (π : E →* Γ) : Prop :=
  ∃ (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker), OvI p π Γ3 ρ ∧
    openSubgroupHomologyHodgeTate p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3) π.ker ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
def Sct (π : E →* Γ) {G3 : Subgroup (padicAbsGaloisGroup p)} (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker) : Prop :=
  Continuous s ∧ (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) ∧
  ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹
def HasOpenHodgeTateSection (π : E →* Γ) : Prop :=
  ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut π.ker)
    (ρ : H3 →* MulAut π.ker), Sct p π s ρ3 ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ openSubgroupHomologyHodgeTate p H3 π.ker ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
end

abbrev ExtensionCondition : Type 1 := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E],
  (E →* Γ) → Prop
abbrev cG : ExtensionCondition p := fun _ _ _ _ _ π => HasHodgeTateJetsSectionG1 p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nil π.ker)
abbrev cW : ExtensionCondition p := fun _ _ _ _ _ π => CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ HasHodgeTateJetsSection p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nil π.ker)
abbrev cS : ExtensionCondition p := fun _ _ _ _ _ π => HasOpenHodgeTateSection p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nil π.ker)
abbrev cC (g : ℕ) : ExtensionCondition p := fun _ _ _ _ _ π => CrossedProductExtension.IsCurveE p π.ker.subtype π (nil π.ker) g

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Lev (C : ExtensionCondition p) (π : E →* Γ) (U : Subgroup π.ker) : Prop :=
  ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker), Quo p π U EU π1 Q q ∧ C Γ1 E1 π1
def Cof (C : ExtensionCondition p) (π : E →* Γ) : Prop :=
  ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ Lev p C π U
end

def ProPLocalTheorem (C : ExtensionCondition p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → H2E p π a b → C Γ E π → cC p g Γ E π
def ProPLocalConverse (C : ExtensionCondition p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → cC p g Γ E π → H2E p π a b ∧ C Γ E π
def CompleteCurveProPIsomorphisms : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g : ℕ) (x : Fin 0 → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin 0 → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' : ℕ) (x' : Fin 0 → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin 0 → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (φ : F ≃* F'), ProPCurveIsomorphisms.IsCurveW p ρ1 x g M b S π a ε → ProPCurveIsomorphisms.IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → 2 ≤ g → 2 ≤ g' →
    Continuous φ → ProPCurveIsomorphisms.IsOpenOuterEquivariant p σ ρ1 ρ1' φ →
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), ProPCurveIsomorphisms.Semi p σ ψ ∧ ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), ProPCurveIsomorphisms.Semi p σ ψ → ProPCurveIsomorphisms.Ind π π' ψ Ψ φ →
      ProPCurveIsomorphisms.Semi p σ ψ1 → ProPCurveIsomorphisms.Ind π π' ψ1 Ψ1 φ → ∀ z : ProPCurveIsomorphisms.KernelFixedField₃ π, Ψ z = Ψ1 z
def CompleteCurveDescent : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g : ℕ) (x : Fin 0 → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin 0 → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (Γ : Type) [Group Γ] (pr : Γ →* padicAbsGaloisGroup p) (κ : Γ →* MulAut F), ProPCurveIsomorphisms.IsCurveW p ρ1 x g M b S π a ε →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    (∀ e : Γ, Continuous (κ e) ∧ ProPCurveIsomorphisms.IsOpenOuterEquivariant p (pr e) ρ1 ρ1 (κ e)) →
    ∃ ac : Γ →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ π),
      (∀ e : Γ, ∃ (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M),
        ProPCurveIsomorphisms.Semi p (pr e) ψ ∧ ProPCurveIsomorphisms.Ind π π ψ Ψ (κ e)) ∧
      (∀ (e : Γ) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), ProPCurveIsomorphisms.Semi p (pr e) ψ →
        ProPCurveIsomorphisms.Ind π π ψ Ψ (κ e) → ∀ z : ProPCurveIsomorphisms.KernelFixedField₃ π, ((ac e z : ProPCurveIsomorphisms.KernelFixedField₃ π) : AlgebraicClosure M) = Ψ z) ∧
      (Continuous (fun q : G1 × F => ρ1 q.1 q.2) → ∀ z : ProPCurveIsomorphisms.KernelFixedField₃ π, ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
        IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (e : Γ) (τ : G1) (u : F), u ∈ N → pr e ∈ U →
          pr e = τ → (∀ y : F, κ e y = u * ρ1 τ y * u⁻¹) → ac e z = z)

omit [Fact p.Prime] in
def OpenSubgroupIsSurfaceGroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F) (U : Subgroup F),
    1 ≤ g → PreAll α β (nil F) → IsOpen (U : Set F) →
    ∃ α1 β1 : Fin (U.index * (g - 1) + 1) → U, PreAll α1 β1 (nil U) ∧
      ∀ (l : ℕ) [Fact l.Prime] (m m' : F → ℤ_[l]), IsHom l ⊤ m → IsHom l ⊤ m' →
        AbsoluteGrothendieck.SecondMomentModules.om l α1 β1 m m' = (U.index : ℤ_[l]) * AbsoluteGrothendieck.SecondMomentModules.om l (tp α) (tp β) m m'
def FaithfulActionStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1),
    2 ≤ g → PreAll α β (nil F) → IsOpen (U : Set F) → U.Normal → Up p U q →
    ∀ s : F, (∀ u u' : U, (u' : F) = s * u * s⁻¹ → q u' = q u) → s ∈ U
def SecondHomologyConditionTransfer : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (U : Subgroup π.ker) (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [CompactSpace E1] [T2Space E1]
    [TotallyDisconnectedSpace E1]
    (π1 : E1 →* Γ1) (Q : EU →* E1) (q : U →* π1.ker) (g1 : ℕ) (a b : Fin g1 → (⊤ : Subgroup π1.ker)),
    Continuous π → 2 ≤ g → PreAll α β (nil π.ker) → IsOpen (U : Set π.ker) → Quo p π U EU π1 Q q →
    SurfSys p ⊤ g1 a b → (H2E p π (tp α) (tp β) → H2E p π1 a b) ∧ (EU = ⊤ → H2E p π1 a b → H2E p π (tp α) (tp β))
def SameGenusQuotientIsWhole : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : GaM M →* F) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → F),
    Continuous ρ → Function.Surjective ρ → (∀ γ : GaM M, InAll (∅ : Finset (Place (Qb p) M)) γ → ρ γ = 1) →
    PreAll α β (nil F) → ∀ γ : GaM M, ρ γ = 1 → InAll (∅ : Finset (Place (Qb p) M)) γ
def CoreStatement₂ : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → PreAll α β (nil π.ker) →
    (∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ Lev p (cC p (U.index * (g - 1) + 1)) π U) →
    IsQuotE p π.ker.subtype π (nil π.ker) g True
def P2 (C : ExtensionCondition p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → PreAll α β (nil π.ker) →
    H2E p π (tp α) (tp β) → Cof p C π → IsQuotE p π.ker.subtype π (nil π.ker) g True
def Conv (C : ExtensionCondition p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → IsQuotE p π.ker.subtype π (nil π.ker) g True →
    (∃ α β : Fin g → π.ker, PreAll α β (nil π.ker)) ∧
    (∀ α β : Fin g → π.ker, PreAll α β (nil π.ker) → H2E p π (tp α) (tp β)) ∧
    (∀ U : Subgroup π.ker, IsOpenNormalInExtension p π U → Lev p C π U) ∧ Cof p C π
def ProfiniteLocalCriterion (C : ExtensionCondition p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g →
    ((∃ α β : Fin g → π.ker, PreAll α β (nil π.ker) ∧ H2E p π (tp α) (tp β) ∧ Cof p C π) ↔
      IsQuotE p π.ker.subtype π (nil π.ker) g True)
def Inst (C : ExtensionCondition p) : Prop := p ≠ 2 → (∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (a : Γ →* RingAut M), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → CurveGroupType.Mod p (nil (Place (Qb p) M)) a → 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → π.ker)
      (ρ : GaM M →* π.ker) (ε : ℕ+ → Qb p) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      Continuous π ∧ Function.Surjective π ∧ CurveGroupType.IsUnramifiedOutsideGroup (∅ : Finset (Place (Qb p) M)) ρ ∧
      IsQuotW p π.ker.subtype π (nil π.ker) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M (nil (Place (Qb p) M)) ∅ ρ a ε Φ ∧
      PreAll α β (nil π.ker) ∧ H2E p π (tp α) (tp β) ∧ Cof p C π) ∧
    ∀ g : ℕ, 2 ≤ g → ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker),
      IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ PreAll α β (nil π.ker) ∧
      H2E p π (tp α) (tp β) ∧ Cof p C π

def Sur_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1),
    2 ≤ g → PreAll α β (nil F) → IsOpen (U : Set F) → Up p U q →
    ∃ a b : Fin (U.index * (g - 1) + 1) → (⊤ : Subgroup F1), SurfSys p ⊤ (U.index * (g - 1) + 1) a b
def Cmp_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : F →* RingAut KK) (af : F1 →* RingAut KK),
    2 ≤ g → PreAll α β (nil F) → IsOpen (U : Set F) → U.Normal → Up p U q → Lin (Qb p) ac →
    (∀ u : U, ac u = af (q u)) → IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil F1) (U.index * (g - 1) + 1) → IsGaloisTowerRamifiedAtCusps (Qb p) ac (QuotientKernel q) (nil F) g
def Tr_Cut : Prop := p ≠ 2 → ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (g1 : ℕ) (a b : Fin g1 → (⊤ : Subgroup F1))
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : F1 →* RingAut KK) (KK' : Type) [Field KK'] [Algebra (Qb p) KK']
    (af' : F1 →* RingAut KK')
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (pr : D →* padicAbsGaloisGroup p)
    (Φ : D →* RingAut KK) (Φ' : D →* RingAut KK') (κ : D →* MulAut F1) (σ : padicAbsGaloisGroup p) (φ : MulAut F1),
    ProP p F1 → SurfSys p ⊤ g1 a b → IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil F1) g1 → IsGaloisTowerRamifiedAtCusps (Qb p) af' ⊥ (nil F1) g1 →
    IsArithmeticSemilinearAction p af pr Φ → IsArithmeticSemilinearAction p af' pr Φ' →
    (∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f) ∧ Φ' d * af' f * (Φ' d)⁻¹ = af' (κ d f)) →
    Continuous φ → (∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ d : D, pr d ∈ W →
      ∃ d' : D, pr d' = σ * pr d * σ⁻¹ ∧ ∀ f : F1, φ (κ d f) = κ d' (φ f)) →
    ∃! θ : KK ≃+* KK', ProPCurveIsomorphisms.Semi p σ θ ∧ ∀ (f : F1) (z : KK), θ (af f z) = af' (φ f) (θ z)
def Sec_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → cC p g Γ E π → HasOpenHodgeTateSection p π
def Lvl_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (U : Subgroup π.ker) (EU : Subgroup E), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → PreAll α β (nil π.ker) →
    IsQuotE p π.ker.subtype π (nil π.ker) g True → IsOpenNormalInExtension p π U → IsOpen (EU : Set E) →
    (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) →
    ∃ (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker), Quo p π U EU π1 Q q ∧ cC p (U.index * (g - 1) + 1) Γ1 E1 π1

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
