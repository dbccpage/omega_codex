import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement

namespace AbsoluteGrothendieck.PuncturedLineInertia
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section

def TsenBaseNontrivialSolution : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (ι σ : Type) [Fintype ι] [Fintype σ]
    (f : ι → MvPolynomial σ k), Fintype.card ι < Fintype.card σ → (∀ i : ι, MvPolynomial.constantCoeff (f i) = 0) →
    ∃ x : σ → k, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (f i) = 0
def TsenTheorem : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (ι σ : Type) [Fintype ι] [Fintype σ] (e : ℕ)
    (f : ι → MvPolynomial σ M), 0 < e → e * Fintype.card ι < Fintype.card σ → (∀ i : ι, (f i).IsHomogeneous e) →
    ∃ x : σ → M, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (f i) = 0
def NormStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (E : Type) [Field E] [Algebra M E] [FiniteDimensional M E],
    Function.Surjective (Algebra.norm M : E → M)

variable (p : ℕ) [Fact p.Prime]

def H2ConditionOpenSubgroup : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (E : Type) [Field E] [Algebra M E] [FiniteDimensional M E] [IsGalois M E],
    IsPGroup p (E ≃ₐ[M] E) → ∀ c : (E ≃ₐ[M] E) → (E ≃ₐ[M] E) → E, (∀ σ τ : E ≃ₐ[M] E, c σ τ ≠ 0) →
    (∀ σ τ υ : E ≃ₐ[M] E, c σ τ * c (σ * τ) υ = σ (c τ υ) * c σ (τ * υ)) →
    ∃ b : (E ≃ₐ[M] E) → E, (∀ σ : E ≃ₐ[M] E, b σ ≠ 0) ∧ ∀ σ τ : E ≃ₐ[M] E, c σ τ * b (σ * τ) = b σ * σ (b τ)
def Cen {P Q : Type} [Group P] [Group Q] (q : P →* Q) : Prop :=
  Finite P ∧ IsPGroup p P ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center P ∧ Nat.card q.ker = p
def Proj (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] (q : P →* Q), Cen p q → ∀ t : F →* Q, IsLocallyConstant t →
    ∃ s : F →* P, IsLocallyConstant s ∧ ∀ y : F, q (s y) = t y
def LiftingStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M], Proj p (AbsoluteGrothendieck.ClassGroupPTorsion.GaM M)

def Gens {F ι : Type} [Group F] [TopologicalSpace F] (x : ι → F) : Prop :=
  ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i : ι, χ (x i) = 1) → χ = 1
def FreenessStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (m : ℕ) (x : Fin m → F),
    Proj p F → Gens p x → (∀ i : Fin m, ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      ∀ j : Fin m, χ (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) →
    FreeSys p (⊤ : Subgroup F) m fun i : Fin m => ⟨x i, Subgroup.mem_top _⟩
def MarkingTheorem : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (x : Fin n → F), ProP p F → Gens p x →
    (∀ (k : ℕ) (χ : F →* Multiplicative (ZMod (p ^ k))), IsLocallyConstant χ → χ (List.ofFn x).prod = 1) →
    ∃ x' : Fin n → F, (∀ c : Fin n, IsConj (x c) (x' c)) ∧ (List.ofFn x').prod = 1

def Eps (ε : ℕ → Qb p) : Prop := ∀ k : ℕ, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k
def ScalesUniformiserRootsAtPlace (ε : ℕ → Qb p) (O : ValuationSubring (RatFuncAlgClosure p)) (d : Option (Qb p)) (γ : RatFuncAbsGaloisGroup p) : Prop :=
  IsPlaceOverPoint₃ p O d ∧ Ine p O γ ∧ ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = un p d → γ r = cst p (ε k) * r

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
def Act1 (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) : Prop :=
  IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ Continuous (fun q : G1 × F => ρ1 q.1 q.2) ∧
  (∀ τ : padicInertiaSubgroup p, τ ∈ H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1) ∧
  ∀ (τ : H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = ρ τ
def IsPi {n : ℕ} (x : Fin n → F) (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p) : Prop :=
  Function.Injective d ∧ Continuous π ∧ Function.Surjective π ∧ (∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 ↔ FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ) ∧
  Eps p ε ∧ ∀ c : Fin n, ∃ (O : ValuationSubring (RatFuncAlgClosure p)) (γ : RatFuncAbsGaloisGroup p), ScalesUniformiserRootsAtPlace p ε O (d c) γ ∧ IsConj (π γ) (x c)
def IsLineW (ρ1 : G1 →* MulAut F) {n : ℕ} (x : Fin n → F) (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F)
    (ε : ℕ → Qb p) : Prop :=
  IsPi p x d π ε ∧ ∀ σ : G1, (∀ (c : Fin n) (a : Qb p), d c = some a → (σ : padicAbsGaloisGroup p) a = a) ∧
    ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, T (tt p) = tt p ∧ (∀ c : Qb p, T (cst p c) = cst p ((σ : padicAbsGaloisGroup p) c)) ∧
      ∀ γ γ' : RatFuncAbsGaloisGroup p, (∀ z : RatFuncAlgClosure p, γ' (T z) = T (γ z)) → π γ' = ρ1 σ (π γ)
theorem isLine1_iff (ρ1 : G1 →* MulAut F) {n : ℕ} (x : Fin n → F) :
    IsLine1 p ρ1 x ↔ ∃ (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p), IsLineW p ρ1 x d π ε := by
  constructor
  · rintro ⟨d, π, ε, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨d, π, ε, ⟨h1, h2, h3, h4, h6, fun c => ?_⟩, h5⟩
    obtain ⟨O, γ, a1, a2, a3, a4⟩ := h7 c
    exact ⟨O, γ, ⟨a1, a2, a4⟩, a3⟩
  · rintro ⟨d, π, ε, ⟨h1, h2, h3, h4, h6, h7⟩, h5⟩
    refine ⟨d, π, ε, h1, h2, h3, h4, h5, h6, fun c => ?_⟩
    obtain ⟨O, γ, ⟨a1, a2, a4⟩, a3⟩ := h7 c
    exact ⟨O, γ, a1, a2, a3, a4⟩
end

def PuncturedLineGroupType : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F)
    (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p), 3 ≤ n → IsPi p x d π ε →
    ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧ ∃ x' : Fin n → F, (∀ c : Fin n, IsConj (x c) (x' c)) ∧ MarkSys p α β x'
def PuncturedLineGroupMarked : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    3 ≤ n → Act1 p ρ1 ρ → IsLine1 p ρ1 x →
    ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧ ∃ x' : Fin n → F, (∀ c : Fin n, IsConj (x c) (x' c)) ∧ MarkSys p α β x' ∧
      Marked p ρ x' ∧ Ext p ρ1 ρ x' ∧ IsLine1 p ρ1 x'
def PuncturedLineGroupExists : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (n : ℕ) (d : Fin n → Option (Qb p)) (ε : ℕ → Qb p),
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 3 ≤ n → Function.Injective d →
    (∀ (σ : G1) (c : Fin n) (a : Qb p), d c = some a → (σ : padicAbsGaloisGroup p) a = a) → Eps p ε →
    ∃ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
      (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
      (x : Fin n → F) (π : RatFuncAbsGaloisGroup p →* F), Act1 p ρ1 ρ ∧ IsLineW p ρ1 x d π ε
def PuncturedLineGroupQuotient : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (F' : Type) [Group F'] [TopologicalSpace F']
    [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F']
    (ρ1 : G1 →* MulAut F) (ρ1' : G1 →* MulAut F') (n n' : ℕ) (x : Fin n → F) (x' : Fin n' → F')
    (d : Fin n → Option (Qb p)) (d' : Fin n' → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (π' : RatFuncAbsGaloisGroup p →* F') (ε ε' : ℕ → Qb p),
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → Continuous (fun q : G1 × F => ρ1 q.1 q.2) →
    Continuous (fun q : G1 × F' => ρ1' q.1 q.2) → IsLineW p ρ1 x d π ε → IsLineW p ρ1' x' d' π' ε' →
    Set.range d ⊆ Set.range d' →
    ∃ q : F' →* F, Continuous q ∧ Function.Surjective q ∧ (∀ γ : RatFuncAbsGaloisGroup p, q (π' γ) = π γ) ∧
      (∀ σ : G1, ∃ u : F, ∀ y : F', q (ρ1' σ y) = u * ρ1 σ (q y) * u⁻¹) ∧
      ∀ U : Subgroup F, IsOpen (U : Set F) → ∃ H : Subgroup (padicAbsGaloisGroup p), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
        ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∃ u ∈ U, ∀ y : F', q (ρ1' σ y) = u * ρ1 σ (q y) * u⁻¹
def LangStatement : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F),
    Act1 p ρ1 ρ → (∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤) →
    openSubgroupHomologyHodgeTate p H0 F ρ → HasHodgeTateHomology ρ1
def PuncturedLineHomologyHodgeTate : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (x : Fin n → F),
    3 ≤ n → Act1 p ρ1 ρ → IsLine1 p ρ1 x → openSubgroupHomologyHodgeTate p H0 F ρ
def LocalTheoremConverse : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    3 ≤ n → Act1 p ρ1 ρ → IsLine1 p ρ1 x →
    ∃ x' : Fin n → F, (∀ c : Fin n, IsConj (x c) (x' c)) ∧ MarkedGaloisHypotheses p H0 F ρ α β x' ∧ Ext p ρ1 ρ x' ∧ HasHodgeTateHomology ρ1 ∧ OnlyWeightsZeroOne p ρ
def LocalTheoremEquivalence : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    3 ≤ n → ProP p F → MarkSys p α β x → Ext p ρ1 ρ x → NoStableNoncuspidalProcyclic p ρ1 x → (openSubgroupHomologyHodgeTate p H0 F ρ ↔ IsLine1 p ρ1 x)
def ExistsCompleteCurveInstance : Prop := p ≠ 2 → ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p))
      (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
      (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
      (α β : Fin 0 → F) (x : Fin 3 → F), G1 = ⊤ ∧ MarkedGaloisHypotheses p H0 F ρ α β x ∧ Ext p ρ1 ρ x ∧ HasHodgeTateHomology ρ1 ∧ NoStableNoncuspidalProcyclic p ρ1 x ∧
        OnlyWeightsZeroOne p ρ ∧ IsLine1 p ρ1 x

end
end AbsoluteGrothendieck.PuncturedLineInertia
