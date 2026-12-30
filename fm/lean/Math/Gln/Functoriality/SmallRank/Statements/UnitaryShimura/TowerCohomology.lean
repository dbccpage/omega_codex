import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N}
def IsSubquotientOfBaseChange {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (H : Subgroup G)
    (ρ : G → Module.End ℚ_[l] V) (U : Submodule ℚ_[l] V) {n : ℕ} (r : Rep n (Ql l)) : Prop :=
  ∃ (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) (π : A →ₗ[Ql l] (Fin n → Ql l)),
    A ≤ U.baseChange (Ql l) ∧ Function.Surjective π ∧ ∀ g ∈ H, ∀ x : A,
      ∃ h : (ρ g).baseChange (Ql l) x ∈ A, π ⟨_, h⟩ = (r g).val.mulVec (π x)
structure Pack [NeZero N] (T : Tower C I) (E₀ : Fld) (l : ℕ) [Fact l.Prime] where
  V : ℕ → ModuleCat.{0} ℚ_[l]
  R : ∀ i, UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] (V i)
  ρ : ∀ i, G → Module.End ℚ_[l] (V i)
  hom : ∀ i, IsHom (Gal k) (ρ i) ∧ ρ i 1 = 1
  comm : ∀ i, ∀ g ∈ Gal k, ∀ a, ρ i g * R i a = R i a * ρ i g
  fd : ∀ i K, T.sm K → Module.Finite ℚ_[l] (subgroupFixedVectors K (R i))
  top : ∀ i, 2 * (N - 1) < i → Subsingleton (V i)
  cont : ∀ i K, T.sm K → ∀ x ∈ subgroupFixedVectors K (R i), ∀ u : Module.Dual ℚ_[l] (V i),
    ContinuousOn (fun g => u (ρ i g x)) (Gal k)
  unr : ∀ K (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w), T.sm K → (l : Zb) ∉ v.P →
    ∀ i, ∀ g ∈ Ine v.P ⊓ Gal k, ∀ x ∈ subgroupFixedVectors K (R i), ρ i g x = x
  towerLefschetz : ∀ K (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w) φ σ, T.sm K → (l : Zb) ∉ v.P →
    HFn K φ → IsFrob k v.P σ → ∀ᶠ r in atTop, ∑ i ∈ Finset.range (2 * (N - 1) + 1), (-1) ^ i *
      trOn (subgroupFixedVectors K (R i)) (hk K (R i) φ * ρ i (σ⁻¹ ^ r)) = (M.fix v φ r : ℚ_[l])
  conc : ∀ K (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w) φ, T.sm K → (l : Zb) ∉ v.P →
    M.Aff → HFn K φ → M.Kills v φ → M.Kills v (fun g => φ g⁻¹) →
    ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (R i), hk K (R i) φ x = 0
  cris : ∀ K (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w) i n (r : Rep n (Ol l)), T.sm K →
    (l : Zb) ∈ v.P → IsRep (loc k v.P) r → IsSubquotientOfBaseChange (loc k v.P) (ρ i) (subgroupFixedVectors K (R i)) (gen r) →
    CrisBox (N - 1) k v.P r
def StA : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N)
  (T : Tower C I) (l : ℕ) [Fact l.Prime] (W : Coh l), WeilCoh W → W.Cris → (∃ K, T.sm K) →
  Nonempty (Pack T E₀ l)
def CrystallineSemisimplificationTwist : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (n d : ℕ) (r r' : Rep n (Ol l)),
  IsRep (Gal k) r → IsRep (Gal k) r' → CrisBox d k P r →
  (AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r') → (∀ g ∈ Gal k, (r g).val.trace = (r' g).val.trace) → CrisBox d k P r') ∧
  ∀ (χ : G → Ol l) (m : ℕ), 0 < m → (∀ g ∈ Gal k, χ g ^ m = 1 ∧ (r' g).val = χ g • (r g).val) →
    (∀ g ∈ Ine P ⊓ Gal k, χ g = 1) → CrisBox d k P r'
def HasMultiplicityOneRegular (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) : Prop := ∀ P', ConstU P' → ∀ φ : P ≃ₗ[ℂ] P',
  (∀ g (f f' : P), (f' : UnitarySimilitudeGroupType B C → ℂ) = rt _ g f → (φ f' : UnitarySimilitudeGroupType B C → ℂ) = rt _ g (φ f)) → P' = P
def HasGenericSplitParameters (N : ℕ) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) : Prop := ∀ (w : Pl k) (ψ : Spl B N w) a y α, conjPlace k w ≠ w →
  IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α → ∀ i j, α j ≠ qw w * α i
def Tower.Full [NeZero N] (T : Tower C I) (E₀ : Fld) : Prop := ∀ K, T.sm K →
  (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, SplitE E₀ w → GoodAt E₀ K ψ → Nonempty (Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, SplitE E₀ w ∧ GoodAt E₀ K ψ ∧
      ∃ M : Model T E₀ K ψ, M.Aff
def StD : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (I : Inf k B N) (T : Tower C I) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → T.Full E₀ → Nonempty (Pack T E₀ l) → T.sm K →
  ConstU P → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → HasMultiplicityOneRegular P → HasGenericSplitParameters N P →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    ∀ (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w), SplitE E₀ w → GoodAt E₀ K ψ →
      ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) ∧ ((l : Zb) ∉ v.P → ∀ a y α c (z : ℂ), IsInc ψ a → y ∈ P →
        y ≠ 0 → EigV w N ((rt _).comp a) y α → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → rt _ c y = z • y →
        HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i))))
def StSoft : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k)),
  Hyp k E₀ B N C S → IsTopologicalGroup (UnitarySimilitudeGroupType B C) ∧ T2Space (UnitarySimilitudeGroupType B C) ∧
  (∀ (w : Pl k) (ψ : Spl B N w), conjPlace k w ≠ w → ∃ a : GLw w N →* UnitarySimilitudeGroupType B C, IsInc ψ a ∧ Continuous a ∧
    Continuous (cwG (C := C) ψ) ∧ ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) ∧
  (∀ (w : Pl k) (a : ℚ), SplitE E₀ w → a ≠ 0 → conjPlace k w ≠ w ∧
    ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w a c ∧ c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) ∧ ∀ c', IsOppositeCentral E₀ w a c' → c' = c) ∧
  ∀ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
    (∃ X : Finset (UnitarySimilitudeGroupType B C), ∀ x, ∃ γ ∈ Del B C, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) ∧
    (∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Del B C}.Finite) ∧
    (∀ K' : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K' : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K' : Set (UnitarySimilitudeGroupType B C)) →
      ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ ψ : Spl B N w, GoodAt E₀ K ψ ∧ GoodAt E₀ K' ψ) ∧
    ∀ K' ≤ K, IsOpen (K' : Set (UnitarySimilitudeGroupType B C)) → ∃ (n : ℕ) (P : Fin n → Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)),
      (∀ i, ConstU (P i)) ∧ iSupIndep P ∧ DoubleCosetFunctions K' (Del B C) = ⨆ i, P i ⊓ subgroupFixedVectors K' (rt _) ∧
      DoubleCosetFunctions K (Del B C) = ⨆ i, P i ⊓ subgroupFixedVectors K (rt _)
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.D
def SphericalHeckeActionAtPlace : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k)
  (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (a : GLw w N →* UnitarySimilitudeGroupType B C)
  (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : UnitarySimilitudeGroupType B C →* Module.End ℂ V),
  IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ → IsInc ψ a →
  (∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) →
  (∀ j, HFn (KOs w N) (HeckeIndicator₂ w N j)) ∧
  (∀ D, HFn (KOs w N) D → HFn K (upW K ψ D) ∧
    ∀ x ∈ subgroupFixedVectors K ρ, hk K ρ (upW K ψ D) x = hk (KOs w N) (ρ.comp a) D x) ∧
  ∀ j φ, HFn K φ → ∀ x ∈ subgroupFixedVectors K ρ,
    hk K ρ (upW K ψ (HeckeIndicator₂ w N j)) (hk K ρ φ x) = hk K ρ φ (hk K ρ (upW K ψ (HeckeIndicator₂ w N j)) x)
def IsIrreducibleSmoothSubrep (Γ : Type) [Group Γ] [TopologicalSpace Γ] (P : Submodule ℂ (Γ → ℂ)) : Prop :=
  (∀ f ∈ P, ∃ K' : Subgroup Γ, IsOpen (K' : Set Γ) ∧ f ∈ subgroupFixedVectors K' (rt Γ)) ∧ P ≠ ⊥ ∧
  (∀ g, ∀ f ∈ P, rt Γ g f ∈ P) ∧ ∀ P' ≤ P, (∀ g, ∀ f ∈ P', rt Γ g f ∈ P') → P' = ⊥ ∨ P' = P
def StSimple : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (K : Subgroup Γ)
  (P P' : Submodule ℂ (Γ → ℂ)), IsOpen (K : Set Γ) → IsCompact (K : Set Γ) → IsIrreducibleSmoothSubrep Γ P → IsIrreducibleSmoothSubrep Γ P' →
  (∀ W : Submodule ℂ (Γ → ℂ), W ≤ P ⊓ subgroupFixedVectors K (rt Γ) →
    (∀ φ, HFn K φ → ∀ x ∈ W, hk K (rt Γ) φ x ∈ W) → W = ⊥ ∨ W = P ⊓ subgroupFixedVectors K (rt Γ)) ∧
  (P ⊓ subgroupFixedVectors K (rt Γ) ≠ ⊥ → ∀ T : ↥(P ⊓ subgroupFixedVectors K (rt Γ)) ≃ₗ[ℂ] ↥(P' ⊓ subgroupFixedVectors K (rt Γ)),
    (∀ φ, HFn K φ → ∀ x y : ↥(P ⊓ subgroupFixedVectors K (rt Γ)), (y : Γ → ℂ) = hk K (rt Γ) φ x →
      (T y : Γ → ℂ) = hk K (rt Γ) φ (T x)) →
    ∃ Φ : P ≃ₗ[ℂ] P', ∀ g (f f' : P), (f' : Γ → ℂ) = rt Γ g f → (Φ f' : Γ → ℂ) = rt Γ g (Φ f))
end UnitarySimilitudeShimura.D
end
end
