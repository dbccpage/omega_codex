import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
open NumberField Filter RamanujanSelberg Matrix
open LanglandsGroupTheory.Statement (symmetric exterior)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
section
variable {K : Type} [Field K] [NumberField K]
def HasSatakeSystem (f : Form K) (γ : Sys K) : Prop := ∀ᶠ v in cofinite, Sat v f.φ (γ v)
def IsCuspidalSystem (γ : Sys K) : Prop := ∃ f, HasSatakeSystem f γ
def Member (δ γ : Sys K) : Prop := IsCuspidalSystem δ ∧ ∃ ε : Sys K, IsWeaklyAutomorphic ε ∧ γ =ᶠ[cofinite] δ + ε
def symmetricPowerSystem (k : ℕ) (γ : Sys K) : Sys K := fun v => symmetric k (γ v)
def exteriorPowerSystem (k : ℕ) (γ : Sys K) : Sys K := fun v => exterior k (γ v)
def tensorDualSystem (γ : Sys K) : Sys K := fun v => ten (γ v) (cj γ v)
def Fixes (e : Pl K → ℂ) (γ : Sys K) : Prop := IsCuspidalSystem (ch e) ∧ ¬ e =ᶠ[cofinite] 1 ∧ tw γ e =ᶠ[cofinite] γ
def SelfTw (γ : Sys K) : Prop := ∃ e, Fixes e γ
def DualBy (e : Pl K → ℂ) (γ : Sys K) : Prop := IsCuspidalSystem (ch e) ∧ tw (cj γ) e =ᶠ[cofinite] γ
def DetIs (γ : Sys K) (e : Pl K → ℂ) (k : ℕ) : Prop := ∀ᶠ v in cofinite, (γ v).prod = e v ^ k
def IsAdjointLiftCuspidal (γ : Sys K) : Prop := ∃ α : Sys K, IsCuspidalSystem α ∧ tensorDualSystem γ =ᶠ[cofinite] ch 1 + α
def IsNonscalarInfinitesimalCharacter (l : (K →+* ℂ) → Multiset ℂ) : Prop := ∃ τ, ∃ z ∈ l τ, ∃ w ∈ l τ, z ≠ w

structure Powers (n : ℕ) (γ : Sys K) : Prop where
  symDown : ∀ j k, j ≤ k → IsCuspidalSystem (symmetricPowerSystem k γ) → IsCuspidalSystem (symmetricPowerSystem j γ)
  altDown : ∀ j k, j ≤ k → j + k ≤ n → IsCuspidalSystem (exteriorPowerSystem k γ) → IsCuspidalSystem (exteriorPowerSystem j γ)
  altDual : ∀ j k, j + k = n → (IsCuspidalSystem (exteriorPowerSystem j γ) ↔ IsCuspidalSystem (exteriorPowerSystem k γ))
  twist : SelfTw γ → ¬ IsCuspidalSystem (symmetricPowerSystem 2 γ) ∧ (4 ≤ n → ¬ IsCuspidalSystem (exteriorPowerSystem 2 γ))
  adjoint : IsAdjointLiftCuspidal γ ↔ IsCuspidalSystem (symmetricPowerSystem 2 γ) ∧ IsCuspidalSystem (exteriorPowerSystem 2 γ)
  sym : ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → IsNonscalarInfinitesimalCharacter l → ∀ k, 2 ≤ k → (IsCuspidalSystem (symmetricPowerSystem k γ) ↔ IsCuspidalSystem (symmetricPowerSystem 2 γ))
  scalar : ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → ¬ IsNonscalarInfinitesimalCharacter l → 2 ≤ n → ∀ᶠ k in atTop, ¬ IsCuspidalSystem (symmetricPowerSystem k γ)
  every : ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → IsNonscalarInfinitesimalCharacter l → IsAdjointLiftCuspidal γ → (∀ k ≤ n, IsCuspidalSystem (exteriorPowerSystem k γ)) ∧ ∀ (m : ℕ) (r : Param (UnitaryMatrixGroup₂ n) m) (δ : Sys K), Schur r →
    (∀ᶠ v in cofinite, ∀ U : UnitaryMatrixGroup₂ n, U.val.charpoly.roots = γ v → (r U).val.charpoly.roots = δ v) → IsCuspidalSystem δ
  selfDual : ∀ l e k, HasIsobaricInfinitesimalCharacter₂ γ l → IsNonscalarInfinitesimalCharacter l → DualBy e γ → 2 ≤ k → k + 2 ≤ n → (IsCuspidalSystem (exteriorPowerSystem k γ) ↔ IsCuspidalSystem (exteriorPowerSystem 2 γ) ∧ ¬ (2 * k = n ∧ DetIs γ e k))
  two : n = 2 → (∀ k, 1 ≤ k → k ≤ 3 → (IsCuspidalSystem (symmetricPowerSystem (k + 1) γ) ↔ IsCuspidalSystem (symmetricPowerSystem k γ) ∧ ¬ SelfTw (symmetricPowerSystem k γ))) ∧ (IsCuspidalSystem (symmetricPowerSystem 5 γ) ↔ IsCuspidalSystem (symmetricPowerSystem 4 γ)) ∧
    ∀ k, 6 ≤ k → (IsCuspidalSystem (symmetricPowerSystem k γ) ↔ IsCuspidalSystem (symmetricPowerSystem 6 γ)) ∧ ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → (IsCuspidalSystem (symmetricPowerSystem k γ) ↔ ¬ SelfTw γ ∧ IsNonscalarInfinitesimalCharacter l)
  four : n = 4 → (IsCuspidalSystem (exteriorPowerSystem 2 γ) ↔ ¬ SelfTw γ ∧ ¬ ∃ e, DualBy e γ ∧ DetIs γ e 2)
end

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
abbrev automorphicInduction (δ : Sys E) : Sys K := WhittakerExponentBound.ind E δ
def OnNorms (e : Pl K → ℂ) : Prop := IsCuspidalSystem (ch e) ∧ res E (ch e) =ᶠ[cofinite] ch 1
variable {K E} in
def moved (σ : Gal(E/K)) (δ : Sys E) : Sys E := fun w => δ (below (σ : E →+* E) w)
def AnyBase : Prop := ∀ γ : Sys K, IsWeaklyAutomorphic γ → (IsCuspidalSystem (res E γ) ↔ IsCuspidalSystem γ ∧ ∀ α, Member α (automorphicInduction K E (ch 1)) → Member α (tensorDualSystem γ) → α =ᶠ[cofinite] ch 1)
def GaloisInd : Prop := ∀ δ : Sys E, IsWeaklyAutomorphic δ → res E (automorphicInduction K E δ) =ᶠ[cofinite] (∑ σ : Gal(E/K), moved σ δ) ∧
  (IsCuspidalSystem (automorphicInduction K E δ) ↔ IsCuspidalSystem δ ∧ ∀ σ : Gal(E/K), moved σ δ =ᶠ[cofinite] δ → σ = 1)
def AbelianBase : Prop := ∀ γ : Sys K, IsCuspidalSystem γ → (IsCuspidalSystem (res E γ) ↔ ¬ ∃ e, OnNorms K E e ∧ Fixes e γ) ∧
  ∀ γ' : Sys K, IsCuspidalSystem γ' → (res E γ =ᶠ[cofinite] res E γ' ↔ ∃ e, OnNorms K E e ∧ tw γ e =ᶠ[cofinite] γ')
def CyclicBase : Prop := (∀ γ : Sys K, IsCuspidalSystem γ → (¬ IsCuspidalSystem (res E γ) ↔ ∃ δ, IsCuspidalSystem δ ∧ automorphicInduction K E δ =ᶠ[cofinite] γ)) ∧
  ∀ δ : Sys E, IsCuspidalSystem δ → ((∀ σ : Gal(E/K), moved σ δ =ᶠ[cofinite] δ) ↔ ∃ γ : Sys K, IsCuspidalSystem γ ∧ res E γ =ᶠ[cofinite] δ)
variable (N : Type) [Field N] [NumberField N] [Algebra K N]
def IsClosure : Prop := Nonempty (E →ₐ[K] N) ∧ ∀ σ : Gal(N/K), (∀ x : E →ₐ[K] N, σ.toAlgHom.comp x = x) → σ = 1
def Doubly : Prop := ∀ x y x' y' : E →ₐ[K] N, x ≠ y → x' ≠ y' → ∃ σ : Gal(N/K), σ.toAlgHom.comp x = x' ∧ σ.toAlgHom.comp y = y'
structure PrimeBase : Prop where
  cases : Doubly K E N ∨ ∃ M : IntermediateField K N, IsGalois K M ∧ Module.finrank M N = Module.finrank K E
  doubly : Doubly K E N → ∃ α : Sys K, IsCuspidalSystem α ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + α ∧
    ∀ (f : Form K) γ, HasSatakeSystem f γ → (IsCuspidalSystem (res E γ) ↔ ¬ Member α (tensorDualSystem γ)) ∧ (f.n ^ 2 < Module.finrank K E → IsCuspidalSystem (res E γ))
  soluble : ∀ M : IntermediateField K N, IsGalois K M → Module.finrank M N = Module.finrank K E → ∀ γ : Sys K, IsCuspidalSystem γ →
    (IsCuspidalSystem (res E γ) ↔ ∀ (δ : Sys M) e, OnNorms M N e → Member δ (res M γ) → Member (tw δ e) (res M γ) → e =ᶠ[cofinite] 1)
def Extension : Prop := AnyBase K E ∧ (IsGalois K E → GaloisInd K E ∧ ((∀ σ τ : Gal(E/K), σ * τ = τ * σ) → AbelianBase K E) ∧ ((Module.finrank K E).Prime → CyclicBase K E)) ∧
  ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N], (Module.finrank K E).Prime → IsClosure K E N → PrimeBase K E N

def EndCusp : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ (Y : RealIsobaricSum K) γ, Has Y γ → (Y.r = 1 ↔ IsCuspidalSystem γ) ∧ (IsCuspidalSystem γ ↔ HasMeanInnerProduct (LanglandsGroupStatements.tr γ) (LanglandsGroupStatements.tr γ) 1)) ∧
  (∀ (f : Form K) γ, HasSatakeSystem f γ → Powers f.n γ) ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], Extension K E
def JoinCusp : Prop := AdelicTransferComparison.Transfers → EndCusp
end GeneralLinearForms.Cuspidal
