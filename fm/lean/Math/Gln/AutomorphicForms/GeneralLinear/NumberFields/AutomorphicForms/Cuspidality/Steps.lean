import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExteriorSymmetricPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
open NumberField Filter Matrix
open RamanujanSelberg (Pl RealIsobaricSum)
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower IsFunctor)
open SteinbergRankThree.Full.Input (Mean)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

structure Extra (M : Model) (P : RealPlace M) : Prop where
  dense : ∀ (K : Type) [Field K] [NumberField K] (φ ψ : M.H K → ℂ) d e, Automorphic.IsChar d φ → Automorphic.IsChar e ψ → (∀ᶠ v in cofinite, ∀ u, M.Fr K v u → φ u = ψ u) → φ = ψ
  finite : ∀ (K : Type) [Field K] [NumberField K] d (ρ : Param (M.H K) d), (∀ (x : M.Z) ζ (u : M.H K), u.1 = x⁻¹ * P.ι (eW ζ) * x → ρ u = 1) → (Set.range ρ).Finite
  pos : ∀ (K : Type) [Field K] [NumberField K], ∀ᶠ v in cofinite, ∀ u, M.Fr K v u → M.Z.pos u = Real.log (placeAbsNorm₂ v)
def St_extra : Prop := AdelicTransferComparison.Transfers → ∃ M P, Extra M P

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
def Eff (φ : Γ → ℂ) : Prop := ∃ d, Automorphic.IsChar d φ
def Irred (φ : Γ → ℂ) : Prop := Eff φ ∧ Mean (φ * star φ) 1
def via (Φ : Multiset ℂ → Multiset ℂ) (ρ : Param Γ n) (g : Γ) : ℂ := (Φ (ρ g).val.charpoly.roots).sum
def trc (ρ : Param Γ n) (g : Γ) : ℂ := (ρ g).val.trace
def pw (b : Bool) (k : ℕ) (ρ : Param Γ n) : Γ → ℂ := via (if b then symmetric k else exterior k) ρ
def Twists (φ : Γ → ℂ) : Prop := ∃ ξ, Automorphic.IsChar 1 ξ ∧ ξ ≠ 1 ∧ φ * ξ = φ
def Pairs (ρ : Param Γ n) (χ : Γ → ℂ) : Prop := Automorphic.IsChar 1 χ ∧ star (trc ρ) * χ = trc ρ
def DetEq (ρ : Param Γ n) (χ : Γ → ℂ) (k : ℕ) : Prop := ∀ g, (ρ g).val.det = χ g ^ k
def Moves (ρ : Param Γ n) : Prop := ∃ c : ℝ → Γ, Continuous c ∧ (∀ s t, c (s + t) = c s * c t) ∧ ¬ Scalar (ρ (c 1)).val
variable (Γ) in
structure CharacterProperties : Prop where
  pair : ∀ φ ψ : Γ → ℂ, Eff φ → Eff ψ → ∃ m : ℕ, Mean (φ * star ψ) m ∧ Mean (ψ * star φ) m ∧ (Irred φ → ∀ a : ℕ, a ≤ m ↔ Eff (ψ - a • φ))
  split : ∀ φ : Γ → ℂ, Eff φ → ∃ s : Multiset (Γ → ℂ), (∀ ψ ∈ s, Irred ψ) ∧ s.sum = φ
  atom : ∀ φ : Γ → ℂ, Eff φ → (Irred φ ↔ φ ≠ 0 ∧ ∀ ψ, Eff ψ → Eff (φ - ψ) → ψ = 0 ∨ ψ = φ)
  schur : ∀ n (ρ : Param Γ n), (Irred (trc ρ) ↔ Schur ρ) ∧ (Schur ρ → ModelCorollaries.Statement.IsIrreducible fun g => (ρ g).val)
  functor : ∀ n (ρ : Param Γ n) Φ, IsFunctor Φ → ∃ (m : ℕ) (σ : Param Γ m), ∀ g, (σ g).val.charpoly.roots = Φ (ρ g).val.charpoly.roots

abbrev TensorPowerOperator (k n : ℕ) : Type := Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ
def proj (b : Bool) (k n : ℕ) : TensorPowerOperator k n := of fun s t => (k.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), if s = t ∘ σ then (if b then 1 else ((Equiv.Perm.sign σ : ℤ) : ℂ)) else 0
def der (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : TensorPowerOperator k n := of fun s t => ∑ i, X (s i) (t i) * ∏ j ∈ Finset.univ.erase i, if s j = t j then 1 else 0
def Comm {k : ℕ} (ρ : Param Γ n) (A : TensorPowerOperator k n) : Prop := ∀ g, Commute A (tensorPower k (ρ g).val)
def CommSign {k : ℕ} (ρ : Param Γ n) (A : TensorPowerOperator k n) : Prop := ∀ g, ∃ s : ℂ, s ^ 2 = 1 ∧ tensorPower k (ρ g).val * A = s • (A * tensorPower k (ρ g).val)
def hodge (k : ℕ) : TensorPowerOperator k (k + k) := of fun s t => ((1 : Matrix _ _ ℂ).submatrix id (Fin.append s t)).det
def Orth (ρ : Param Γ n) (χ : Γ → ℂ) : Prop := ∀ g, (ρ g).val * (ρ g).valᵀ = χ g • 1
structure IsLieAlg (𝔤 : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  one : 1 ∈ 𝔤
  star : ∀ X ∈ 𝔤, Xᴴ ∈ 𝔤
  lie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤
  big : ∃ X ∈ 𝔤, ¬ Scalar X
def Stable (ρ : Param Γ n) (𝔤 : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop := ∀ g, ∀ X ∈ 𝔤, (ρ g).val * X * (ρ g).valᴴ ∈ 𝔤
end
def All (Q : ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] (n : ℕ), Param Γ n → Prop) : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] n (ρ : Param Γ n), 0 < n → Q n ρ
def St_char : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ], CharacterProperties Γ

section
variable (K : Type) [Field K] [NumberField K]
variable {K} in
def Pair (γ δ : Sys K) (m : ℕ) : Prop := HasMeanInnerProduct (LanglandsGroupStatements.tr γ) (LanglandsGroupStatements.tr δ) m
structure CuspidalMembershipRules : Prop where
  one : IsCuspidalSystem (ch 1 : Sys K)
  cu : ∀ γ : Sys K, (IsCuspidalSystem γ ↔ IsWeaklyAutomorphic γ ∧ Pair γ γ 1) ∧ ∀ Y, Has Y γ → (Y.r = 1 ↔ IsCuspidalSystem γ)
  pair : ∀ γ δ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → ∃ m, Pair γ δ m ∧ Pair δ γ m ∧ (0 < m ↔ ∃ α, Member α γ ∧ Member α δ) ∧ (IsCuspidalSystem γ → IsCuspidalSystem δ → m = if γ =ᶠ[cofinite] δ then 1 else 0)
  split : ∀ γ : Sys K, IsWeaklyAutomorphic γ → ∃ s : Multiset (Sys K), (∀ α ∈ s, IsCuspidalSystem α) ∧ s.sum =ᶠ[cofinite] γ ∧ ∀ α, Member α γ ↔ ∃ β ∈ s, α =ᶠ[cofinite] β
  ring : ∀ γ δ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (cj γ) ∧ (IsWeaklyAutomorphic fun v => ten (γ v) (δ v)) ∧ (LanglandsGroupStatements.tr γ =ᶠ[cofinite] LanglandsGroupStatements.tr δ → γ =ᶠ[cofinite] δ)
structure CharacterSystemCorrespondence (M : Model) : Prop where
  eq : ∀ φ ψ (γ δ : Sys K), M.Tr φ γ → M.Tr ψ δ → (φ = ψ ↔ γ =ᶠ[cofinite] δ) ∧ M.Tr (φ + ψ) (γ + δ)
  cu : ∀ φ (γ : Sys K), M.Tr φ γ → (IsCuspidalSystem γ ↔ Irred ⇑φ)
  eig : ∀ n (ρ : Param (M.H K) n) γ, HasEig (M.Fr K) ρ γ ↔ ∃ φ, M.Tr φ γ ∧ ⇑φ = trc ρ
  line : (∀ ξ : C(M.H K, ℂ), Automorphic.IsChar 1 ξ → ∃ e, M.Tr ξ (ch e) ∧ IsCuspidalSystem (ch e)) ∧ ∀ e : Pl K → ℂ, IsCuspidalSystem (ch e) → ∃ ξ, M.Tr ξ (ch e) ∧ Automorphic.IsChar 1 ξ
end
def CuspidalMembershipAllFields : Prop := ∀ (K : Type) [Field K] [NumberField K], CuspidalMembershipRules K
def St_mem : Prop := Model → CuspidalMembershipAllFields
def CharacterSystemCorrespondenceAllFields : Prop := St_char → CuspidalMembershipAllFields → ∀ M P, Extra M P → ∀ (K : Type) [Field K] [NumberField K], CharacterSystemCorrespondence K M

def St_tensor : Prop := (∀ b k n, IsStarProjection (proj b k n) ∧ ∀ X, Commute (proj b k n) (tensorPower k X) ∧ Commute (proj b k n) (der k X)) ∧ All fun n ρ => ∀ b k,
  (∀ g, pw b k ρ g = (proj b k n * tensorPower k (ρ g).val).trace) ∧
  (Irred (pw b k ρ) ↔ (b = false → k ≤ n) ∧ ∀ A : TensorPowerOperator k n, Comm ρ A → ∃ c : ℂ, proj b k n * A * proj b k n = c • proj b k n)
def St_down : Prop := All fun n ρ => (∀ b j k, j ≤ k → (b = false → j + k ≤ n) → Irred (pw b k ρ) → Irred (pw b j ρ)) ∧ ∀ j k, j + k = n → Irred (pw false j ρ) → Irred (pw false k ρ)
def St_lie : Prop := All fun n ρ => Moves ρ → ∀ k, ∃ 𝔤, IsLieAlg 𝔤 ∧ Stable ρ 𝔤 ∧ (∀ X ∈ 𝔤, ∀ A : TensorPowerOperator k n, CommSign ρ A → Commute A (der k X)) ∧ ∀ χ, Orth ρ χ → ∃ X ∈ 𝔤, X ≠ 0 ∧ Xᵀ = -X
def St_casimir : Prop := All fun n ρ => Irred (pw true 2 ρ) → ∀ 𝔤, IsLieAlg 𝔤 → Stable ρ 𝔤 → ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 → ∃ H ∈ 𝔤, H.IsHermitian ∧ H *ᵥ v = 0 ∧
  ∀ u, u ≠ 0 → star v ⬝ᵥ u = 0 → (star u ⬝ᵥ H *ᵥ u).re < 0
def St_sym : Prop := All fun n ρ => (Moves ρ → Irred (pw true 2 ρ) → ∀ k, Irred (pw true k ρ)) ∧
  (2 ≤ n → (∃ Δ : Subgroup _, Δ.FiniteIndex ∧ ∀ g ∈ Δ, Scalar (ρ g).val) → ∀ᶠ k in atTop, ¬ Irred (pw true k ρ))
def St_full : Prop := All fun n ρ => Irred (trc ρ) → (Irred (trc ρ * star (trc ρ) - 1) ↔ Irred (pw true 2 ρ) ∧ Irred (pw false 2 ρ)) ∧
  (Moves ρ → Irred (trc ρ * star (trc ρ) - 1) → (∀ k ≤ n, Irred (pw false k ρ)) ∧ ∀ m (r : Param (UnitaryMatrixGroup₂ n) m), Schur r → Schur (r.comp ρ))
def St_form : Prop := (∀ k, proj false k _ * hodge k * proj false k _ = hodge k ∧ ∀ X, tensorPower k X * hodge k * (tensorPower k X)ᵀ = X.det • hodge k) ∧
  All fun {Γ} _ _ n ρ => Irred (trc ρ) → (Twists (trc ρ) → ¬ Irred (pw true 2 ρ) ∧ (4 ≤ n → ¬ Irred (pw false 2 ρ))) ∧
    ∀ χ, Pairs ρ χ → 3 ≤ n → Irred (pw false 2 ρ) → (∃ (σ : Param Γ n) (V : UnitaryMatrixGroup₂ n), (∀ g, σ g = V⁻¹ * ρ g * V) ∧ Orth σ χ) ∧ ∀ k, 2 * k = n → DetEq ρ χ k → ¬ Irred (pw false k ρ)
def St_orth : Prop := All fun n ρ => ∀ χ k, Orth ρ χ → Moves ρ → Irred (pw false 2 ρ) → 0 < k → k < n → ¬ (2 * k = n ∧ DetEq ρ χ k) → Irred (pw false k ρ)
def St_two : Prop := All fun n ρ => n = 2 → ∀ k, 1 ≤ k → Irred (pw true k ρ) → (Twists (pw true k ρ) → ¬ Irred (pw true (k + 1) ρ)) ∧
  (¬ Irred (pw true (k + 1) ρ) → k = 5 ∨ k ≤ 3 ∧ Twists (pw true k ρ))
def St_four : Prop := All fun n ρ => n = 4 → Irred (trc ρ) → ¬ Irred (pw false 2 ρ) → Twists (trc ρ) ∨ ∃ χ, Pairs ρ χ ∧ DetEq ρ χ 2
def St_powers : Prop := St_char → St_down → St_sym → St_full → St_form → St_orth → St_two → St_four → ∀ M P, Extra M P → ∀ (K : Type) [Field K] [NumberField K],
  CuspidalMembershipRules K → CharacterSystemCorrespondence K M → ∀ (f : RamanujanSelberg.Form K) γ, HasSatakeSystem f γ → Powers f.n γ

def Recip : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E], AnyBase K E ∧ (IsGalois K E → GaloisInd K E) ∧
  ∀ (γ : Sys K) (δ : Sys E), IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (res E γ) ∧ IsWeaklyAutomorphic (automorphicInduction K E δ) ∧ (∀ m, Pair (automorphicInduction K E δ) γ m ↔ Pair δ (res E γ) m) ∧
    LanglandsGroupStatements.tr (automorphicInduction K E (res E γ)) = LanglandsGroupStatements.tr γ * LanglandsGroupStatements.tr (automorphicInduction K E (ch 1))
def Count : Prop := ∀ (K E N : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N] [IsGalois K N], Nonempty (E →ₐ[K] N) →
  ∀ᶠ v in cofinite, ∀ (Q : Pl N) (σ : Gal(N/K)), Q.under (𝓞 K) = v → IsFr Q (placeAbsNorm₂ v) σ → LanglandsGroupStatements.tr (automorphicInduction K E (ch 1)) v = Nat.card {x : E →ₐ[K] N // σ.toAlgHom.comp x = x}
def St_recip : Prop := MainTheorems₃.PartialAllNumberFieldsTheorem → CuspidalMembershipAllFields → Recip ∧ Count
def AbelianExtensionRules : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E], ((Module.finrank K E).Prime → CyclicBase K E) ∧
  ((∀ σ τ : Gal(E/K), σ * τ = τ * σ) → AbelianBase K E ∧ ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ ∃ e, OnNorms K E e ∧ α =ᶠ[cofinite] ch e)
def St_abelian : Prop := MainTheorems₃.PartialAllNumberFieldsTheorem → CuspidalMembershipAllFields → Recip → Count → AbelianExtensionRules
def St_burnside : Prop := ∀ (Γ X : Type) [Group Γ] [Finite X] [MulAction Γ X] [FaithfulSMul Γ X] [MulAction.IsPretransitive Γ X], (Nat.card X).Prime →
  ((∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ σ : Γ, σ • x = x' ∧ σ • y = y') ∨ ∃ C : Subgroup Γ, C.Normal ∧ Nat.card C = Nat.card X) ∧
  ∀ C : Subgroup Γ, C.Normal → Nat.card C = Nat.card X → ∀ σ : Γ, σ ≠ 1 → Nat.card (MulAction.fixedBy X σ) = if σ ∈ C then 0 else 1
def St_prime : Prop := MainTheorems₃.PartialAllNumberFieldsTheorem → St_char → CuspidalMembershipAllFields → Recip → Count → AbelianExtensionRules → St_burnside → ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E], Extension K E

theorem glue (res : AdelicTransferComparison.Transfers → MainTheorems₃.PartialAllNumberFieldsTheorem) (wa : Model → ∀ (K : Type) [Field K] [NumberField K] (Y : RealIsobaricSum K) γ, Has Y γ → IsWeaklyAutomorphic γ) (l1 : St_extra) (l2 : St_char) (l3 : St_mem) (l4 : CharacterSystemCorrespondenceAllFields)
    (l6 : St_down) (l9 : St_sym) (l10 : St_full) (l11 : St_form) (l12 : St_orth) (l13 : St_two) (l14 : St_four) (l15 : St_powers) (l16 : St_recip) (l17 : St_abelian)
    (l18 : St_burnside) (l19 : St_prime) : JoinCusp := fun t K _ _ => by
  obtain ⟨M, P, e⟩ := l1 t
  have m := l3 M
  obtain ⟨r, c⟩ := l16 (res t) m
  refine ⟨fun Y γ h => ⟨((m K).cu γ).2 Y h, ((m K).cu γ).1.trans ?_⟩, l15 l2 l6 l9 l10 l11 l12 l13 l14 M P e K (m K) (l4 l2 m M P e K),
    fun E _ _ _ => l19 (res t) l2 m r c (l17 (res t) m r c) l18 K E⟩
  rw [Pair, Nat.cast_one, and_iff_right (wa M K Y γ h)]
end GeneralLinearForms.Cuspidal
