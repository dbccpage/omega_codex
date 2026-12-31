import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace PerfectRingCohomology
noncomputable section
universe u v
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def Wt (H : Subgroup (Γ p)) (ρ : LRep p n) (S : Set ℤ) : Prop :=
  ∀ γ i, Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → i ∈ S
def IsCrystallineWithWeights (H : Subgroup (Γ p)) (ρ : LRep p n) (S : Set ℤ) : Prop := Crys H ρ ∧ Wt H ρ S
def toQ (ρ : Γ p → GL (Fin n) ℤ_[p]) : LRep p n :=
  fun g => Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] (Qp p)) (ρ g)
variable (p) in
def zM : ℤ_[p] →+* AmaxWithCoefficients p ℤ_[p] := (algebraMap (AinfWithCoefficients p ℤ_[p]) _).comp (aR p ℤ_[p])
def InvM (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) : Set (Fin n → AmaxWithCoefficients p ℤ_[p]) :=
  {x | ∀ g ∈ H, (ρ g).val.map (zM p) *ᵥ (fun l => (mσ ℤ_[p] g).M (x l)) = x}
section
variable {R : Type} [CommRing R] {C : ℕ → Type u} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
def Bd (d : ∀ n, C n →ₗ[R] C (n + 1)) : ∀ n, Submodule R (C n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d n)
def tS (t : R) (N : Type u) [AddCommGroup N] [Module R N] : Submodule R N :=
  LinearMap.range (LinearMap.lsmul R N t)
def CocyclesModT (d : ∀ n, C n →ₗ[R] C (n + 1)) (t : R) (n : ℕ) : Submodule R (C n) := (tS t _).comap (d n)
abbrev CohomologyModT (d : ∀ n, C n →ₗ[R] C (n + 1)) (t : R) (n : ℕ) : Type u :=
  CocyclesModT d t n ⧸ (Bd d n ⊔ tS t _).submoduleOf (CocyclesModT d t n)
def FrobeniusFixedBoundaries (d : ∀ n, C n →ₗ[R] C (n + 1)) (φ : ∀ n, C n →+ C n) : ∀ n, Set (C n)
  | 0 => {0}
  | n + 1 => {y | ∃ e, φ n e = e ∧ d n e = y}
end
structure PhiModuleComplex {C : ℕ → Type u} [∀ n, AddCommGroup (C n)] [∀ n, Module (Ainf p) (C n)]
    (d : ∀ n, C n →ₗ[Ainf p] C (n + 1)) (φ : ∀ n, C n →+ C n) : Prop where
  dd : ∀ n y, d (n + 1) (d n y) = 0
  pz : ∀ n (y : C n), (p : Ainf p) • y = 0
  tf : ∀ n (y : C n), tm (pb p) • y = 0 → y = 0
  cpl : ∀ n, IsAdicComplete (span {tm (pb p)}) (C n)
  bij : ∀ n, Function.Bijective (φ n)
  lin : ∀ n (a : Ainf p) y, φ n (a • y) = φA a • φ n y
  comm : ∀ n y, φ (n + 1) (d n y) = d n (φ n y)
  fix : ∀ n k y, φ n y = tm (pb p) ^ (k * (p - 1)) • y → ∃ z, y = tm (pb p) ^ k • z
  onto : ∀ n k e, ∃ j y, φ n y - tm (pb p) ^ ((k + j) * (p - 1)) • y = tm (pb p) ^ (j * p) • e
structure Tow (p : ℕ) [Fact p.Prime] (L : ℕ → ℕ → Type u) [∀ i n, AddCommGroup (L i n)]
    [∀ i n, Module ℤ_[p] (L i n)] where
  r : ∀ i {n m}, m ≤ n → L i n →ₗ[ℤ_[p]] L i m
  s : ∀ i {m k}, m ≤ k → L i m →ₗ[ℤ_[p]] L i k
  δ : ∀ i n m, L i n →ₗ[ℤ_[p]] L (i + 1) m
  fin : ∀ i n, Finite (L i n)
  kill : ∀ i n (x : L i n), (p : ℤ_[p]) ^ n • x = 0
  r_id : ∀ i n x, r i (le_refl n) x = x
  r_r : ∀ i {n m k} (h : m ≤ n) (h' : k ≤ m) x, r i h' (r i h x) = r i (h'.trans h) x
  r_s : ∀ i n m (h : m ≤ n + m) x, r i h (s i h x) = (p : ℤ_[p]) ^ n • x
  r_δ : ∀ i n {m m'} (h : m ≤ m') x, r (i + 1) h (δ i n m' x) = δ i n m x
  ex1 : ∀ i n m, Function.Exact (s i (Nat.le_add_left m n)) (r i (Nat.le_add_right n m))
  ex2 : ∀ i n m, Function.Exact (r i (Nat.le_add_right n m)) (δ i n m)
section
variable {L : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (L i n)] [∀ i n, Module ℤ_[p] (L i n)]
def Tow.lim (T : Tow p L) (i : ℕ) : Submodule ℤ_[p] (∀ n, L i n) where
  carrier := {x | ∀ n m (h : m ≤ n), T.r i h (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  add_mem' a b n m h := by simp [a n m h, b n m h]
  smul_mem' c _ a n m h := by simp [a n m h]
def Tow.pr (T : Tow p L) (i n : ℕ) : T.lim i →ₗ[ℤ_[p]] L i n := LinearMap.proj n ∘ₗ (T.lim i).subtype
end
namespace T
variable (p)
def Span : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (b : AmaxWithCoefficients p ℤ_[p]),
  IsOpen (H : Set (Γ p)) → BreuilKisin.Hom H ρ → b ≠ 0 →
  (∀ (j : Fin n) (k : ℕ), ∃ x ∈ Submodule.span (AmaxWithCoefficients p ℤ_[p]) (InvM H ρ),
    ∀ l, (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ (Pi.single j b : Fin n → _) l - x l) → IsCrystallineWithWeights H (toQ ρ) (Set.Ici 0)
def AmaxDomainNonvanishing : Prop := IsDomain (AmaxWithCoefficients p ℤ_[p]) ∧ cM p ℤ_[p] (tC p) ≠ 0 ∧ (p : AmaxWithCoefficients p ℤ_[p]) ≠ 0 ∧
  Function.Injective ((algebraMap (AinfWithCoefficients p ℤ_[p]) (AmaxWithCoefficients p ℤ_[p])).comp (iR p ℤ_[p])) ∧ mu1 p ≠ 0 ∧ tm (pb p) ≠ 0
def SubQ : Prop := ∀ (n m : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (τ : LRep p m) (S : Set ℤ)
  (A : Submodule (Qp p) (Fin n → Qp p)) (π : A →ₗ[Qp p] (Fin m → Qp p)), Function.Surjective π →
  (∀ g ∈ H, ∀ x : A, ∃ h : (ρ g).val *ᵥ x ∈ A, π ⟨_, h⟩ = (τ g).val *ᵥ π x) → IsCrystallineWithWeights H ρ S → IsCrystallineWithWeights H τ S
def Sub : Prop := ∀ (n m : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (τ : LRep p m) (S : Set ℤ)
  (f : (Fin m → Qp p) →ₗ[Qp p] (Fin n → Qp p)), Function.Injective f →
  (∀ g ∈ H, ∀ x, f ((τ g).val *ᵥ x) = (ρ g).val *ᵥ f x) → IsCrystallineWithWeights H ρ S → IsCrystallineWithWeights H τ S
def DTw : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ τ : LRep p n) (S : Set ℤ) (c : ℤ),
  (∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g)⁻¹.valᵀ) → IsCrystallineWithWeights H ρ S →
  IsCrystallineWithWeights H τ {i | -(i + c) ∈ S}
open CharactersWithLocalConditions AutomorphyLiftingStatement in
def End : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (k : Fld) (P : Ideal Zb)
  (W : G → Module.End ℚ_[p] V) (d N : ℕ) (r : AutomorphyLiftingStatement.Rep N (Ol p)), Loc p k P r →
  (∀ j : Qb →+* Ql p, Ind j P → ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ_[p] V) (τ : LRep p n),
    (∀ g ∈ localGaloisComap j k P, (τ g).val = (LinearMap.toMatrix b b (W (res j g))).map (algebraMap _ _)) ∧
    IsCrystallineWithWeights (localGaloisComap j k P) τ (Set.Icc 0 d)) → UnitarySimilitudeShimura.SubQ (loc k P) W (gen r) → UnitarySimilitudeShimura.CrisBox d k P r
def TowerLimitFiniteness₂ : Prop := ∀ (L : ℕ → ℕ → Type u) [∀ i n, AddCommGroup (L i n)] [∀ i n, Module ℤ_[p] (L i n)]
  (T : Tow p L) (i : ℕ), Module.Finite ℤ_[p] (T.lim i) ∧
  (∀ n x, T.pr i n x = 0 → ∃ y, x = (p : ℤ_[p]) ^ n • y) ∧
  (∃ c, ∀ n z, ∃ x, T.pr i n x = (p : ℤ_[p]) ^ c • z) ∧
  (∀ n, ∃ (N : ℕ) (h : n ≤ N), ∀ z, ∃ x, T.pr i n x = T.r i h z) ∧
  ∀ (M : Type) [AddCommGroup M] [Module ℤ_[p] M], (∀ y : M, (p : ℤ_[p]) • y = 0 → y = 0) →
    IsAdicComplete (span {(p : ℤ_[p])}) M →
    (∀ n (x : T.lim i ⊗[ℤ_[p]] M), (T.pr i n).rTensor M x = 0 → ∃ y, x = (p : ℤ_[p]) ^ n • y) ∧
    ∀ z : ∀ n, L i n ⊗[ℤ_[p]] M, (∀ n m (h : m ≤ n), (T.r i h).rTensor M (z n) = z m) →
      ∃! x : T.lim i ⊗[ℤ_[p]] M, ∀ n, (T.pr i n).rTensor M x = z n
end T
end
end PerfectRingCohomology
