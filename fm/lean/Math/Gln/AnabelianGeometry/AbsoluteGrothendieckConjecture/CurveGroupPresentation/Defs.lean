import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement

namespace AbsoluteGrothendieck.CurveGroupType
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section

section Wd
variable {G : Type} [Group G] {α : Type}
def ev (e : α → G) (l : List (α × Bool)) : G := FreeGroup.lift e (FreeGroup.mk l)
def Quad {s : ℕ} (w : Fin s → List (α × Bool)) : Prop := (List.ofFn w).flatten.Nodup ∧
  ∀ (j : Fin s) (a : α) (b : Bool), (a, b) ∈ w j → ∃ j' : Fin s, (a, !b) ∈ w j'
def Conn {s : ℕ} (w : Fin s → List (α × Bool)) : Prop := ∀ J : Finset (Fin s), J.Nonempty → J ≠ Finset.univ →
  ∃ j ∈ J, ∃ j' ∉ J, ∃ (a : α) (b : Bool), (a, b) ∈ w j ∧ (a, !b) ∈ w j'
def bs {g m : ℕ} (a b : Fin g → G) (y : Fin (m + 1) → G) : Fin g ⊕ Fin g ⊕ Fin m → G :=
  Sum.elim a (Sum.elim b fun i : Fin m => y i.castSucc)
def IsCosetTransversal (U : Subgroup G) {N : ℕ} (σ : Fin N → G) (pt : G → Fin N) : Prop :=
  (∀ f f' : G, pt f = pt f' ↔ f * f'⁻¹ ∈ U) ∧ ∀ t : Fin N, pt (σ t) = t
def IsSchreierSystem {U : Subgroup G} {N : ℕ} (σ : Fin N → G) (pt : G → Fin N) (e : α → G) (s : Fin N × α → U) : Prop :=
  ∀ (t : Fin N) (i : α), (s (t, i) : G) = σ t * e i * (σ (pt (σ t * e i)))⁻¹
end Wd

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def FreeOn {α : Type} (A : Finset α) (e : α → F) : Prop := ∀ (P : Type) [Group P] [Finite P] (a : α → P),
  ∃! t : F →* P, IsLocallyConstant t ∧ ∀ i ∈ A, t (e i) = a i
def IsConjCuspElements {n n' : ℕ} (x : Fin n → F) (U : Subgroup F) (cb : Fin n' → Fin n) (tb : Fin n' → F) (y : Fin n' → U) : Prop :=
  ∀ b : Fin n', ∃ u : U, (y b : F) = u * ProfiniteSurfaceGroupLocal.cu U (tb b) (x (cb b)) * (u : F)⁻¹
def Kill (Z : Set F) {F' : Type} [Group F'] [TopologicalSpace F'] (q : F →* F') : Prop :=
  Continuous q ∧ Function.Surjective q ∧ (∀ z ∈ Z, q z = 1) ∧
  ∀ (P : Type) [Group P] [Finite P] (t : F →* P), IsLocallyConstant t → (∀ z ∈ Z, t z = 1) →
    ∀ f : F, q f = 1 → t f = 1
end Gp

section Fld
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def IsUnramifiedOutsideGroup (S : Finset (Place k M)) (ρ : GaM M →* F) : Prop :=
  Continuous ρ ∧ Function.Surjective ρ ∧ ∀ γ : GaM M, ρ γ = 1 ↔ ProfiniteSurfaceGroupLocal.InAll S γ
def Lists {n : ℕ} (b : Fin n → Place k M) (S : Finset (Place k M)) : Prop :=
  Function.Injective b ∧ ∀ V : Place k M, V ∈ S ↔ ∃ c : Fin n, b c = V
def GeneratesInertiaImages {n : ℕ} (b : Fin n → Place k M) (ρ : GaM M →* F) (x : Fin n → F) : Prop :=
  ∀ c : Fin n, ∃ O : ValuationSubring (AlgebraicClosure M),
    O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
    ∀ f : F, (∃ γ : GaM M, CurveSurfaceGroup.Ine (b c) O γ ∧ ρ γ = f) ↔ f ∈ Cyc (x c)
def Cv [Algebra (RatFunc k) M] (π : Geo k (AlgebraicClosure M) →* F) (U : Subgroup F) (ρ : GaM M →* U) : Prop :=
  (∀ (γ : GaM M) (δ : Geo k (AlgebraicClosure M)), (∀ z : AlgebraicClosure M, δ.1 z = γ z) → (ρ γ : F) = π δ) ∧
  ∀ δ : Geo k (AlgebraicClosure M), π δ ∈ U ↔ ∃ γ : GaM M, ∀ z : AlgebraicClosure M, δ.1 z = γ z
end Fld

section Ar
variable (p : ℕ) [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)}
def Mod {M : Type} [Field M] [Algebra (Qb p) M] {n : ℕ} (b : Fin n → Place (Qb p) M) (a : Γ →* RingAut M) : Prop :=
  (∀ σ : Γ, (∀ s : Qb p, a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s)) ∧
    ∀ (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1) ∧ ∀ z : M, IsOpen {σ : Γ | a σ z = z}
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Hyp (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  ProfiniteSurfaceGroupLocal.PreAll α β x ∧ ProfiniteSurfaceGroupLocal.MkAll p π x ∧
  ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U
end Ar

end
end AbsoluteGrothendieck.CurveGroupType
