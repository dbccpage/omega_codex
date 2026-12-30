import Mathlib
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
section grp
variable {Γ : Type} [Group Γ]
def e0 (H : Subgroup Γ) (f : H → ℂ) (x : Γ) : ℂ := if h : x ∈ H then f ⟨x, h⟩ else 0
def ec (H : Subgroup Γ) (ψ : H →* ℂˣ) : Γ → ℂ := e0 H fun x => (ψ x : ℂ)
def subgroupIndicator₂ (H : Subgroup Γ) (x : Γ) : ℂ := if x ∈ H then 1 else 0
def cj (g : Γ) (H : Subgroup Γ) : Subgroup Γ := H.map (MulAut.conj g).toMonoidHom
def inducedFunction [Fintype Γ] (H H' : Subgroup Γ) (f : Γ → ℂ) (x : Γ) : ℂ := (Nat.card H' : ℂ)⁻¹ * ∑ h : H, f ((h : Γ)⁻¹ * x * h)
def Step (p : ℕ) (H₁ H : Subgroup Γ) : Prop := p.Prime ∧ H₁ ≤ H ∧ (∀ h ∈ H, ∀ x ∈ H₁, h * x * h⁻¹ ∈ H₁) ∧ H₁.relIndex H = p
def PP (Q : Subgroup Γ) : Prop := ∃ p : ℕ, p.Prime ∧ IsPGroup p Q
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def Irr {H : Type} [Group H] {n : ℕ} (ρ : H →* Mat n) : Prop := 0 < n ∧
  ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ v ∈ V, Matrix.mulVec (ρ g) v ∈ V) → V = ⊥ ∨ V = ⊤
def trF (H : Subgroup Γ) {n : ℕ} (ρ : H →* Mat n) : Γ → ℂ := e0 H fun x => (ρ x).trace
end grp
structure Dat (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) (A : Type) [CommRing A] [Algebra ℂ A] where
  act : Γ →* (A ≃ₐ[ℂ] A)
  cl : (Γ → ℂ) →ₐ[ℂ] A
  st : A →ₐ[ℂ] A
  u : A
  E : A →+ ℚ
  C : Subgroup Γ → Set A
  nrm : N.Normal
  cl_inj : Function.Injective cl
  act_cl : ∀ g f, act g (cl f) = cl fun x => f (g⁻¹ * x * g)
  st_cl : ∀ f, st (cl f) = cl fun x => f x⁻¹
  st_act : ∀ g a, st (act g a) = act g (st a)
  st_st : ∀ a, st (st a) = a
  u_ne : u ≠ 0
  u_act : ∀ g, act g u = u
  u_st : st u = u
  u_cl : ∀ f, u * cl f = f 1 • u
  E_act : ∀ g a, E (act g a) = E a
  supp : ∀ H, ∀ a ∈ C H, cl (subgroupIndicator₂ H) * a = a
  inv : ∀ H, ∀ a ∈ C H, ∀ h ∈ H, act h a = a
  conj : ∀ H g, ∀ a ∈ C H, act g a ∈ C (cj g H)
  dim : ∀ H, ∀ a ∈ C H, ∃ n : ℕ, 0 < n ∧ u * a = (n : ℂ) • u
  orth : ∀ H, ∀ a ∈ C H, ∀ b ∈ C H, E (a * st b) = if a = b then (Nat.card H : ℚ) else 0
  res : ∀ H' H, N ≤ H' → H' ≤ H → ∀ a ∈ C H, cl (subgroupIndicator₂ H') * a ∈ AddSubmonoid.closure (C H')
  ind : ∀ H' H, N ≤ H' → H' ≤ H → ∀ a ∈ C H',
    (Nat.card H' : ℂ)⁻¹ • ∑ h : H, act h a ∈ AddSubmonoid.closure (C H)
  tw : ∀ H, ∀ c ∈ C H, u * c = u → ∀ a ∈ C H, c * a ∈ C H
  chr : ∀ H, ∀ c ∈ C H, u * c = u → st c ∈ C H ∧ c * st c = cl (subgroupIndicator₂ H)
  art : ∀ (H : Subgroup Γ) (ψ : H →* ℂˣ), cl (ec H ψ) ∈ C H
  cen : ∀ H, ∀ a ∈ C H, ∀ n : ℕ, u * a = (n : ℂ) • u → ∃ ω ∈ C H, u * ω = u ∧
    ∀ g, cj g H = H → ∀ κ ∈ C H, u * κ = u → act g a = κ * a → act g ω = κ ^ n * ω
  restrictCharacter : ∀ H' H, N ≤ H' → H' ≤ H → ∀ c ∈ C H', u * c = u → ∃ c' ∈ C H, u * c' = u ∧
    cl (subgroupIndicator₂ N) * c' = ∏ q : H ⧸ H'.subgroupOf H, act (q.out : H) (cl (subgroupIndicator₂ N) * c)
namespace Dat
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)
def r (H : Subgroup Γ) (a : A) : A := D.cl (subgroupIndicator₂ H) * a
def i (H H' : Subgroup Γ) (a : A) : A := (Nat.card H' : ℂ)⁻¹ • ∑ h : H, D.act h a
def ip (H : Subgroup Γ) (a b : A) : ℚ := D.E (a * D.st b) / Nat.card H
def Dim (a : A) (n : ℂ) : Prop := D.u * a = n • D.u
def X (H : Subgroup Γ) : Set A := {c | c ∈ D.C H ∧ D.u * c = D.u}
def Inv (H : Subgroup Γ) (a : A) : Prop := ∀ h ∈ H, D.act h a = a
def T (H : Subgroup Γ) (a : A) : Set A := {b | b ∈ D.C H ∧ D.r N b = a}
def NonformalDescentInput (a : A) : Prop := ∀ (p : ℕ) (H₁ H : Subgroup Γ) (τ : Γ), N ≤ H₁ → Step p H₁ H → IsPGroup p H → τ ∈ H → τ ∉ H₁ →
  ∀ χ ∈ D.X N, ∀ b ∈ D.T H₁ (χ * a), ∀ κ ∈ D.X H₁, D.act τ b = κ * b →
  ∏ j ∈ Finset.range p, D.act (τ ^ j) κ = D.cl (subgroupIndicator₂ H₁) → ∃ l ∈ D.X H₁, D.act τ l * κ = l
def Fam (S : Subgroup Γ → Prop) (a : A) (t : Subgroup Γ → A) : Prop := ∀ Q, S Q → t Q ∈ D.T Q a ∧
  (∀ Q' ≤ Q, D.r Q' (t Q) = t Q') ∧ ∀ g, D.act g (t Q) = t (cj g Q)
end Dat
def All (P : ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) (A : Type) [CommRing A] [Algebra ℂ A], Dat Γ N A → Prop) : Prop :=
  ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) (A : Type) [CommRing A] [Algebra ℂ A] (D : Dat Γ N A), P Γ N A D
def ForAllDataOverTrivialSubgroup (P : ∀ (Γ : Type) [Group Γ] [Fintype Γ] (A : Type) [CommRing A] [Algebra ℂ A], Dat Γ ⊥ A → Prop) : Prop :=
  ∀ (Γ : Type) [Group Γ] [Fintype Γ] (A : Type) [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A), P Γ A D
def ForAllFiniteGroups (P : ∀ (Γ : Type) [Group Γ] [Fintype Γ], Prop) : Prop := ∀ (Γ : Type) [Group Γ] [Fintype Γ], P Γ
def CyclicQuotientStepsExist : Prop := ForAllFiniteGroups fun Γ _ _ =>
  (∀ H : Subgroup Γ, Group.IsSolvable H → H ≠ ⊥ → ∃ p H₁, Step p H₁ H) ∧
  (∀ (p : ℕ) (H : Subgroup Γ), p.Prime → IsPGroup p H → H ≠ ⊥ → ∃ H₁, Step p H₁ H) ∧
  (∀ p (H₁ H : Subgroup Γ), Step p H₁ H → (∃ τ ∈ H, τ ∉ H₁) ∧ (∀ τ ∈ H, τ ^ p ∈ H₁) ∧
    (∀ τ ∈ H, τ ∉ H₁ → ∀ h ∈ H, ∃ j : ℕ, ∃ x ∈ H₁, h = τ ^ j * x) ∧
    (∃ η : H →* ℂˣ, (∀ x, η x = 1 ↔ x.1 ∈ H₁) ∧ η ^ p = 1 ∧ inducedFunction H H₁ (subgroupIndicator₂ H₁) = ∑ j ∈ Finset.range p, ec H (η ^ j) ∧
      (∀ j, η ^ j = 1 ↔ p ∣ j)) ∧
    ∀ ψ : H₁ →* ℂˣ, (∀ h ∈ H, ∀ x y : H₁, (y : Γ) = h * x * h⁻¹ → ψ y = ψ x) →
      ∃ ψ' : H →* ℂˣ, ∀ (x : H₁) (y : H), (y : Γ) = x → ψ' y = ψ x) ∧
  (∀ (H : Subgroup Γ) (ψ : H →* ℂˣ), inducedFunction H (ψ.ker.map H.subtype) (subgroupIndicator₂ (ψ.ker.map H.subtype)) =
    ∑ j ∈ Finset.range (orderOf ψ), ec H (ψ ^ j)) ∧
  ∀ (H : Subgroup Γ) (ψ : H →* ℂˣ), (∀ x : H, PP (Subgroup.zpowers (x : Γ)) → ψ x = 1) → ψ = 1
def Coc {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] (Q : Subgroup Γ) (d : Ω → Γ → ℂˣ) : Prop :=
  (∀ c, ∀ x ∈ Q, ∀ y ∈ Q, x • c = c → y • c = c → d c (x * y) = d c x * d c y) ∧
  ∀ c, ∀ q ∈ Q, ∀ x ∈ Q, x • c = c → d (q • c) (q * x * q⁻¹) = d c x
def OrbitTransferSum : Prop := ForAllFiniteGroups fun Γ _ _ => ∀ (Ω : Type) [Fintype Ω] [MulAction Γ Ω], ∃ nm : (Ω → Γ → ℂˣ) → Γ → ℂˣ,
  (∀ Q d, Coc Q d → ∀ x ∈ Q, ∀ y ∈ Q, nm d (x * y) = nm d x * nm d y) ∧
  (∀ d d' x, nm (d * d') x = nm d x * nm d' x) ∧
  (∀ d x (z : ℂˣ), (∀ c (j : ℕ), x ^ j • c = c → d c (x ^ j) = z ^ j) → nm d x = z ^ Fintype.card Ω) ∧
  ∀ d d' x g, Coc (Subgroup.zpowers x) d → (∀ c (j : ℕ), x ^ j • c = c → d' (g • c) (g * x ^ j * g⁻¹) = d c (x ^ j)) →
    nm d' (g * x * g⁻¹) = nm d x
def StableCharactersExtend : Prop := ForAllFiniteGroups fun Γ _ _ => ∀ (H : Subgroup Γ) (f : Γ → ℂˣ),
  (∀ Q ≤ H, PP Q → ∀ x ∈ Q, ∀ y ∈ Q, f (x * y) = f x * f y) →
  (∀ h ∈ H, ∀ x ∈ H, PP (Subgroup.zpowers x) → f (h * x * h⁻¹) = f x) →
  ∃ ψ : H →* ℂˣ, ∀ x : H, PP (Subgroup.zpowers (x : Γ)) → ψ x = f x
def BrauerInductionSolvable : Prop := ForAllFiniteGroups fun Γ _ _ => ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (ψ : ∀ i, H i →* ℂˣ),
  (∀ i, Group.IsSolvable (H i)) ∧ (∑ i, (m i : ℂ) • inducedFunction ⊤ (H i) (ec (H i) (ψ i)) = 1) ∧ ∑ i with ψ i = 1, m i = 1
def IsScalarCharacterOn {Γ : Type} [Group Γ] {N G : Subgroup Γ} {n : ℕ} (θ : G →* Mat n) (χ : N →* ℂˣ) : Prop :=
  ∀ (x : N) (y : G), (y : Γ) = x → θ y = (χ x : ℂ) • (1 : Mat n)
def BrN : Prop := ForAllFiniteGroups fun Γ _ _ => ∀ (N G : Subgroup Γ), N.Normal → N ≤ G → ∀ (χ : N →* ℂˣ) (n : ℕ) (θ : G →* Mat n), 0 < n → IsScalarCharacterOn θ χ →
  ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (ψ : ∀ i, H i →* ℂˣ),
    (∀ i, N ≤ H i ∧ H i ≤ G ∧ ∀ (x : N) (y : H i), (y : Γ) = x → ψ i y = χ x) ∧
    trF G θ = ∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i)) ∧
    ∑ x, trF G θ x = Nat.card G * ((∑ i with ψ i = 1, m i : ℤ) : ℂ)
def CharacterTheoryFacts : Prop := ForAllFiniteGroups fun Γ _ _ => ∀ G : Subgroup Γ,
  (∀ n n' (θ : G →* Mat n) (θ' : G →* Mat n'), Irr θ → Irr θ' →
    ∑ x, trF G θ x * trF G θ' x⁻¹ = if trF G θ = trF G θ' then (Nat.card G : ℂ) else 0) ∧
  ∀ N : Subgroup Γ, N.Normal → N ≤ G → ∀ χ : N →* ℂˣ,
    (∀ n n' (θ : G →* Mat n) (θ' : G →* Mat n'), IsScalarCharacterOn θ χ → IsScalarCharacterOn θ' χ → ∃ σ : G →* Mat (n * n'), IsScalarCharacterOn σ (1 : N →* ℂˣ) ∧
      ∀ x, trF G σ x = trF G θ x * trF G θ' x⁻¹) ∧
    ((∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) → ∃ (I : Type) (_ : Fintype I) (n : I → ℕ)
      (θ : ∀ i, G →* Mat (n i)), (∀ i, Irr (θ i) ∧ IsScalarCharacterOn (θ i) χ) ∧ inducedFunction G N (ec N χ) = ∑ i, trF G (θ i))
def Bas : Prop := All fun Γ _ _ N A _ _ D =>
  (∀ H H' a b, D.Inv H b → D.ip H (D.i H H' a) b = D.ip H' a b) ∧
  (∀ H a b f, D.ip H (D.cl f * a) b = D.ip H a (D.cl (fun x => f x⁻¹) * b)) ∧
  (∀ H H' f a, D.Inv H a → D.i H H' (D.cl f * a) = D.cl (inducedFunction H H' f) * a) ∧
  (∀ H H' a b, D.Inv H b → D.i H H' (a * b) = D.i H H' a * b) ∧
  (∀ H H' a (n : ℂ), H' ≤ H → D.Dim a n → D.Dim (D.i H H' a) (H'.relIndex H * n)) ∧
  (∀ H, ∀ a ∈ AddSubgroup.closure (D.C H), D.ip H a a = 1 → ∀ n : ℕ, 0 < n → D.Dim a n → a ∈ D.C H) ∧
  (∀ H, ∀ a ∈ AddSubmonoid.closure (D.C H), ∃ S : Multiset A, (∀ c ∈ S, c ∈ D.C H) ∧ a = S.sum ∧
    ∀ c ∈ D.C H, D.ip H a c = S.count c ∧ D.ip H c a = S.count c) ∧
  (∀ H' H, N ≤ H' → H' ≤ H → (∀ a ∈ D.C H, D.r N a ∈ D.C N → D.r H' a ∈ D.C H') ∧ (∀ c ∈ D.X H, D.r H' c ∈ D.X H') ∧
    (∀ a ∈ AddSubgroup.closure (D.C H'), D.i H H' a ∈ AddSubgroup.closure (D.C H)) ∧
    ∀ S : Multiset A, (∀ c ∈ S, c ∈ D.C H) → ∀ a ∈ D.C H', ∀ m : ℕ, D.r H' S.sum = m • a →
      ∀ c ∈ S, ∃ k : ℕ, 0 < k ∧ D.r H' c = k • a) ∧
  ∀ H, D.cl (subgroupIndicator₂ H) ∈ D.X H ∧ (∀ ψ, D.cl (ec H ψ) ∈ D.X H) ∧ (∀ c ∈ D.X H, D.st c ∈ D.X H ∧ ∀ c' ∈ D.X H, c * c' ∈ D.X H) ∧
    ∀ g, ∀ c ∈ D.X H, D.act g c ∈ D.X (cj g H)
def Free : Prop := All fun Γ _ _ N A _ _ D => ∀ H, N ≤ H → ∀ a ∈ D.C H, D.r N a ∈ D.C N → ∀ ψ : H →* ℂˣ,
  (∀ x : H, x.1 ∈ N → ψ x = 1) → D.cl (ec H ψ) * a = a → ψ = 1
def Cyc : Prop := All fun Γ _ _ N A _ _ D => ∀ p H₁ H, N ≤ H₁ → Step p H₁ H →
  (∀ a ∈ D.C H₁, D.Inv H a → ∃ b ∈ D.C H, D.r H₁ b = a) ∧
  ∀ b ∈ D.C H, ∀ b' ∈ D.C H, D.r H₁ b ∈ D.C H₁ → D.r H₁ b = D.r H₁ b' →
    ∃ ψ : H →* ℂˣ, (∀ x : H, x.1 ∈ H₁ → ψ x = 1) ∧ b' = D.cl (ec H ψ) * b
def SolvableGaloisCharacter : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ H : Subgroup Γ, Group.IsSolvable H → ∀ c ∈ D.X H, D.r ⊥ c = D.cl (subgroupIndicator₂ ⊥) →
  ∃ ψ : H →* ℂˣ, c = D.cl (ec H ψ)
def Trans : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ H : Subgroup Γ, Group.IsSolvable H → ∀ a ∈ D.C ⊥, ∀ χ ∈ D.X ⊥, ∀ χ' ∈ D.X ⊥,
  D.Inv H χ → D.Inv H χ' → ∀ b ∈ D.T H (χ * a), ∀ b' ∈ D.T H (χ' * a), ∃ z ∈ D.X H, b = z * b' ∧ D.r ⊥ z * χ' = χ
def Tors : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ H : Subgroup Γ, Group.IsSolvable H → ∀ a ∈ D.C ⊥,
  ∀ b ∈ D.T H a, ∀ b' ∈ D.T H a, ∃! ψ : H →* ℂˣ, b = D.cl (ec H ψ) * b'
def CRc : Prop := All fun Γ _ _ N A _ _ D => ∀ a ∈ D.C N, ∀ n : ℕ, D.Dim a n → n.Coprime (Fintype.card Γ) → D.NonformalDescentInput a
def TwistDescendsToPrimePowerSubgroup : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, D.Inv ⊤ a → D.NonformalDescentInput a → ∀ P, PP P →
  ∃ χ ∈ D.X ⊥, D.Inv P χ ∧ (D.T P (χ * a)).Nonempty
def UniformTwistDescendsToSubgroups : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, D.Inv ⊤ a →
  (∀ P, PP P → ∃ χ ∈ D.X ⊥, D.Inv P χ ∧ (D.T P (χ * a)).Nonempty) →
  ∃ χ ∈ D.X ⊥, D.Inv ⊤ χ ∧ ∀ P, PP P → (D.T P (χ * a)).Nonempty
def DescentFromPGroups : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, D.Inv ⊤ a → ∀ p : ℕ, p.Prime →
  (∀ P : Subgroup Γ, IsPGroup p P → (D.T P a).Nonempty) → ∃ t, D.Fam (fun Q => IsPGroup p Q) a t
def FamilyFromPGroupFamilies : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, D.Inv ⊤ a →
  (∀ p : ℕ, p.Prime → ∃ t, D.Fam (fun Q => IsPGroup p Q) a t) → ∃ t, D.Fam (fun H => Group.IsSolvable H) a t
def DescentFromSolvableFamily : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, ∀ t, D.Fam (fun H => Group.IsSolvable H) a t → (D.T ⊤ a).Nonempty
def FormalDescent : Prop := ForAllDataOverTrivialSubgroup fun Γ _ _ A _ _ D => ∀ a ∈ D.C ⊥, D.Inv ⊤ a → D.NonformalDescentInput a →
  ∃ χ ∈ D.X ⊥, D.Inv ⊤ χ ∧ (D.T ⊤ (χ * a)).Nonempty
def FormalFibres : Prop := All fun Γ _ _ N A _ _ D => ∀ (G : Subgroup Γ), N ≤ G → ∀ a ∈ D.C N, (∀ g, D.act g a = a → g ∈ G) →
  ∀ χ : N →* ℂˣ, (∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) → ∀ b ∈ D.T G (D.cl (ec N χ) * a),
  (∀ n (θ : G →* Mat n), Irr θ → IsScalarCharacterOn θ χ⁻¹ → D.i ⊤ G (D.cl (trF G θ) * b) ∈ D.C ⊤ ∧
    ∀ n' (θ' : G →* Mat n'), Irr θ' → IsScalarCharacterOn θ' χ⁻¹ → D.i ⊤ G (D.cl (trF G θ) * b) = D.i ⊤ G (D.cl (trF G θ') * b) →
      trF G θ = trF G θ') ∧
  ∀ c ∈ D.C ⊤, D.ip N (D.r N c) a ≠ 0 → ∃ n, ∃ θ : G →* Mat n, Irr θ ∧ IsScalarCharacterOn θ χ⁻¹ ∧ c = D.i ⊤ G (D.cl (trF G θ) * b)
def ExE : Prop := ∀ (Γ : Type) [Group Γ] [Fintype Γ] (A : Type) [CommRing A] [Algebra ℂ A] (act : Γ →* (A ≃ₐ[ℂ] A))
  (J : Type) (H : J → Subgroup Γ) (x : J → A) (pole : J → Prop), (∀ j, ∀ h ∈ H j, act h (x j) = x j) →
  (∀ (I I' : Type) [Fintype I] [Fintype I'] (p : I → J) (q : I' → J),
    ∑ i, (Nat.card (H (p i)) : ℂ)⁻¹ • ∑ g, act g (x (p i)) = ∑ i, (Nat.card (H (q i)) : ℂ)⁻¹ • ∑ g, act g (x (q i)) →
    (Finset.univ.filter fun i => pole (p i)).card = (Finset.univ.filter fun i => pole (q i)).card) →
  ∃ E : A →+ ℚ, (∀ g a, E (act g a) = E a) ∧ ∀ j, E (x j) = if pole j then (Nat.card (H j) : ℚ) else 0
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace ClassFunctionInnerProduct
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem card_ne (H : Subgroup Γ) : Nat.card H ≠ 0 := Nat.card_pos.ne'

theorem E_inv (n : ℕ) (hn : n ≠ 0) (a : A) : D.E ((n : ℂ)⁻¹ • a) = (n : ℚ)⁻¹ * D.E a := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h : n • ((n : ℂ)⁻¹ • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : (n : ℚ) * D.E ((n : ℂ)⁻¹ • a) = D.E a := by
    conv_rhs => rw [← h]
    rw [map_nsmul]; simp
  have h3 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [← h2, inv_mul_cancel_left₀ h3]

theorem E_sum (H : Subgroup Γ) (x : A) : D.E (∑ h : H, D.act h x) = (Nat.card H : ℚ) * D.E x := by
  rw [map_sum]; simp [D.E_act, Nat.card_eq_fintype_card]

theorem st_inv {H : Subgroup Γ} {b : A} (hb : D.Inv H b) (h : H) : D.act h (D.st b) = D.st b := by
  rw [← D.st_act, hb h h.2]

theorem c1 (H H' : Subgroup Γ) (a b : A) (hb : D.Inv H b) : D.ip H (D.i H H' a) b = D.ip H' a b := by
  have h1 : D.i H H' a * D.st b = (Nat.card H' : ℂ)⁻¹ • ∑ h : H, D.act h (a * D.st b) := by
    simp only [Dat.i, smul_mul_assoc, Finset.sum_mul, map_mul, st_inv D hb]
  have h2 : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast card_ne H
  have h3 : (Nat.card H' : ℚ) ≠ 0 := by exact_mod_cast card_ne H'
  simp only [Dat.ip]
  rw [h1, E_inv D _ (card_ne H'), E_sum]
  field_simp

theorem c2 (H : Subgroup Γ) (a b : A) (f : Γ → ℂ) :
    D.ip H (D.cl f * a) b = D.ip H a (D.cl (fun x => f x⁻¹) * b) := by
  simp only [Dat.ip, map_mul, D.st_cl, inv_inv]
  have h : D.cl f * a * D.st b = a * (D.cl f * D.st b) := by ring
  rw [h]

theorem c3 (H H' : Subgroup Γ) (f : Γ → ℂ) (a : A) (ha : D.Inv H a) :
    D.i H H' (D.cl f * a) = D.cl (inducedFunction H H' f) * a := by
  have h : inducedFunction H H' f = (Nat.card H' : ℂ)⁻¹ • ∑ h : H, fun x => f ((h : Γ)⁻¹ * x * h) := by
    funext x; simp [inducedFunction, Finset.sum_apply]
  have h2 : ∀ h : H, D.act h (D.cl f * a) = D.cl (fun x => f ((h : Γ)⁻¹ * x * h)) * a := fun h => by
    rw [map_mul, D.act_cl, ha h h.2]
  rw [h, map_smul, map_sum]
  simp only [Dat.i, h2, smul_mul_assoc, Finset.sum_mul]

theorem c4 (H H' : Subgroup Γ) (a b : A) (hb : D.Inv H b) : D.i H H' (a * b) = D.i H H' a * b := by
  have h2 : ∀ h : H, D.act h (a * b) = D.act h a * b := fun h => by rw [map_mul, hb h h.2]
  simp only [Dat.i, h2, smul_mul_assoc, Finset.sum_mul]

theorem c5 (H H' : Subgroup Γ) (a : A) (n : ℂ) (hle : H' ≤ H) (ha : D.Dim a n) :
    D.Dim (D.i H H' a) (H'.relIndex H * n) := by
  have ha' : D.u * a = n • D.u := ha
  have h : ∀ h : H, D.u * D.act h a = n • D.u := fun h => by
    have h2 := congrArg (D.act h) ha'
    rw [map_mul, D.u_act, map_smul, D.u_act] at h2
    exact h2
  have hc : (Nat.card H : ℂ) = Nat.card H' * H'.relIndex H := by
    have h3 := Subgroup.relIndex_mul_relIndex ⊥ H' H bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h3
    exact_mod_cast h3.symm
  have hc' : (Nat.card H' : ℂ) ≠ 0 := by exact_mod_cast card_ne H'
  simp only [Dat.Dim, Dat.i, mul_smul_comm, Finset.mul_sum, h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← Nat.card_eq_fintype_card, hc]
  congr 1
  field_simp

theorem u_ind (H : Subgroup Γ) : D.u * D.cl (subgroupIndicator₂ H) = D.u := by
  rw [D.u_cl]; simp [subgroupIndicator₂, H.one_mem]

theorem u_r (H : Subgroup Γ) (x : A) : D.u * D.r H x = D.u * x := by
  rw [Dat.r, ← mul_assoc, u_ind]

theorem class_extendChar_mem_characters (H : Subgroup Γ) (ψ : H →* ℂˣ) : D.cl (ec H ψ) ∈ D.X H := by
  refine ⟨D.art H ψ, ?_⟩
  have h : ec H ψ 1 = 1 := by
    have h1 : (⟨1, H.one_mem⟩ : H) = 1 := rfl
    simp only [ec, e0, dif_pos H.one_mem, h1, map_one, Units.val_one]
  rw [D.u_cl, h, one_smul]

theorem ind_X (H : Subgroup Γ) : D.cl (subgroupIndicator₂ H) ∈ D.X H := by
  have h : subgroupIndicator₂ H = ec H 1 := by
    funext x
    by_cases hx : x ∈ H <;> simp [subgroupIndicator₂, ec, e0, hx]
  rw [h]; exact class_extendChar_mem_characters D H 1

theorem st_X (H : Subgroup Γ) {c : A} (hc : c ∈ D.X H) : D.st c ∈ D.X H := by
  refine ⟨(D.chr H c hc.1 hc.2).1, ?_⟩
  have h := congrArg D.st hc.2
  rw [map_mul, D.u_st] at h
  exact h

theorem mul_X (H : Subgroup Γ) {c c' : A} (hc : c ∈ D.X H) (hc' : c' ∈ D.X H) : c * c' ∈ D.X H := by
  refine ⟨D.tw H c hc.1 hc.2 c' hc'.1, ?_⟩
  rw [← mul_assoc, hc.2, hc'.2]

theorem act_X (H : Subgroup Γ) (g : Γ) {c : A} (hc : c ∈ D.X H) : D.act g c ∈ D.X (cj g H) := by
  refine ⟨D.conj H g c hc.1, ?_⟩
  have h := congrArg (D.act g) hc.2
  rw [map_mul, D.u_act] at h
  exact h

theorem smul_u {c c' : ℂ} (h : c • D.u = c' • D.u) : c = c' := by
  have h2 : (c - c') • D.u = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 D.u_ne

end ClassFunctionInnerProduct
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace ClassFunctionInnerProduct
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem innerProd_add_left (H : Subgroup Γ) (a a' b : A) : D.ip H (a + a') b = D.ip H a b + D.ip H a' b := by
  simp only [Dat.ip, add_mul, map_add, add_div]

theorem innerProd_add_right (H : Subgroup Γ) (a b b' : A) : D.ip H a (b + b') = D.ip H a b + D.ip H a b' := by
  simp only [Dat.ip, mul_add, map_add, add_div]

def ipL (H : Subgroup Γ) (b : A) : A →+ ℚ := AddMonoidHom.mk' (fun a => D.ip H a b) fun a a' => innerProd_add_left D H a a' b

def ipR (H : Subgroup Γ) (a : A) : A →+ ℚ := AddMonoidHom.mk' (fun b => D.ip H a b) fun b b' => innerProd_add_right D H a b b'

theorem innerProd_eq_ite_of_mem (H : Subgroup Γ) {a b : A} (ha : a ∈ D.C H) (hb : b ∈ D.C H) :
    D.ip H a b = if a = b then 1 else 0 := by
  have h : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast card_ne H
  rw [Dat.ip, D.orth H a ha b hb]
  split_ifs
  · exact div_self h
  · simp

theorem innerProd_multiset_sum_eq_count (H : Subgroup Γ) (S : Multiset A) (hS : ∀ c ∈ S, c ∈ D.C H) (c : A) (hc : c ∈ D.C H) :
    D.ip H S.sum c = S.count c ∧ D.ip H c S.sum = S.count c := by
  induction S using Multiset.induction_on with
  | empty => simp [Dat.ip]
  | cons x S ih =>
    have ih' := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
    have hx := hS x (Multiset.mem_cons_self x S)
    rw [Multiset.sum_cons, innerProd_add_left, innerProd_add_right, ih'.1, ih'.2, innerProd_eq_ite_of_mem D H hx hc, innerProd_eq_ite_of_mem D H hc hx,
      Multiset.count_cons]
    by_cases h : x = c
    · subst h
      simp [add_comm]
    · have h' : c ≠ x := fun e => h e.symm
      simp [h, h']

theorem uniq (H : Subgroup Γ) {S T : Multiset A} (hS : ∀ c ∈ S, c ∈ D.C H) (hT : ∀ c ∈ T, c ∈ D.C H)
    (h : S.sum = T.sum) : S = T := by
  ext c
  by_cases hc : c ∈ D.C H
  · have h1 := (innerProd_multiset_sum_eq_count D H S hS c hc).1
    have h2 := (innerProd_multiset_sum_eq_count D H T hT c hc).1
    rw [h, h2] at h1
    exact_mod_cast h1.symm
  · rw [Multiset.count_eq_zero_of_notMem fun e => hc (hS c e),
      Multiset.count_eq_zero_of_notMem fun e => hc (hT c e)]

theorem dimS (H : Subgroup Γ) (S : Multiset A) (hS : ∀ c ∈ S, c ∈ D.C H) :
    ∃ n : ℕ, (S ≠ 0 → 0 < n) ∧ D.u * S.sum = (n : ℂ) • D.u := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, fun h => absurd rfl h, by simp⟩
  | cons x S ih =>
    obtain ⟨m, _, hm⟩ := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
    obtain ⟨d, hd, hdu⟩ := D.dim H x (hS x (Multiset.mem_cons_self x S))
    exact ⟨d + m, fun _ => by omega, by rw [Multiset.sum_cons, mul_add, hdu, hm, Nat.cast_add, add_smul]⟩

theorem sum_cl (H : Subgroup Γ) (S : Multiset A) (hS : ∀ c ∈ S, c ∈ D.C H) :
    S.sum ∈ AddSubmonoid.closure (D.C H) :=
  AddSubmonoid.multiset_sum_mem _ S fun y hy => AddSubmonoid.subset_closure (hS y hy)

theorem resCl (H' H : Subgroup Γ) (h1 : N ≤ H') (h2 : H' ≤ H) {x : A}
    (hx : x ∈ AddSubmonoid.closure (D.C H)) : D.r H' x ∈ AddSubmonoid.closure (D.C H') := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact D.res H' H h1 h2 x hx
  | zero => simp [Dat.r]
  | add x y _ _ hx hy =>
    have h : D.r H' (x + y) = D.r H' x + D.r H' y := by simp only [Dat.r, mul_add]
    rw [h]; exact add_mem hx hy

theorem key (H : Subgroup Γ) {x y : A} (hx : x ∈ AddSubmonoid.closure (D.C H))
    (hy : y ∈ AddSubmonoid.closure (D.C H)) (h : x + y ∈ D.C H) : x = 0 ∨ y = 0 := by
  obtain ⟨X, hX, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure hx
  obtain ⟨Y, hY, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure hy
  have hXY : ∀ c ∈ X + Y, c ∈ D.C H := fun c hc => (Multiset.mem_add.mp hc).elim (hX c) (hY c)
  have h1 : X + Y = {X.sum + Y.sum} := by
    refine uniq D H hXY ?_ (by simp)
    intro c hc
    rw [Multiset.mem_singleton.mp hc]; exact h
  have h2 := congrArg Multiset.card h1
  rw [Multiset.card_add, Multiset.card_singleton] at h2
  have h3 : Multiset.card X = 0 ∨ Multiset.card Y = 0 := by omega
  rcases h3 with h3 | h3
  · left; rw [Multiset.card_eq_zero.mp h3]; simp
  · right; rw [Multiset.card_eq_zero.mp h3]; simp

theorem cons_of_ne {S : Multiset A} (h : S ≠ 0) : ∃ c S', S = c ::ₘ S' := by
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hc
  exact ⟨c, S', hS'⟩

theorem r_r {H' : Subgroup Γ} (h1 : N ≤ H') (a : A) : D.r N (D.r H' a) = D.r N a := by
  have h : D.cl (subgroupIndicator₂ N) * D.cl (subgroupIndicator₂ H') = D.cl (subgroupIndicator₂ N) := by
    rw [← map_mul]
    congr 1
    funext x
    by_cases hx : x ∈ N
    · simp [subgroupIndicator₂, hx, h1 hx]
    · simp [subgroupIndicator₂, hx]
  simp only [Dat.r]
  rw [← mul_assoc, h]

theorem c8a (H' H : Subgroup Γ) (h1 : N ≤ H') (h2 : H' ≤ H) (a : A) (ha : a ∈ D.C H)
    (hN : D.r N a ∈ D.C N) : D.r H' a ∈ D.C H' := by
  obtain ⟨S, hS, hsum⟩ := AddSubmonoid.exists_multiset_of_mem_closure (D.res H' H h1 h2 a ha)
  have hsum' : S.sum = D.r H' a := hsum
  have hb := r_r D h1 a
  obtain ⟨d, hd, hdu⟩ := D.dim N _ hN
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz : ∀ z : A, D.u * z = (d : ℂ) • D.u → z ≠ 0 := by
    rintro z hz rfl
    rw [mul_zero] at hz
    rcases smul_eq_zero.mp hz.symm with h | h
    · exact hd' h
    · exact D.u_ne h
  have hne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.sum_zero] at hsum'
    rw [← hsum', show D.r N (0 : A) = 0 by simp [Dat.r]] at hb
    exact hz _ hdu hb.symm
  obtain ⟨c, S', rfl⟩ := cons_of_ne hne
  have hc := hS c (Multiset.mem_cons_self c S')
  have hS' : ∀ y ∈ S', y ∈ D.C H' := fun y hy => hS y (Multiset.mem_cons_of_mem hy)
  have hx : D.r N c ∈ AddSubmonoid.closure (D.C N) := D.res N H' le_rfl h1 c hc
  have hy := resCl D N H' le_rfl h1 (sum_cl D H' S' hS')
  have hxy : D.r N c + D.r N S'.sum = D.r N a := by
    rw [← hb, ← hsum', Multiset.sum_cons]
    simp only [Dat.r, mul_add]
  rcases key D N hx hy (hxy ▸ hN) with h | h
  · exfalso
    obtain ⟨e, he, heu⟩ := D.dim H' c hc
    have h3 := u_r D N c
    rw [h, mul_zero, heu] at h3
    rcases smul_eq_zero.mp h3.symm with h4 | h4
    · exact he.ne' (by exact_mod_cast h4)
    · exact D.u_ne h4
  · have h0 : S' = 0 := by
      by_contra hne'
      obtain ⟨m, hm, hmu⟩ := dimS D H' S' hS'
      have h3 := u_r D N S'.sum
      rw [h, mul_zero, hmu] at h3
      rcases smul_eq_zero.mp h3.symm with h4 | h4
      · exact (hm hne').ne' (by exact_mod_cast h4)
      · exact D.u_ne h4
    subst h0
    rw [← hsum']
    simpa using hc

theorem c8b (H' H : Subgroup Γ) (h1 : N ≤ H') (h2 : H' ≤ H) (c : A) (hc : c ∈ D.X H) :
    D.r H' c ∈ D.X H' := by
  obtain ⟨S, hS, hsum⟩ := AddSubmonoid.exists_multiset_of_mem_closure (D.res H' H h1 h2 c hc.1)
  have hsum' : S.sum = D.r H' c := hsum
  have hu : D.u * D.r H' c = D.u := by rw [u_r]; exact hc.2
  refine ⟨?_, hu⟩
  have hne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.sum_zero] at hsum'
    rw [← hsum', mul_zero] at hu
    exact D.u_ne hu.symm
  obtain ⟨x, S', rfl⟩ := cons_of_ne hne
  have hx := hS x (Multiset.mem_cons_self x S')
  have hS' : ∀ y ∈ S', y ∈ D.C H' := fun y hy => hS y (Multiset.mem_cons_of_mem hy)
  obtain ⟨d, hd, hdu⟩ := D.dim H' x hx
  obtain ⟨m, hm, hmu⟩ := dimS D H' S' hS'
  have h3 : ((d + m : ℕ) : ℂ) • D.u = (1 : ℂ) • D.u := by
    rw [one_smul, Nat.cast_add, add_smul, ← hdu, ← hmu, ← mul_add, ← Multiset.sum_cons, hsum', hu]
  have h4 : d + m = 1 := by exact_mod_cast smul_u D h3
  have h0 : S' = 0 := by
    by_contra hne'
    have := hm hne'
    omega
  subst h0
  rw [← hsum']
  simpa using hx

theorem c8c (H' H : Subgroup Γ) (h1 : N ≤ H') (h2 : H' ≤ H) (a : A)
    (ha : a ∈ AddSubgroup.closure (D.C H')) : D.i H H' a ∈ AddSubgroup.closure (D.C H) := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    have h := D.ind H' H h1 h2 x hx
    have h3 : AddSubmonoid.closure (D.C H) ≤ (AddSubgroup.closure (D.C H)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr AddSubgroup.subset_closure
    exact h3 h
  | zero => simp [Dat.i]
  | add x y _ _ hx hy =>
    have h : D.i H H' (x + y) = D.i H H' x + D.i H H' y := by
      simp only [Dat.i, map_add, Finset.sum_add_distrib, smul_add]
    rw [h]; exact add_mem hx hy
  | neg x _ hx =>
    have h : D.i H H' (-x) = -D.i H H' x := by
      simp only [Dat.i, map_neg, Finset.sum_neg_distrib, smul_neg]
    rw [h]; exact neg_mem hx

theorem c8d (H' H : Subgroup Γ) (h1 : N ≤ H') (h2 : H' ≤ H) (S : Multiset A) (hS : ∀ c ∈ S, c ∈ D.C H)
    (a : A) (ha : a ∈ D.C H') (m : ℕ) (hm : D.r H' S.sum = m • a) (c : A) (hc : c ∈ S) :
    ∃ k : ℕ, 0 < k ∧ D.r H' c = k • a := by
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hc
  have hcC := hS c (Multiset.mem_cons_self c S')
  have hS' : ∀ y ∈ S', y ∈ D.C H := fun y hy => hS y (Multiset.mem_cons_of_mem hy)
  obtain ⟨T, hT, hTs⟩ := AddSubmonoid.exists_multiset_of_mem_closure (D.res H' H h1 h2 c hcC)
  obtain ⟨T', hT', hTs'⟩ := AddSubmonoid.exists_multiset_of_mem_closure (resCl D H' H h1 h2 (sum_cl D H S' hS'))
  have hTs2 : T.sum = D.r H' c := hTs
  have hadd : (T + T').sum = (Multiset.replicate m a).sum := by
    rw [Multiset.sum_add, hTs2, hTs', Multiset.sum_replicate, ← hm, Multiset.sum_cons]
    simp only [Dat.r, mul_add]
  have hall : ∀ y ∈ T + T', y ∈ D.C H' := fun y hy => (Multiset.mem_add.mp hy).elim (hT y) (hT' y)
  have heq := uniq D H' hall
    (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; exact ha) hadd
  have hrep : ∀ y ∈ T, y = a := fun y hy =>
    Multiset.eq_of_mem_replicate (heq ▸ Multiset.mem_add.mpr (Or.inl hy))
  have hT2 : T = Multiset.replicate (Multiset.card T) a := Multiset.eq_replicate_card.mpr hrep
  refine ⟨Multiset.card T, ?_, ?_⟩
  · obtain ⟨d, hd, hdu⟩ := D.dim H c hcC
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h3 := u_r D H' c
    rw [← hTs2, Multiset.card_eq_zero.mp h0, Multiset.sum_zero, mul_zero, hdu] at h3
    rcases smul_eq_zero.mp h3.symm with h4 | h4
    · exact hd.ne' (by exact_mod_cast h4)
    · exact D.u_ne h4
  · rw [← hTs2]
    conv_lhs => rw [hT2]
    rw [Multiset.sum_replicate]

end ClassFunctionInnerProduct
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace ClassFunctionInnerProduct
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem exF (H : Subgroup Γ) {a : A} (ha : a ∈ AddSubgroup.closure (D.C H)) :
    ∃ f : A →₀ ℤ, (∀ c ∈ f.support, c ∈ D.C H) ∧ a = ∑ c ∈ f.support, f c • c := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    refine ⟨Finsupp.single x 1, fun c hc => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]; exact hx
    · rw [Finsupp.support_single x one_ne_zero]; simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨f + g, fun c hc => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
      · exact hf c h
      · exact hg c h
    · have e := Finsupp.sum_add_index' (f := f) (g := g) (h := fun c (n : ℤ) => n • c)
        (fun c => zero_smul ℤ c) (fun c m n => add_smul m n c)
      simp only [Finsupp.sum] at e
      exact e.symm
  | neg x _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨-f, fun c hc => hf c (by simpa using hc), ?_⟩
    simp [Finsupp.support_neg]

theorem ip_sum_support_eq_coeff (H : Subgroup Γ) (f : A →₀ ℤ) (hf : ∀ c ∈ f.support, c ∈ D.C H) (c : A) (hc : c ∈ D.C H) :
    D.ip H (∑ x ∈ f.support, f x • x) c = (f c : ℚ) := by
  have h : ∀ x ∈ f.support, ipL D H c (f x • x) = if x = c then (f x : ℚ) else 0 := fun x hx => by
    rw [map_zsmul]
    change f x • D.ip H x c = _
    rw [innerProd_eq_ite_of_mem D H (hf x hx) hc]
    split_ifs <;> simp
  change ipL D H c _ = _
  rw [map_sum, Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with h2
  · rfl
  · simp [Finsupp.notMem_support_iff.mp h2]

theorem innerProd_self_eq_sum_sq (H : Subgroup Γ) (f : A →₀ ℤ) (hf : ∀ c ∈ f.support, c ∈ D.C H) :
    D.ip H (∑ x ∈ f.support, f x • x) (∑ x ∈ f.support, f x • x) = ((∑ x ∈ f.support, f x ^ 2 : ℤ) : ℚ) := by
  have h : ∀ x ∈ f.support, ipR D H (∑ y ∈ f.support, f y • y) (f x • x) = ((f x ^ 2 : ℤ) : ℚ) := fun x hx => by
    rw [map_zsmul]
    change f x • D.ip H _ x = _
    rw [ip_sum_support_eq_coeff D H f hf x (hf x hx)]
    push_cast
    simp [sq]
  conv_lhs => rw [show D.ip H (∑ x ∈ f.support, f x • x) (∑ x ∈ f.support, f x • x) =
    ipR D H (∑ x ∈ f.support, f x • x) (∑ x ∈ f.support, f x • x) from rfl]
  conv_lhs => rw [map_sum (ipR D H (∑ x ∈ f.support, f x • x))]
  rw [Finset.sum_congr rfl h]
  push_cast
  rfl

theorem c6 (H : Subgroup Γ) (a : A) (ha : a ∈ AddSubgroup.closure (D.C H)) (h1 : D.ip H a a = 1)
    (n : ℕ) (hn : 0 < n) (hd : D.Dim a n) : a ∈ D.C H := by
  obtain ⟨f, hf, rfl⟩ := exF D H ha
  rw [innerProd_self_eq_sum_sq D H f hf] at h1
  have hs : ∑ x ∈ f.support, f x ^ 2 = 1 := by exact_mod_cast h1
  have hcard : (f.support.card : ℤ) ≤ 1 := by
    rw [← hs, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun x hx => ?_
    have h0 : f x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have : 0 < f x ^ 2 := by positivity
    omega
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he] at hs
    simp at hs
  have hone : f.support.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hone
  have hcm : c ∈ D.C H := hf c (by rw [hc]; exact Finset.mem_singleton_self c)
  rw [hc, Finset.sum_singleton] at hs
  have hd' : D.u * ∑ x ∈ f.support, f x • x = (n : ℂ) • D.u := hd
  rw [hc, Finset.sum_singleton] at hd' ⊢
  have hs2 : f c * f c = 1 := by rw [← sq]; exact hs
  rcases mul_self_eq_one_iff.mp hs2 with h | h
  · rw [h, one_smul]; exact hcm
  · exfalso
    obtain ⟨d, hdp, hdu⟩ := D.dim H c hcm
    rw [h, neg_smul, one_smul, mul_neg, hdu, ← neg_smul] at hd'
    have h3 := smul_u D hd'
    have h4 : (-(d : ℤ)) = (n : ℤ) := by exact_mod_cast h3
    omega

end ClassFunctionInnerProduct

theorem bas : Bas := by
  intro Γ _ _ N A _ _ D
  refine ⟨ClassFunctionInnerProduct.c1 D, fun H a b f => ClassFunctionInnerProduct.c2 D H a b f, ClassFunctionInnerProduct.c3 D,
    ClassFunctionInnerProduct.c4 D, fun H H' a n h => ClassFunctionInnerProduct.c5 D H H' a n h, ClassFunctionInnerProduct.c6 D, ?_, ?_, ?_⟩
  · intro H a ha
    obtain ⟨S, hS, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure ha
    exact ⟨S, hS, rfl, fun c hc => ClassFunctionInnerProduct.innerProd_multiset_sum_eq_count D H S hS c hc⟩
  · intro H' H h1 h2
    exact ⟨ClassFunctionInnerProduct.c8a D H' H h1 h2, ClassFunctionInnerProduct.c8b D H' H h1 h2, ClassFunctionInnerProduct.c8c D H' H h1 h2,
      fun S hS a ha m hm c hc => ClassFunctionInnerProduct.c8d D H' H h1 h2 S hS a ha m hm c hc⟩
  · intro H
    exact ⟨ClassFunctionInnerProduct.ind_X D H, ClassFunctionInnerProduct.class_extendChar_mem_characters D H, fun c hc => ⟨ClassFunctionInnerProduct.st_X D H hc, fun c' hc' => ClassFunctionInnerProduct.mul_X D H hc hc'⟩,
      fun g c hc => ClassFunctionInnerProduct.act_X D H g hc⟩

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace BrauerInducedCharacters
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem sum_chr {S : Type} [Group S] [Fintype S] (l : S →* ℂˣ) :
    ∑ s, (l s : ℂ) = if l = 1 then (Fintype.card S : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨a, ha⟩ : ∃ a, l a ≠ 1 := by
      by_contra c
      push Not at c
      exact h (MonoidHom.ext c)
    have e : (l a : ℂ) * ∑ s, (l s : ℂ) = ∑ s, (l s : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun s => ?_
      simp
    have : ((l a : ℂ) - 1) * ∑ s, (l s : ℂ) = 0 := by rw [sub_mul, e, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (Units.ext (by simpa [sub_eq_zero] using h0)) ha
    · exact h0

theorem sum_sub (H : Subgroup Γ) (F : Γ → ℂ) (h : ∀ x, x ∉ H → F x = 0) :
    ∑ x, F x = ∑ x : H, F x := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (by simp) F]
  exact (Finset.sum_subset (Finset.subset_univ _) (by simpa using h)).symm

theorem extendChar_apply_coe (H : Subgroup Γ) (ψ : H →* ℂˣ) (x : H) : ec H ψ x = ψ x := by
  simp [ec, e0]

theorem ec_eq_zero_of_notMem (H : Subgroup Γ) (ψ : H →* ℂˣ) {x : Γ} (h : x ∉ H) : ec H ψ x = 0 := by
  simp [ec, e0, h]

theorem extendChar_coe_mul (H : Subgroup Γ) (ψ : H →* ℂˣ) (k : H) (x : Γ) :
    ec H ψ (k * x) = ψ k * ec H ψ x := by
  by_cases h : x ∈ H
  · have := extendChar_apply_coe H ψ (k * ⟨x, h⟩)
    rw [Subgroup.coe_mul] at this
    rw [this, show ec H ψ x = ψ ⟨x, h⟩ from extendChar_apply_coe H ψ ⟨x, h⟩]
    simp
  · rw [ec_eq_zero_of_notMem H ψ h, ec_eq_zero_of_notMem H ψ (fun c => h ((Subgroup.mul_mem_cancel_left H k.2).1 c))]
    simp

theorem sum_extendChar_eq_ite (H : Subgroup Γ) (ψ : H →* ℂˣ) :
    ∑ x, ec H ψ x = if ψ = 1 then (Nat.card H : ℂ) else 0 := by
  rw [sum_sub H _ fun x h => ec_eq_zero_of_notMem H ψ h]
  simp only [extendChar_apply_coe]
  rw [sum_chr ψ, Nat.card_eq_fintype_card]

theorem sum_inducedFunction_extendChar (G H : Subgroup Γ) (ψ : H →* ℂˣ) :
    ∑ x, inducedFunction G H (ec H ψ) x = if ψ = 1 then (Nat.card G : ℂ) else 0 := by
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have i : ∀ g : G, ∑ x, ec H ψ ((g : Γ)⁻¹ * x * g) = ∑ x, ec H ψ x := fun g =>
    Fintype.sum_equiv ((Equiv.mulLeft (g : Γ)⁻¹).trans (Equiv.mulRight (g : Γ))) _ _ fun x => by simp
  simp only [inducedFunction]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [i, sum_extendChar_eq_ite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := G)]
  split_ifs
  · field_simp
  · simp

def P (N : Subgroup Γ) (χ : N →* ℂˣ) (f : Γ → ℂ) (g : Γ) : ℂ :=
  (Nat.card N : ℂ)⁻¹ * ∑ n : N, f (g * n) * (χ n : ℂ)⁻¹

theorem P_fix (N : Subgroup Γ) (χ : N →* ℂˣ) (f : Γ → ℂ) (h : ∀ x (n : N), f (x * n) = χ n * f x) :
    P N χ f = f := by
  funext g
  have hc : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only [P, h]
  have : ∀ n : N, (χ n : ℂ) * f g * (χ n : ℂ)⁻¹ = f g := fun n => by
    have := (χ n).ne_zero
    field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card] at hc ⊢
  field_simp

theorem P_sum {I : Type} [Fintype I] (N : Subgroup Γ) (χ : N →* ℂˣ) (c : I → ℂ) (F : I → Γ → ℂ) :
    P N χ (∑ i, c i • F i) = ∑ i, c i • P N χ (F i) := by
  funext g
  simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  ring

def lam (H N : Subgroup Γ) (ψ : H →* ℂˣ) (χ : N →* ℂˣ) : (H ⊓ N : Subgroup Γ) →* ℂˣ :=
  ψ.comp (Subgroup.inclusion inf_le_left) * (χ.comp (Subgroup.inclusion inf_le_right))⁻¹

def R (H N : Subgroup Γ) (ψ : H →* ℂˣ) (χ : N →* ℂˣ) (y : Γ) : ℂ :=
  ∑ n : N, ec H ψ (y * n) * (χ n : ℂ)⁻¹

theorem R_out (H N : Subgroup Γ) [N.Normal] (ψ : H →* ℂˣ) (χ : N →* ℂˣ) {y : Γ} (hy : y ∉ H ⊔ N) :
    R H N ψ χ y = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [ec_eq_zero_of_notMem H ψ, zero_mul]
  intro c
  exact hy (Subgroup.mem_sup_of_normal_right.2 ⟨_, c, (n : Γ)⁻¹, N.inv_mem n.2, by simp⟩)

theorem R_in (H N : Subgroup Γ) (ψ : H →* ℂˣ) (χ : N →* ℂˣ) (k : H) (n₀ : N) :
    R H N ψ χ (k * n₀) = ψ k * χ n₀ * ∑ s, (lam H N ψ χ s : ℂ) := by
  have a : R H N ψ χ (k * n₀) = ∑ n : N, ψ k * χ n₀ * (ec H ψ n * (χ n : ℂ)⁻¹) := by
    refine Fintype.sum_equiv (Equiv.mulLeft n₀) _ _ fun n => ?_
    have := (χ n₀).ne_zero
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, Units.val_mul, ← mul_assoc]
    rw [mul_assoc (k : Γ), extendChar_coe_mul]
    field_simp
  rw [a, ← Finset.mul_sum]
  congr 1
  let F : Γ → ℂ := fun x => if h : x ∈ N then ec H ψ x * (χ ⟨x, h⟩ : ℂ)⁻¹ else 0
  have o : ∀ x, x ∉ N → F x = 0 := fun x h => by simp [F, h]
  have o' : ∀ x, x ∉ H ⊓ N → F x = 0 := fun x h => by
    by_cases hN : x ∈ N
    · have : x ∉ H := fun c => h ⟨c, hN⟩
      simp [F, hN, ec_eq_zero_of_notMem H ψ this]
    · exact o x hN
  have b : ∑ n : N, ec H ψ n * (χ n : ℂ)⁻¹ = ∑ n : N, F n :=
    Finset.sum_congr rfl fun n _ => by simp [F]
  rw [b, ← sum_sub N F o, sum_sub (H ⊓ N) F o']
  refine Finset.sum_congr rfl fun s _ => ?_
  have e := extendChar_apply_coe H ψ ⟨s, s.2.1⟩
  simp only [F, lam, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  rw [e, dif_pos (show (s : Γ) ∈ N from s.2.2)]
  rfl

theorem card_sup (H N : Subgroup Γ) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup Γ) * Nat.card (H ⊓ N : Subgroup Γ) = Nat.card H * Nat.card N := by
  have a := Subgroup.relIndex_mul_relIndex ⊥ N (H ⊔ N) bot_le le_sup_right
  have b := Subgroup.relIndex_mul_relIndex ⊥ (H ⊓ N) H bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left] at a b
  rw [Subgroup.relIndex_bot_left] at a b
  rw [Subgroup.relIndex_sup_right] at a
  have c : (H ⊓ N).relIndex H = N.relIndex H := by rw [inf_comm]; exact Subgroup.inf_relIndex_right _ _
  rw [c] at b
  rw [← a, ← b]
  ring

theorem ext_chr (H N : Subgroup Γ) [hN : N.Normal] (ψ : H →* ℂˣ) (χ : N →* ℂˣ)
    (hi : ∀ h ∈ H, ∀ x y : N, (y : Γ) = h * x * h⁻¹ → χ y = χ x) (hg : lam H N ψ χ = 1) :
    ∃ ψ' : (H ⊔ N : Subgroup Γ) →* ℂˣ, ∀ (k : H) (n : N) (y : (H ⊔ N : Subgroup Γ)),
      (y : Γ) = k * n → ψ' y = ψ k * χ n := by
  have dec : ∀ y : (H ⊔ N : Subgroup Γ), ∃ (k : H) (n : N), (y : Γ) = k * n := fun y => by
    obtain ⟨k, hk, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 y.2
    exact ⟨⟨k, hk⟩, ⟨n, hn⟩, e.symm⟩
  choose a b hab using dec
  have uniq : ∀ (k k' : H) (n n' : N), (k : Γ) * n = k' * n' → ψ k * χ n = ψ k' * χ n' := by
    intro k k' n n' e
    have e1 : ((k'⁻¹ * k : H) : Γ) = ((n' * n⁻¹ : N) : Γ) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact e
    let s : (H ⊓ N : Subgroup Γ) := ⟨_, (k'⁻¹ * k).2, e1 ▸ (n' * n⁻¹).2⟩
    have e2 : lam H N ψ χ s = 1 := by rw [hg]; rfl
    have e3 : ψ (k'⁻¹ * k) = χ (n' * n⁻¹) := by
      simp only [lam, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply] at e2
      have i1 : Subgroup.inclusion inf_le_left s = k'⁻¹ * k := Subtype.ext rfl
      have i2 : Subgroup.inclusion inf_le_right s = n' * n⁻¹ := Subtype.ext e1
      rw [i1, i2] at e2
      exact mul_inv_eq_one.1 e2
    rw [map_mul, map_mul, map_inv, map_inv] at e3
    rw [inv_mul_eq_iff_eq_mul] at e3
    rw [e3, mul_assoc, mul_assoc, mul_comm (χ n'), mul_assoc, inv_mul_cancel_left]
  refine ⟨MonoidHom.mk' (fun y => ψ (a y) * χ (b y)) ?_, fun k n y e => ?_⟩
  · intro y z
    let c : N := ⟨(a z : Γ)⁻¹ * b y * a z, by simpa using hN.conj_mem _ (b y).2 (a z : Γ)⁻¹⟩
    have e : (a (y * z) : Γ) * b (y * z) = ((a y * a z : H) : Γ) * ((c * b z : N) : Γ) := by
      rw [← hab (y * z)]
      simp only [Subgroup.coe_mul, c]
      rw [hab y, hab z]
      group
    have e' := uniq _ _ _ _ e
    have hc : χ c = χ (b y) := hi _ (H.inv_mem (a z).2) _ _ (by simp [c])
    rw [e', map_mul, map_mul, hc]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · exact uniq _ _ _ _ ((hab y).symm.trans e)
end BrauerInducedCharacters
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace BrauerInducedCharacters
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem P_ind (G H N : Subgroup Γ) [hN : N.Normal] (ψ : H →* ℂˣ) (χ : N →* ℂˣ)
    (hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) (g : Γ) :
    P N χ (inducedFunction G H (ec H ψ)) g =
      (Nat.card N : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * ∑ x : G, R H N ψ χ ((x : Γ)⁻¹ * g * x)) := by
  simp only [P, inducedFunction]
  congr 1
  have t : ∀ x : G, R H N ψ χ ((x : Γ)⁻¹ * g * x) =
      ∑ n : N, ec H ψ ((x : Γ)⁻¹ * (g * n) * x) * (χ n : ℂ)⁻¹ := fun x => by
    symm
    refine Fintype.sum_equiv (MulAut.conjNormal (x : Γ)⁻¹ : MulAut N).toEquiv _ _ fun n => ?_
    have e : ((MulAut.conjNormal (x : Γ)⁻¹ n : N) : Γ) = (x : Γ)⁻¹ * n * x := by simp
    have c : χ (MulAut.conjNormal (x : Γ)⁻¹ n) = χ n := hi _ (G.inv_mem x.2) _ _ (by simp)
    show _ = ec H ψ (_ * ((MulAut.conjNormal (x : Γ)⁻¹ n : N) : Γ)) *
      (χ (MulAut.conjNormal (x : Γ)⁻¹ n) : ℂ)⁻¹
    rw [e, c]
    congr 2
    group
  simp only [t, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem P_good (G H N : Subgroup Γ) [hN : N.Normal] (ψ : H →* ℂˣ) (χ : N →* ℂˣ)
    (hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) (hg : lam H N ψ χ = 1)
    (ψ' : (H ⊔ N : Subgroup Γ) →* ℂˣ)
    (hs : ∀ (k : H) (n : N) (y : (H ⊔ N : Subgroup Γ)), (y : Γ) = k * n → ψ' y = ψ k * χ n) :
    P N χ (inducedFunction G H (ec H ψ)) = inducedFunction G (H ⊔ N) (ec (H ⊔ N) ψ') := by
  funext g
  have r : ∀ y, R H N ψ χ y = (Nat.card (H ⊓ N : Subgroup Γ) : ℂ) * ec (H ⊔ N) ψ' y := fun y => by
    by_cases h : y ∈ H ⊔ N
    · obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
      have e := extendChar_apply_coe (H ⊔ N) ψ' ⟨_, h⟩
      have e' := hs ⟨k, hk⟩ ⟨n, hn⟩ ⟨_, h⟩ rfl
      rw [show ((k * n : Γ)) = (((⟨k, hk⟩ : H) : Γ) * ((⟨n, hn⟩ : N) : Γ)) from rfl, R_in, hg, sum_chr]
      simp only [if_true]
      rw [show ((((⟨k, hk⟩ : H) : Γ) * ((⟨n, hn⟩ : N) : Γ))) = (k * n : Γ) from rfl, e, e']
      rw [Nat.card_eq_fintype_card]
      simp only [Units.val_mul]
      ring
    · rw [R_out H N ψ χ h, ec_eq_zero_of_notMem _ _ h, mul_zero]
  rw [P_ind G H N ψ χ hi g]
  simp only [r, inducedFunction]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
  congr 1
  have h1 : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h3 : (Nat.card (H ⊔ N : Subgroup Γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hc : (Nat.card (H ⊔ N : Subgroup Γ) : ℂ) * (Nat.card (H ⊓ N : Subgroup Γ) : ℂ) =
      (Nat.card H : ℂ) * (Nat.card N : ℂ) := by exact_mod_cast card_sup H N
  field_simp
  linear_combination hc

theorem P_bad (G H N : Subgroup Γ) [hN : N.Normal] (ψ : H →* ℂˣ) (χ : N →* ℂˣ)
    (hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) (hg : lam H N ψ χ ≠ 1) :
    P N χ (inducedFunction G H (ec H ψ)) = 0 := by
  funext g
  have r : ∀ y, R H N ψ χ y = 0 := fun y => by
    by_cases h : y ∈ H ⊔ N
    · obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
      rw [show ((k * n : Γ)) = (((⟨k, hk⟩ : H) : Γ) * ((⟨n, hn⟩ : N) : Γ)) from rfl, R_in, sum_chr,
        if_neg hg, mul_zero]
    · exact R_out H N ψ χ h
  rw [P_ind G H N ψ χ hi g]
  simp [r]

theorem count (G : Subgroup Γ) {I : Type} [Fintype I] (m : I → ℤ) (H : I → Subgroup Γ)
    (ψ : ∀ i, H i →* ℂˣ) (f : Γ → ℂ) (h : f = ∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i))) :
    ∑ x, f x = Nat.card G * ((∑ i with ψ i = 1, m i : ℤ) : ℂ) := by
  subst h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_inducedFunction_extendChar]
  push_cast
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_comm]

theorem sum_good {I A : Type} [Fintype I] [AddCommMonoid A] (p : I → Prop) [Fintype {i // p i}] (c : I → A)
    (h : ∀ i, ¬ p i → c i = 0) : ∑ i, c i = ∑ i : {i // p i}, c i := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) c]
  exact (Finset.sum_subset (Finset.subset_univ _) (by simpa using h)).symm

def mp (G : Subgroup Γ) (K : Subgroup G) : Subgroup Γ := K.map G.subtype
def mq (G : Subgroup Γ) (K : Subgroup G) (φ : K →* ℂˣ) : mp G K →* ℂˣ :=
  φ.comp (K.equivMapOfInjective G.subtype G.subtype_injective).symm.toMonoidHom

theorem mp_le (G : Subgroup Γ) (K : Subgroup G) : mp G K ≤ G := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem extendChar_map_subtype_apply (G : Subgroup Γ) (K : Subgroup G) (φ : K →* ℂˣ) (y : G) :
    ec (mp G K) (mq G K φ) y = ec K φ y := by
  by_cases h : y ∈ K
  · have e := extendChar_apply_coe (mp G K) (mq G K φ) (K.equivMapOfInjective G.subtype G.subtype_injective ⟨y, h⟩)
    have e' : ((K.equivMapOfInjective G.subtype G.subtype_injective ⟨y, h⟩ : mp G K) : Γ) = y := rfl
    rw [e'] at e
    have e2 : (mq G K φ) (K.equivMapOfInjective G.subtype G.subtype_injective ⟨y, h⟩) = φ ⟨y, h⟩ := by
      show φ ((K.equivMapOfInjective G.subtype G.subtype_injective).symm
        (K.equivMapOfInjective G.subtype G.subtype_injective ⟨y, h⟩)) = _
      rw [MulEquiv.symm_apply_apply]
    rw [e, e2, show ec K φ y = φ ⟨y, h⟩ from extendChar_apply_coe K φ ⟨y, h⟩]
  · rw [ec_eq_zero_of_notMem K φ h, ec_eq_zero_of_notMem]
    exact fun c => h ((Subgroup.mem_map_iff_mem G.subtype_injective).1 c)

theorem tr_ind (G : Subgroup Γ) (K : Subgroup G) (φ : K →* ℂˣ) (y : G) :
    inducedFunction G (mp G K) (ec (mp G K) (mq G K φ)) y = inducedFunction ⊤ K (ec K φ) y := by
  have c : Nat.card (mp G K) = Nat.card K :=
    (Nat.card_congr (K.equivMapOfInjective G.subtype G.subtype_injective).toEquiv).symm
  simp only [inducedFunction, c]
  congr 1
  refine Fintype.sum_equiv Subgroup.topEquiv.symm.toEquiv _ _ fun h => ?_
  have := extendChar_map_subtype_apply G K φ ((h : G)⁻¹ * y * h)
  simpa using this

theorem tr_out (G L : Subgroup Γ) (hL : L ≤ G) (ψ : L →* ℂˣ) {x : Γ} (hx : x ∉ G) :
    inducedFunction G L (ec L ψ) x = 0 := by
  simp only [inducedFunction]
  rw [Finset.sum_eq_zero, mul_zero]
  intro g _
  refine ec_eq_zero_of_notMem L ψ fun c => hx ?_
  have := G.mul_mem (G.mul_mem g.2 (hL c)) (G.inv_mem g.2)
  simpa [mul_assoc] using this
end BrauerInducedCharacters
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace FrobeniusReciprocityInduction
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem ind_mul (H H' : Subgroup Γ) : subgroupIndicator₂ H * subgroupIndicator₂ H' = subgroupIndicator₂ (H ⊓ H') := by
  funext x
  by_cases h : x ∈ H <;> by_cases h' : x ∈ H' <;> simp [subgroupIndicator₂, h, h']

theorem extendChar_mul_subgroupIndicator (H : Subgroup Γ) (ψ : H →* ℂˣ) : ec H ψ * subgroupIndicator₂ H = ec H ψ := by
  funext x
  by_cases h : x ∈ H <;> simp [subgroupIndicator₂, ec, e0, h]

theorem extendChar_one₂ (H : Subgroup Γ) : ec H 1 = subgroupIndicator₂ H := by
  funext x
  by_cases h : x ∈ H <;> simp [subgroupIndicator₂, ec, e0, h]

theorem ec_inv_mul_ec (H : Subgroup Γ) (ψ : H →* ℂˣ) : ec H ψ⁻¹ * ec H ψ = subgroupIndicator₂ H := by
  funext x
  by_cases h : x ∈ H <;> simp [subgroupIndicator₂, ec, e0, h]

theorem r_r {H H' : Subgroup Γ} (h : H' ≤ H) (a : A) : D.r H' (D.r H a) = D.r H' a := by
  simp only [Dat.r]
  rw [← mul_assoc, ← map_mul, ind_mul, inf_eq_left.2 h]

theorem st_ind (H : Subgroup Γ) : D.st (D.cl (subgroupIndicator₂ H)) = D.cl (subgroupIndicator₂ H) := by
  rw [D.st_cl]; congr 1; funext x; simp [subgroupIndicator₂]

theorem mul_st_r (H : Subgroup Γ) (x y : A) : x * D.st (D.r H y) = D.r H x * D.st y := by
  simp only [Dat.r, map_mul, st_ind]; ring

theorem innerProd_restrict_right (K H : Subgroup Γ) {x : A} (hx : D.r H x = x) (y : A) : D.ip K x (D.r H y) = D.ip K x y := by
  simp only [Dat.ip, mul_st_r, hx]

theorem card_ne (H : Subgroup Γ) : (Nat.card H : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.card_pos (α := H)).ne'

theorem innerProd_orthonormal {H : Subgroup Γ} {a b : A} (ha : a ∈ D.C H) (hb : b ∈ D.C H) : D.ip H a b = if a = b then 1 else 0 := by
  rw [Dat.ip, D.orth H a ha b hb]
  split_ifs
  · exact div_self (card_ne H)
  · simp

theorem innerProd_finset_sum_left {I : Type} (s : Finset I) (H : Subgroup Γ) (x : I → A) (b : A) :
    D.ip H (∑ i ∈ s, x i) b = ∑ i ∈ s, D.ip H (x i) b := by
  simp only [Dat.ip, Finset.sum_mul, map_sum, Finset.sum_div]

theorem innerProd_zsmul_left (m : ℤ) (H : Subgroup Γ) (x b : A) : D.ip H (m • x) b = m * D.ip H x b := by
  rw [Dat.ip, Dat.ip, smul_mul_assoc, map_zsmul, zsmul_eq_mul, mul_div_assoc]

theorem inv_i (H H' : Subgroup Γ) (a : A) : D.Inv H (D.i H H' a) := by
  intro h hh
  simp only [Dat.i, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ fun x => ?_
  simp [map_mul]

theorem tw_mem (H : Subgroup Γ) (ψ : H →* ℂˣ) {a : A} (ha : a ∈ D.C H) : D.cl (ec H ψ) * a ∈ D.C H :=
  D.tw H _ (D.art H ψ) (by
    have : (⟨1, H.one_mem⟩ : H) = 1 := rfl
    rw [D.u_cl]; simp [ec, e0, H.one_mem, this]) a ha

theorem cl_ec_mul_r (H : Subgroup Γ) (ψ : H →* ℂˣ) (a : A) : D.cl (ec H ψ) * D.r H a = D.cl (ec H ψ) * a := by
  rw [Dat.r, ← mul_assoc, ← map_mul, extendChar_mul_subgroupIndicator]

include D in
theorem cj_N_eq_self (g : Γ) : cj g N = N := by
  have := D.nrm
  ext x
  simp only [cj, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact this.conj_mem y hy g
  · intro hx
    exact ⟨g⁻¹ * x * g, this.conj_mem' x hx g, by group⟩

theorem r_act (g : Γ) (a : A) : D.r N (D.act g a) = D.act g (D.r N a) := by
  simp only [Dat.r, map_mul, D.act_cl]
  congr 2
  funext x
  have : g⁻¹ * x * g ∈ N ↔ x ∈ N := ⟨fun h => by simpa [mul_assoc] using D.nrm.conj_mem _ h g, fun h => D.nrm.conj_mem' x h g⟩
  simp only [subgroupIndicator₂, this]

theorem expand (hB : Bas) {G : Subgroup Γ} {b : A} (hb : b ∈ D.C G) {I : Type} [Fintype I] (m : I → ℤ)
    (H : I → Subgroup Γ) (ψ : ∀ i, H i →* ℂˣ) :
    D.cl (∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i))) * b =
      ∑ i, m i • D.i G (H i) (D.cl (ec (H i) (ψ i)) * D.r (H i) b) := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cl_ec_mul_r, (hB Γ N A D).2.2.1 G _ _ b (D.inv G b hb), map_smul, smul_mul_assoc, Int.cast_smul_eq_zsmul]

theorem innerProd_induced_twist_restrict (hB : Bas) (hF : Free) {G H : Subgroup Γ} {b : A} (hb : b ∈ D.C G) (hr : D.r N b ∈ D.C N)
    (h1 : N ≤ H) (h2 : H ≤ G) (ψ : H →* ℂˣ) (hψ : ∀ x : H, x.1 ∈ N → ψ x = 1) :
    D.ip G (D.i G H (D.cl (ec H ψ) * D.r H b)) b = if ψ = 1 then 1 else 0 := by
  have hH : D.r H b ∈ D.C H := ((hB Γ N A D).2.2.2.2.2.2.2.1 H G h1 h2).1 b hb hr
  have hx := tw_mem D H ψ hH
  rw [(hB Γ N A D).1 G H _ b (D.inv G b hb), ← innerProd_restrict_right D H H (D.supp H _ hx), innerProd_orthonormal D hx hH]
  refine if_congr ⟨fun h => hF Γ N A D H h1 _ hH (by rwa [r_r D h1]) ψ hψ h, fun h => ?_⟩ rfl rfl
  rw [h, extendChar_one₂]; exact D.supp H _ hH

theorem ip_cl_trF_orthogonal (hB : Bas) (hF : Free) (hBr : BrN) (hR : CharacterTheoryFacts) {G : Subgroup Γ} (hG : N ≤ G) {b : A} (hb : b ∈ D.C G)
    (hr : D.r N b ∈ D.C N) (χ : N →* ℂˣ) {n n' : ℕ} (θ : G →* Mat n) (θ' : G →* Mat n') (hi : Irr θ) (hi' : Irr θ')
    (hs : IsScalarCharacterOn θ χ) (hs' : IsScalarCharacterOn θ' χ) :
    D.ip G (D.cl (trF G θ) * b) (D.cl (trF G θ') * b) = if trF G θ = trF G θ' then 1 else 0 := by
  obtain ⟨σ, hσ, ht⟩ := ((hR Γ G).2 N D.nrm hG χ).1 n n' θ θ' hs hs'
  obtain ⟨I, _, m, H, ψ, hH, he, hsum⟩ := hBr Γ N G D.nrm hG 1 _ σ (Nat.mul_pos hi.1 hi'.1) hσ
  have e1 : D.ip G (D.cl (trF G θ) * b) (D.cl (trF G θ') * b) = D.ip G (D.cl (trF G σ) * b) b := by
    have : trF G σ = trF G θ * fun x => trF G θ' x⁻¹ := funext ht
    simp only [Dat.ip, this, map_mul, D.st_cl]
    congr 2; ring
  have e2 : D.ip G (D.cl (trF G σ) * b) b = ((∑ i with ψ i = 1, m i : ℤ) : ℚ) := by
    rw [he, expand D hB hb, innerProd_finset_sum_left, Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerProd_zsmul_left, innerProd_induced_twist_restrict D hB hF hb hr (hH i).1 (hH i).2.1 _ fun x hx => by
      simpa using (hH i).2.2 ⟨x, hx⟩ x rfl]
    split_ifs <;> simp
  rw [e1, e2]
  simp only [ht] at hsum
  rw [(hR Γ G).1 n n' θ θ' hi hi'] at hsum
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  generalize (∑ i with ψ i = 1, m i : ℤ) = M at hsum ⊢
  split_ifs at hsum ⊢
  · have : (M : ℂ) = 1 := mul_left_cancel₀ hc (by rw [← hsum, mul_one])
    exact_mod_cast this
  · have : (M : ℂ) = 0 := (mul_eq_zero.1 hsum.symm).resolve_left hc
    exact_mod_cast this

theorem tr_one {G : Subgroup Γ} {n : ℕ} (θ : G →* Mat n) : trF G θ 1 = n := by
  have : (⟨1, G.one_mem⟩ : G) = 1 := rfl
  simp [trF, e0, G.one_mem, this]

theorem tr_mem (hB : Bas) (hF : Free) (hBr : BrN) (hR : CharacterTheoryFacts) {G : Subgroup Γ} (hG : N ≤ G) {b : A} (hb : b ∈ D.C G)
    (hr : D.r N b ∈ D.C N) (χ : N →* ℂˣ) {n : ℕ} (θ : G →* Mat n) (hi : Irr θ) (hs : IsScalarCharacterOn θ χ) :
    D.cl (trF G θ) * b ∈ D.C G := by
  obtain ⟨d, hd, hu⟩ := D.dim G b hb
  refine (hB Γ N A D).2.2.2.2.2.1 G _ ?_ (by rw [ip_cl_trF_orthogonal D hB hF hBr hR hG hb hr χ θ θ hi hi hs hs, if_pos rfl])
    (n * d) (Nat.mul_pos hi.1 hd) ?_
  · obtain ⟨I, _, m, H, ψ, hH, he, -⟩ := hBr Γ N G D.nrm hG χ _ θ hi.1 hs
    rw [he, expand D hB hb]
    refine sum_mem fun i _ => zsmul_mem ?_ _
    have h8 := (hB Γ N A D).2.2.2.2.2.2.2.1 (H i) G (hH i).1 (hH i).2.1
    exact h8.2.2.1 _ (AddSubgroup.subset_closure (tw_mem D _ _ (h8.1 b hb hr)))
  · rw [Dat.Dim, ← mul_assoc, D.u_cl, tr_one, smul_mul_assoc, hu, smul_smul, Nat.cast_mul]

theorem ind_tr {G : Subgroup Γ} (hG : N ≤ G) (χ : N →* ℂˣ) {n : ℕ} (θ : G →* Mat n) (hs : IsScalarCharacterOn θ χ) :
    subgroupIndicator₂ N * trF G θ = (n : ℂ) • ec N χ := by
  funext x
  by_cases h : x ∈ N
  · have := hs ⟨x, h⟩ ⟨x, hG h⟩ rfl
    simp [subgroupIndicator₂, trF, ec, e0, h, hG h, this, mul_comm]
  · simp [subgroupIndicator₂, ec, e0, h]
end FrobeniusReciprocityInduction
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace FrobeniusReciprocityInduction
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem eval_mul_star_multiset_sum_eq_zero (x : A) (S : Multiset A) (h : ∀ c ∈ S, D.E (x * D.st c) = 0) : D.E (x * D.st S.sum) = 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons c S ih =>
    rw [Multiset.sum_cons, map_add, mul_add, map_add, h c (Multiset.mem_cons_self _ _),
      ih fun c hc => h c (Multiset.mem_cons_of_mem hc), add_zero]

theorem van (hB : Bas) {G G' : Subgroup Γ} (hG : N ≤ G) (hG' : N ≤ G') {a a' x y : A} (ha : a ∈ D.C N) (ha' : a' ∈ D.C N)
    (hne : a ≠ a') (hx : x ∈ D.C G) (hy : y ∈ D.C G') {n n' : ℕ} (rx : D.r N x = n • a) (ry : D.r N y = n' • a') :
    D.E (x * D.st y) = 0 := by
  have hN : N ≤ G ⊓ G' := le_inf hG hG'
  have e : x * D.st y = D.r (G ⊓ G') x * D.st (D.r (G ⊓ G') y) := by
    rw [mul_st_r, r_r D le_rfl]
    conv_lhs => rw [← D.supp G' y hy, ← D.supp G x hx]
    change _ * D.st (D.r G' y) = _
    rw [mul_st_r, Dat.r, ← mul_assoc, ← map_mul, ind_mul, inf_comm]; rfl
  obtain ⟨S, hS, eS, cS⟩ := (hB Γ N A D).2.2.2.2.2.2.1 _ _ (D.res _ G hN inf_le_left x hx)
  obtain ⟨S', hS', eS', -⟩ := (hB Γ N A D).2.2.2.2.2.2.1 _ _ (D.res _ G' hN inf_le_right y hy)
  change D.r _ x = _ at eS
  change D.r _ y = _ at eS'
  have h8 := ((hB Γ N A D).2.2.2.2.2.2.2.1 N _ le_rfl hN).2.2.2
  rw [e, eS']
  refine eval_mul_star_multiset_sum_eq_zero D _ _ fun c hc => ?_
  have hc0 : c ∉ S := fun hc' => by
    obtain ⟨k, hk, ek⟩ := h8 S hS a ha n (by rw [← eS, r_r D hN, rx]) c hc'
    obtain ⟨k', -, ek'⟩ := h8 S' hS' a' ha' n' (by rw [← eS', r_r D hN, ry]) c hc
    have := congrArg (fun z => D.E (z * D.st a)) (ek.symm.trans ek')
    simp only [smul_mul_assoc, map_nsmul, D.orth N a ha a ha, D.orth N a' ha' a ha, if_neg hne.symm, if_true,
      smul_zero] at this
    rw [nsmul_eq_mul] at this
    exact mul_ne_zero (by exact_mod_cast hk.ne') (card_ne N) this
  have := (cS c (hS' c hc)).1
  rw [Multiset.count_eq_zero.2 hc0, Dat.ip, Nat.cast_zero] at this
  exact (div_eq_zero_iff.1 this).resolve_right (card_ne _)

theorem innerProd_induced_induced (hB : Bas) {G : Subgroup Γ} (hG : N ≤ G) {a x y : A} (ha : a ∈ D.C N) (hst : ∀ g, D.act g a = a → g ∈ G)
    (hx : x ∈ D.C G) (hy : y ∈ D.C G) {n n' : ℕ} (rx : D.r N x = n • a) (ry : D.r N y = n' • a) :
    D.ip ⊤ (D.i ⊤ G x) (D.i ⊤ G y) = D.ip G x y := by
  rw [(hB Γ N A D).1 ⊤ G x _ (inv_i D _ _ _)]
  simp only [Dat.ip, Dat.i]
  congr 1
  rw [map_smul, mul_smul_comm, map_inv_natCast_smul D.E ℂ ℚ, map_sum, Finset.mul_sum, map_sum]
  have t : ∀ g : (⊤ : Subgroup Γ), D.E (x * D.st (D.act g y)) = if (g : Γ) ∈ G then D.E (x * D.st y) else 0 := by
    intro g
    split_ifs with hg
    · rw [D.inv G y hy g hg]
    · have ha' := D.conj N g a ha
      rw [cj_N_eq_self D] at ha'
      refine van D hB hG (G' := cj g G) ?_ ha ha' (fun h => hg (hst g h.symm)) hx (D.conj G g y hy) rx
        (n' := n') (by rw [r_act, ry, map_nsmul])
      rw [← cj_N_eq_self D g]; exact Subgroup.map_mono hG
  have c : ∑ g : (⊤ : Subgroup Γ), (if (g : Γ) ∈ G then D.E (x * D.st y) else 0) = Nat.card G * D.E (x * D.st y) := by
    rw [Fintype.sum_equiv Subgroup.topEquiv.toEquiv
        (fun g : (⊤ : Subgroup Γ) => if (g : Γ) ∈ G then D.E (x * D.st y) else 0) (fun g : Γ => if g ∈ G then D.E (x * D.st y) else 0) fun _ => rfl,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [t]
  rw [c, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (card_ne G), one_mul]
end FrobeniusReciprocityInduction
open FrobeniusReciprocityInduction in
theorem formalFibres_holds (hB : Bas) (hF : Free) (hBr : BrN) (hR : CharacterTheoryFacts) : FormalFibres := by
  intro Γ _ _ N A _ _ D G hG a ha hst χ hχ b hb
  obtain ⟨hb, rb⟩ := hb
  have hr : D.r N b ∈ D.C N := by rw [rb]; exact tw_mem D N χ ha
  have ea : D.cl (ec N χ⁻¹) * b = a := by
    rw [← cl_ec_mul_r, rb, ← mul_assoc, ← map_mul, ec_inv_mul_ec, D.supp N a ha]
  have rA : ∀ n (θ : G →* Mat n), IsScalarCharacterOn θ χ⁻¹ → D.r N (D.cl (trF G θ) * b) = n • a := fun n θ hs => by
    rw [Dat.r, ← mul_assoc, ← map_mul, ind_tr hG _ θ hs, map_smul, smul_mul_assoc, ea, Nat.cast_smul_eq_nsmul]
  have hip : ∀ n (θ : G →* Mat n) n' (θ' : G →* Mat n'), Irr θ → IsScalarCharacterOn θ χ⁻¹ → Irr θ' → IsScalarCharacterOn θ' χ⁻¹ →
      D.ip ⊤ (D.i ⊤ G (D.cl (trF G θ) * b)) (D.i ⊤ G (D.cl (trF G θ') * b)) = if trF G θ = trF G θ' then 1 else 0 :=
    fun n θ n' θ' hi hs hi' hs' => by
      rw [innerProd_induced_induced D hB hG ha hst (tr_mem D hB hF hBr hR hG hb hr _ θ hi hs) (tr_mem D hB hF hBr hR hG hb hr _ θ' hi' hs')
        (rA n θ hs) (rA n' θ' hs'), ip_cl_trF_orthogonal D hB hF hBr hR hG hb hr _ θ θ' hi hi' hs hs']
  have hC : ∀ n (θ : G →* Mat n), Irr θ → IsScalarCharacterOn θ χ⁻¹ → D.i ⊤ G (D.cl (trF G θ) * b) ∈ D.C ⊤ := fun n θ hi hs => by
    have hm := tr_mem D hB hF hBr hR hG hb hr _ θ hi hs
    obtain ⟨d, hd, hu⟩ := D.dim G _ hm
    refine (hB Γ N A D).2.2.2.2.2.1 ⊤ _
      (((hB Γ N A D).2.2.2.2.2.2.2.1 G ⊤ hG le_top).2.2.1 _ (AddSubgroup.subset_closure hm))
      (by rw [hip n θ n θ hi hs hi hs, if_pos rfl]) (G.relIndex ⊤ * d)
      (Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd) ?_
    rw [Nat.cast_mul]
    exact (hB Γ N A D).2.2.2.2.1 ⊤ G _ d le_top hu
  refine ⟨fun n θ hi hs => ⟨hC n θ hi hs, fun n' θ' hi' hs' he => ?_⟩, fun c hc h0 => ?_⟩
  · have h1 := hip n θ n' θ' hi hs hi' hs'
    rw [← he, hip n θ n θ hi hs hi hs, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1
  · obtain ⟨S, -, -, cS⟩ := (hB Γ N A D).2.2.2.2.2.2.1 _ _ (D.res N ⊤ le_rfl le_top c hc)
    obtain ⟨I, _, n, θ, hθ, he⟩ := ((hR Γ G).2 N D.nrm hG χ⁻¹).2 fun g hg x y h => by
      simp only [MonoidHom.inv_apply, hχ g hg x y h]
    have ic : D.Inv ⊤ c := D.inv ⊤ c hc
    have e1 : D.ip N (D.r N c) a = D.ip N a (D.r N c) := (cS a ha).1.trans (cS a ha).2.symm
    rw [e1, innerProd_restrict_right D N N (D.supp N a ha), ← (hB Γ N A D).1 G N a c fun h _ => ic h trivial, ← ea,
      (hB Γ N A D).2.2.1 G N _ b (D.inv G b hb), he, map_sum, Finset.sum_mul, innerProd_finset_sum_left] at h0
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    rw [← (hB Γ N A D).1 ⊤ G _ c ic, innerProd_orthonormal D (hC _ _ (hθ i).1 (hθ i).2) hc] at hi
    refine ⟨n i, θ i, (hθ i).1, (hθ i).2, ?_⟩
    by_contra hne
    exact hi (if_neg fun h => hne h.symm)
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace NonSolubleDescent
namespace FiniteGroupCharacterExtension

lemma comm_case {C : Type*} [CommGroup C] [Finite C] [Nontrivial C] :
    ∃ M : Subgroup C, (M.index).Prime := by
  obtain ⟨M, hM⟩ : ∃ M : Subgroup C, IsCoatom M :=
    ((eq_top_or_exists_le_coatom (⊥ : Subgroup C)).resolve_left bot_ne_top).imp fun _ h => h.1
  haveI : Nontrivial (C ⧸ M) := by
    rw [QuotientGroup.nontrivial_iff]; exact hM.1
  haveI : IsSimpleGroup (C ⧸ M) := ⟨fun N _ => by
    have h1 : M ≤ N.comap (QuotientGroup.mk' M) := fun x hx => by
      have : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).2 hx
      simp only [Subgroup.mem_comap, this, one_mem]
    rcases h1.eq_or_lt with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
      have : x ∈ M := h ▸ (Subgroup.mem_comap.2 hy)
      exact (Subgroup.mem_bot).2 ((QuotientGroup.eq_one_iff x).2 this)
    · right
      have h2 := hM.2 _ h
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
      have : x ∈ N.comap (QuotientGroup.mk' M) := h2 ▸ Subgroup.mem_top x
      exact Subgroup.mem_comap.1 this⟩
  exact ⟨M, IsSimpleGroup.prime_card (α := C ⧸ M)⟩

lemma exists_prime_index {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (N : Subgroup G), N.Normal ∧ p.Prime ∧ N.index = p := by
  have h := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  haveI : Nontrivial (Abelianization G) := by
    change Nontrivial (G ⧸ commutator G)
    rw [QuotientGroup.nontrivial_iff]; exact h.ne
  obtain ⟨M, hM⟩ := comm_case (C := Abelianization G)
  refine ⟨_, M.comap (Abelianization.of), inferInstance, ?_, rfl⟩
  rwa [Subgroup.index_comap_of_surjective M (f := Abelianization.of) (QuotientGroup.mk'_surjective _)]

lemma step_of {Γ : Type} [Group Γ] {H : Subgroup Γ} {p : ℕ} (N : Subgroup H) (hn : N.Normal)
    (hp : p.Prime) (hi : N.index = p) : Step p (N.map H.subtype) H := by
  refine ⟨hp, Subgroup.map_subtype_le N, ?_, ?_⟩
  · intro h hh x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    exact Subgroup.mem_map.2 ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, hn.conj_mem y hy _, by simp⟩
  · change ((N.map H.subtype).comap H.subtype).index = p
    rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective, hi]

lemma order_eq_index {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) :
    orderOf ψ = ψ.ker.index := by
  rw [Subgroup.index_ker]
  haveI : Finite ψ.range := Finite.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  obtain ⟨x, hx⟩ := g.2
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro h
    apply Subtype.ext
    have : (ψ ^ n) x = 1 := by rw [h]; rfl
    simpa [hx] using this
  · intro h
    ext y
    obtain ⟨k, hk⟩ := hg ⟨ψ y, y, rfl⟩
    have h2 : (⟨ψ y, y, rfl⟩ : ψ.range) ^ n = 1 := by
      rw [← hk]
      simp only [← zpow_natCast, ← zpow_mul, mul_comm k]
      simp only [zpow_mul, zpow_natCast, h, one_zpow]
    have h3 := congrArg (fun u : ψ.range => ((u : ℂˣ) : ℂ)) h2
    simpa using h3

theorem ind_ker {Γ : Type} [Group Γ] [Fintype Γ] (H : Subgroup Γ) (ψ : H →* ℂˣ) :
    inducedFunction H (ψ.ker.map H.subtype) (subgroupIndicator₂ (ψ.ker.map H.subtype)) =
      ∑ j ∈ Finset.range (orderOf ψ), ec H (ψ ^ j) := by
  have hm := order_eq_index ψ
  have hcard : (Nat.card H : ℂ) = Nat.card (ψ.ker.map H.subtype) * orderOf ψ := by
    rw [hm, Subgroup.card_map_of_injective H.subtype_injective, ← Nat.cast_mul,
      Subgroup.card_mul_index]
  have hK0 : (Nat.card (ψ.ker.map H.subtype) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have memK : ∀ x : H, (x : Γ) ∈ ψ.ker.map H.subtype ↔ ψ x = 1 := by
    intro x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = x := Subtype.ext h
      exact this ▸ hy
    · intro h
      exact ⟨x, h, rfl⟩
  funext x
  rw [Finset.sum_apply]
  unfold inducedFunction
  by_cases hx : x ∈ H
  · have hterm : ∀ h : H, subgroupIndicator₂ (ψ.ker.map H.subtype) ((h : Γ)⁻¹ * x * h) =
        if ψ ⟨x, hx⟩ = 1 then 1 else 0 := by
      intro h
      have e1 : (h : Γ)⁻¹ * x * h = ((h⁻¹ * ⟨x, hx⟩ * h : H) : Γ) := by simp
      have e2 : ψ (h⁻¹ * ⟨x, hx⟩ * h) = ψ ⟨x, hx⟩ := by
        simp only [map_mul, map_inv]
        rw [mul_comm (ψ h)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      unfold subgroupIndicator₂
      rw [e1]
      simp only [memK, e2]
    have hec : ∀ j : ℕ, ec H (ψ ^ j) x = ((ψ ⟨x, hx⟩ : ℂˣ) : ℂ) ^ j := by
      intro j
      simp [ec, e0, hx]
    simp only [hterm, hec]
    by_cases h1 : ψ ⟨x, hx⟩ = 1
    · simp only [h1, if_true, Finset.sum_const, Finset.card_univ, Units.val_one, one_pow,
        Finset.card_range, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
      rw [hcard]
      field_simp
    · have hz : ((ψ ⟨x, hx⟩ : ℂˣ) : ℂ) ≠ 1 := fun h => h1 (Units.ext h)
      have hp : ((ψ ⟨x, hx⟩ : ℂˣ) : ℂ) ^ orderOf ψ = 1 := by
        have h2 : (ψ ⟨x, hx⟩) ^ orderOf ψ = 1 := by
          change (ψ ^ orderOf ψ) ⟨x, hx⟩ = 1
          rw [pow_orderOf_eq_one]; rfl
        rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
      rw [geom_sum_eq hz, hp]
      simp [h1]
  · have hterm : ∀ h : H, subgroupIndicator₂ (ψ.ker.map H.subtype) ((h : Γ)⁻¹ * x * h) = 0 := by
      intro h
      unfold subgroupIndicator₂
      rw [if_neg]
      intro hin
      have h2 := Subgroup.map_subtype_le _ hin
      apply hx
      have : x = (h : Γ) * ((h : Γ)⁻¹ * x * h) * (h : Γ)⁻¹ := by group
      rw [this]
      exact H.mul_mem (H.mul_mem h.2 h2) (H.inv_mem h.2)
    have hec : ∀ j : ℕ, ec H (ψ ^ j) x = 0 := by
      intro j
      simp [ec, e0, hx]
    simp only [hterm, hec]
    simp

lemma exists_eta {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal] {p : ℕ}
    (hp : p.Prime) (hi : A.index = p) : ∃ η : G →* ℂˣ, η.ker = A ∧ orderOf η = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.card (G ⧸ A) = p := hi
  have hr : Nat.card (rootsOfUnity p ℂ) = p := Complex.card_rootsOfUnity p
  let e : (G ⧸ A) ≃* rootsOfUnity p ℂ := mulEquivOfPrimeCardEq hc hr
  let η : G →* ℂˣ := (rootsOfUnity p ℂ).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' A))
  have hk : η.ker = A := by
    ext x
    rw [MonoidHom.mem_ker]
    change ((e (x : G ⧸ A) : rootsOfUnity p ℂ) : ℂˣ) = 1 ↔ _
    rw [OneMemClass.coe_eq_one, map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  refine ⟨η, hk, orderOf_eq_prime ?_ ?_⟩
  · ext x
    have : ((e (x : G ⧸ A) : rootsOfUnity p ℂ) : ℂˣ) ^ p = 1 := (e (x : G ⧸ A)).2
    have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) this
    simpa [η] using h2
  · intro h
    have : A = ⊤ := by rw [← hk, h]; exact MonoidHom.ker_one
    rw [this, Subgroup.index_top] at hi
    exact hp.ne_one hi.symm

lemma ext_comm {C B : Type*} [Group C] [Finite C] [Group B] (hc : ∀ a b : C, a * b = b * a)
    (ι : B →* C) (φ : B →* ℂˣ) (h : ∀ b, ι b = 1 → φ b = 1) :
    ∃ φ' : C →* ℂˣ, ∀ b, φ' (ι b) = φ b := by
  letI : CommGroup C := { (inferInstance : Group C) with mul_comm := hc }
  haveI : NeZero (Monoid.exponent C) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hs : Function.Surjective ι.rangeRestrict := ι.rangeRestrict_surjective
  let φ₀ : ι.range →* ℂˣ := ι.rangeRestrict.liftOfSurjective hs ⟨φ, fun b hb => h b (by
    have := congrArg Subtype.val (MonoidHom.mem_ker.1 hb)
    simpa using this)⟩
  obtain ⟨φ', hφ'⟩ := MonoidHom.domRestrict_surjective (M := ℂ) ι.range φ₀
  refine ⟨φ', fun b => ?_⟩
  have h1 := DFunLike.congr_fun hφ' (ι.rangeRestrict b)
  have h2 : φ₀ (ι.rangeRestrict b) = φ b :=
    ι.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ b
  rw [← h2, ← h1]
  rfl

lemma ext_char {G : Type*} [Group G] [Finite G] (A : Subgroup G) [hA : A.Normal]
    [IsCyclic (G ⧸ A)] (ψ : A →* ℂˣ)
    (hinv : ∀ (g : G) (a b : A), (b : G) = g * a * g⁻¹ → ψ b = ψ a) :
    ∃ ψ' : G →* ℂˣ, ∀ a : A, ψ' a = ψ a := by
  have hLm : ∀ a : A, (a : G) ∈ ψ.ker.map A.subtype ↔ ψ a = 1 := by
    intro x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = x := Subtype.ext h
      exact this ▸ hy
    · intro h
      exact ⟨x, h, rfl⟩
  have hL : ψ.ker.map A.subtype ≤ A := Subgroup.map_subtype_le _
  haveI hLn : (ψ.ker.map A.subtype).Normal := ⟨fun x hx g => by
    have hxA := hL hx
    have hm := (hLm ⟨x, hxA⟩).1 hx
    have hb := hA.conj_mem x hxA g
    refine (hLm ⟨_, hb⟩).2 ?_
    rw [hinv g ⟨x, hxA⟩ ⟨_, hb⟩ rfl, hm]⟩
  let f : (G ⧸ ψ.ker.map A.subtype) →* (G ⧸ A) :=
    QuotientGroup.map _ _ (MonoidHom.id G) hL
  have hf : f.ker ≤ Subgroup.center (G ⧸ ψ.ker.map A.subtype) := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hg : g ∈ A := (QuotientGroup.eq_one_iff g).1 (MonoidHom.mem_ker.1 hq)
    rw [Subgroup.mem_center_iff]
    intro r
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ r
    simp only [← map_mul]
    simp only [QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq]
    have hb : y⁻¹ * g * y ∈ A := by
      simpa using hA.conj_mem g hg y⁻¹
    have hw : (y * g)⁻¹ * (g * y) = (((⟨g, hg⟩ : A)⁻¹ * ⟨y⁻¹ * g * y, hb⟩ : A) : G) := by
      simp [mul_assoc]
    rw [hw, hLm, map_mul, map_inv, hinv y⁻¹ ⟨g, hg⟩ ⟨_, hb⟩ (by simp)]
    simp
  have hc : ∀ a b : G ⧸ ψ.ker.map A.subtype, a * b = b * a :=
    (f.isMulCommutative_of_isCyclic_of_ker_le_center hf).is_comm.comm
  obtain ⟨φ', hφ'⟩ := ext_comm hc ((QuotientGroup.mk' (ψ.ker.map A.subtype)).comp A.subtype) ψ
    (fun a ha => (hLm a).1 ((QuotientGroup.eq_one_iff _).1 ha))
  exact ⟨φ'.comp (QuotientGroup.mk' _), hφ'⟩

end FiniteGroupCharacterExtension
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace NonSolubleDescent
namespace FiniteGroupCharacterExtension

theorem char_eq_one_of_primePower_order {Γ : Type} [Group Γ] [Fintype Γ] (H : Subgroup Γ) (ψ : H →* ℂˣ)
    (hψ : ∀ x : H, PP (Subgroup.zpowers (x : Γ)) → ψ x = 1) : ψ = 1 := by
  refine MonoidHom.ext fun y => ?_
  by_contra hne
  change ψ y ≠ 1 at hne
  have hn0 : orderOf y ≠ 0 := (orderOf_pos y).ne'
  have hm1 : orderOf (ψ y) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  have hp : (orderOf (ψ y)).minFac.Prime := Nat.minFac_prime hm1
  obtain ⟨a, c, hc, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 _ hp.ne_one
  have hw : (y ^ c) ^ ((orderOf (ψ y)).minFac ^ a) = 1 := by
    rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
  have hpp : PP (Subgroup.zpowers (((y ^ c : H)) : Γ)) := by
    refine ⟨_, hp, fun g => ⟨a, ?_⟩⟩
    obtain ⟨g, k, rfl⟩ := g
    apply Subtype.ext
    have hw' : (((y ^ c : H)) : Γ) ^ ((orderOf (ψ y)).minFac ^ a) = 1 := by
      have := congrArg (Subtype.val) hw
      simpa using this
    simp only [Subgroup.coe_pow] at hw'
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw', one_zpow]
  have h1 := hψ _ hpp
  rw [map_pow] at h1
  exact hc ((Nat.minFac_dvd _).trans (orderOf_dvd_of_pow_eq_one h1))

theorem clause3 {Γ : Type} [Group Γ] [Fintype Γ] (p : ℕ) (H₁ H : Subgroup Γ) (hs : Step p H₁ H) :
    (∃ τ ∈ H, τ ∉ H₁) ∧ (∀ τ ∈ H, τ ^ p ∈ H₁) ∧
    (∀ τ ∈ H, τ ∉ H₁ → ∀ h ∈ H, ∃ j : ℕ, ∃ x ∈ H₁, h = τ ^ j * x) ∧
    (∃ η : H →* ℂˣ, (∀ x, η x = 1 ↔ x.1 ∈ H₁) ∧ η ^ p = 1 ∧
      inducedFunction H H₁ (subgroupIndicator₂ H₁) = ∑ j ∈ Finset.range p, ec H (η ^ j) ∧ (∀ j, η ^ j = 1 ↔ p ∣ j)) ∧
    ∀ ψ : H₁ →* ℂˣ, (∀ h ∈ H, ∀ x y : H₁, (y : Γ) = h * x * h⁻¹ → ψ y = ψ x) →
      ∃ ψ' : H →* ℂˣ, ∀ (x : H₁) (y : H), (y : Γ) = x → ψ' y = ψ x := by
  obtain ⟨hp, hle, hc, hi⟩ := hs
  haveI : Fact p.Prime := ⟨hp⟩
  haveI hA : (H₁.subgroupOf H).Normal := ⟨fun x hx g => Subgroup.mem_subgroupOf.2 (by
    simpa using hc g.1 g.2 x.1 (Subgroup.mem_subgroupOf.1 hx))⟩
  have hiA : (H₁.subgroupOf H).index = p := hi
  have hcard : Nat.card (H ⧸ H₁.subgroupOf H) = p := hi
  obtain ⟨η, hk, ho⟩ := exists_eta (H₁.subgroupOf H) hp hiA
  have hmem : ∀ x : H, η x = 1 ↔ x.1 ∈ H₁ := fun x => by
    rw [← MonoidHom.mem_ker, hk]; exact Subgroup.mem_subgroupOf
  have hmap : η.ker.map H.subtype = H₁ := by
    rw [hk, Subgroup.subgroupOf_map_subtype]; exact inf_eq_left.2 hle
  refine ⟨?_, ?_, ?_, ⟨η, hmem, ho ▸ pow_orderOf_eq_one η, ?_, fun j => ?_⟩, ?_⟩
  · by_contra hh
    push Not at hh
    have : H₁.subgroupOf H = ⊤ :=
      (Subgroup.eq_top_iff' _).2 fun x => Subgroup.mem_subgroupOf.2 (hh x.1 x.2)
    rw [this, Subgroup.index_top] at hiA
    exact hp.ne_one hiA.symm
  · intro τ hτ
    have := Subgroup.pow_index_mem (H₁.subgroupOf H) (⟨τ, hτ⟩ : H)
    rw [hiA] at this
    simpa using Subgroup.mem_subgroupOf.1 this
  · intro τ hτ hn h hh
    have hne : (((⟨τ, hτ⟩ : H)) : H ⧸ H₁.subgroupOf H) ≠ 1 := fun e =>
      hn (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 e))
    obtain ⟨j, hj⟩ := mem_powers_of_prime_card hcard hne (g' := (((⟨h, hh⟩ : H)) : H ⧸ H₁.subgroupOf H))
    have hq : (((⟨τ, hτ⟩ : H) ^ j : H) : H ⧸ H₁.subgroupOf H) = ((⟨h, hh⟩ : H) : H ⧸ H₁.subgroupOf H) := by
      rw [QuotientGroup.mk_pow]; exact hj
    refine ⟨j, (((⟨τ, hτ⟩ : H) ^ j)⁻¹ * ⟨h, hh⟩ : H).1,
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hq), by simp⟩
  · have := ind_ker H η
    rw [hmap, ho] at this
    exact this
  · rw [← ho]; exact Iff.symm orderOf_dvd_iff_pow_eq_one
  · haveI : IsCyclic (H ⧸ H₁.subgroupOf H) := isCyclic_of_prime_card hcard
    intro ψ hinv
    obtain ⟨ψ', h'⟩ := ext_char (H₁.subgroupOf H)
      (ψ.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)
      (fun g a b hab => hinv g.1 g.2 _ _ (by simpa using congrArg Subtype.val hab))
    refine ⟨ψ', fun x y hxy => ?_⟩
    have hy : y ∈ H₁.subgroupOf H := Subgroup.mem_subgroupOf.2 (hxy ▸ x.2)
    have h2 := h' ⟨y, hy⟩
    have h3 : (Subgroup.subgroupOfEquivOfLe hle) ⟨y, hy⟩ = x := Subtype.ext hxy
    simpa [h3] using h2

end FiniteGroupCharacterExtension

open FiniteGroupCharacterExtension in
theorem gp : CyclicQuotientStepsExist := by
  intro Γ _ _
  refine ⟨?_, ?_, clause3, ind_ker, char_eq_one_of_primePower_order⟩
  · intro H hs hb
    haveI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hb
    obtain ⟨p, N, hn, hp, hi⟩ := exists_prime_index (G := H)
    exact ⟨p, _, step_of N hn hp hi⟩
  · intro p H hp hpg hb
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hb
    haveI : Group.IsNilpotent H := hpg.isNilpotent
    obtain ⟨q, N, hn, hq, hi⟩ := exists_prime_index (G := H)
    obtain ⟨n, hcard⟩ := IsPGroup.iff_card.1 hpg
    have hd : q ∣ p ^ n := hcard ▸ hi ▸ N.index_dvd_card
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)
    exact ⟨_, step_of N hn hp (hi.trans hqp)⟩

end NonSolubleDescent
end
end
section
open scoped Classical
noncomputable section
namespace NonSolubleDescent
namespace CyclicNormPowers
variable {Γ Ω : Type} [Group Γ] [MulAction Γ Ω]
def bs (Q : Subgroup Γ) (c : Ω) : Ω := (Quotient.mk (MulAction.orbitRel Q Ω) c).out
theorem exists_smul_orbitBase_eq (Q : Subgroup Γ) (c : Ω) : ∃ r ∈ Q, r • bs Q c = c := by
  have h : (MulAction.orbitRel Q Ω) c (bs Q c) :=
    (MulAction.orbitRel Q Ω).symm (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Q Ω) c)))
  obtain ⟨r, hr⟩ := MulAction.orbitRel_apply.1 h
  exact ⟨r, r.2, hr⟩
theorem orbitBase_smul (Q : Subgroup Γ) (c : Ω) {q : Γ} (hq : q ∈ Q) : bs Q (q • c) = bs Q c := by
  unfold bs
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨q, hq⟩, rfl⟩)
def rr (Q : Subgroup Γ) (c : Ω) : Γ := (exists_smul_orbitBase_eq Q c).choose
theorem orbitTransporter_mem (Q : Subgroup Γ) (c : Ω) : rr Q c ∈ Q := (exists_smul_orbitBase_eq Q c).choose_spec.1
theorem rr_smul_bs (Q : Subgroup Γ) (c : Ω) : rr Q c • bs Q c = c := (exists_smul_orbitBase_eq Q c).choose_spec.2
theorem orbitTransporter_inv_smul (Q : Subgroup Γ) (c : Ω) : (rr Q c)⁻¹ • c = bs Q c := by
  rw [inv_smul_eq_iff, rr_smul_bs]
def el (Q : Subgroup Γ) (c : Ω) (q : Γ) : Γ := (rr Q (q • c))⁻¹ * q * rr Q c
theorem chosenElement_mem_subgroup (Q : Subgroup Γ) (c : Ω) {q : Γ} (hq : q ∈ Q) : el Q c q ∈ Q :=
  Q.mul_mem (Q.mul_mem (Q.inv_mem (orbitTransporter_mem _ _)) hq) (orbitTransporter_mem _ _)
theorem el_smul_bs_of_mem (Q : Subgroup Γ) (c : Ω) {q : Γ} (hq : q ∈ Q) : el Q c q • bs Q c = bs Q c := by
  rw [el, mul_smul, mul_smul, rr_smul_bs, orbitTransporter_inv_smul, orbitBase_smul Q c hq]
def IsCo (Q : Subgroup Γ) (d F : Ω → Γ → ℂˣ) : Prop :=
  (∀ c, ∀ x ∈ Q, ∀ y ∈ Q, F c (x * y) = F (y • c) x * F c y) ∧ ∀ c, ∀ x ∈ Q, x • c = c → F c x = d c x
theorem exCo {Q : Subgroup Γ} {d : Ω → Γ → ℂˣ} (h : Coc Q d) : ∃ F, IsCo Q d F := by
  refine ⟨fun c q => d (bs Q c) (el Q c q), fun c x hx y hy => ?_, fun c x hx hc => ?_⟩
  · have e : el Q c (x * y) = el Q (y • c) x * el Q c y := by
      simp only [el, mul_smul]; group
    have f := el_smul_bs_of_mem Q (y • c) hx
    rw [orbitBase_smul Q c hy] at f
    simp only [e, orbitBase_smul Q c hy]
    exact h.1 _ _ (chosenElement_mem_subgroup _ _ hx) _ (chosenElement_mem_subgroup _ _ hy) f (el_smul_bs_of_mem Q c hy)
  · have := h.2 c _ (Q.inv_mem (orbitTransporter_mem Q c)) x hx hc
    rw [orbitTransporter_inv_smul, inv_inv] at this
    simpa only [el, hc] using this
variable [Fintype Ω]
def nm (d : Ω → Γ → ℂˣ) (x : Γ) : ℂˣ := ∏ c, d (bs (Subgroup.zpowers x) c) (el (Subgroup.zpowers x) c x)
theorem transfer_eq_prod {Q : Subgroup Γ} {d F : Ω → Γ → ℂˣ} (h : IsCo Q d F) {x : Γ} (hx : x ∈ Q) : nm d x = ∏ c, F c x := by
  set Z := Subgroup.zpowers x with hZ
  have le : Z ≤ Q := (Subgroup.zpowers_le).2 hx
  have xz : x ∈ Z := Subgroup.mem_zpowers x
  let k : Ω → ℂˣ := fun c => F (bs Z c) (rr Z c)
  have key : ∀ c, k (x • c) * d (bs Z c) (el Z c x) = F c x * k c := by
    intro c
    have a := h.1 (bs Z c) _ (le (orbitTransporter_mem Z (x • c))) _ (le (chosenElement_mem_subgroup Z c xz))
    have b := h.1 (bs Z c) _ hx _ (le (orbitTransporter_mem Z c))
    rw [rr_smul_bs] at b
    rw [el_smul_bs_of_mem Z c xz, h.2 _ _ (le (chosenElement_mem_subgroup Z c xz)) (el_smul_bs_of_mem Z c xz)] at a
    have e : rr Z (x • c) * el Z c x = x * rr Z c := by simp only [el]; group
    simp only [k, orbitBase_smul Z c xz]
    rw [← a, ← b, e]
  have p := Finset.prod_congr (s₁ := Finset.univ) rfl fun c _ => key c
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at p
  have q : ∏ c, k (x • c) = ∏ c, k c := Equiv.prod_comp (MulAction.toPerm x) k
  rw [q, mul_comm] at p
  exact mul_right_cancel p
theorem exists_nat_pow_eq_of_mem_zpowers {Γ : Type} [Group Γ] [Fintype Γ] {x y : Γ} (h : y ∈ Subgroup.zpowers x) : ∃ j : ℕ, x ^ j = y :=
  mem_powers_iff_mem_zpowers.2 h
end CyclicNormPowers
open CyclicNormPowers
theorem orbitTransferSum_holds : OrbitTransferSum := by
  intro Γ _ _ Ω _ _
  refine ⟨nm, fun Q d h x hx y hy => ?_, fun d d' x => ?_, fun d x z h => ?_, fun d d' x g h h' => ?_⟩
  · obtain ⟨F, hF⟩ := exCo h
    rw [transfer_eq_prod hF hx, transfer_eq_prod hF hy, transfer_eq_prod hF (Q.mul_mem hx hy), ← Equiv.prod_comp (MulAction.toPerm y) fun c => F c x,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => hF.1 c x hx y hy
  · simp only [nm, Pi.mul_apply, Finset.prod_mul_distrib]
  · rcases isEmpty_or_nonempty Ω with he | ⟨⟨c0⟩⟩
    · simp [nm]
    have z1 : z ^ orderOf x = 1 := by
      have a := h c0 (orderOf x) (by simp)
      have b := h c0 0 (by simp)
      rw [pow_orderOf_eq_one] at a
      rw [pow_zero, pow_zero] at b
      rw [← a, b]
    let φ : Γ → ℂˣ := fun q => if h : ∃ j : ℕ, x ^ j = q then z ^ h.choose else 1
    have hφ : ∀ j : ℕ, φ (x ^ j) = z ^ j := by
      intro j
      have e : ∃ i : ℕ, x ^ i = x ^ j := ⟨j, rfl⟩
      simp only [φ, dif_pos e]
      exact pow_eq_pow_iff_modEq.2 ((pow_eq_pow_iff_modEq.1 e.choose_spec).of_dvd (orderOf_dvd_of_pow_eq_one z1))
    have hF : IsCo (Subgroup.zpowers x) d fun _ q => φ q := by
      refine ⟨fun c a ha b hb => ?_, fun c a ha hc => ?_⟩
      · obtain ⟨i, rfl⟩ := exists_nat_pow_eq_of_mem_zpowers ha
        obtain ⟨j, rfl⟩ := exists_nat_pow_eq_of_mem_zpowers hb
        simp only [← pow_add, hφ]
      · obtain ⟨i, rfl⟩ := exists_nat_pow_eq_of_mem_zpowers ha
        simp only [hφ, h c i hc]
    have := hφ 1
    rw [pow_one, pow_one] at this
    rw [transfer_eq_prod hF (Subgroup.mem_zpowers x), this, Finset.prod_const, Finset.card_univ]
  · obtain ⟨F, hF⟩ := exCo h
    have np : ∀ a ∈ Subgroup.zpowers (g * x * g⁻¹), ∃ j : ℕ, a = g * x ^ j * g⁻¹ := by
      intro a ha
      obtain ⟨i, rfl⟩ := exists_nat_pow_eq_of_mem_zpowers ha
      exact ⟨i, conj_pow⟩
    have mm : ∀ j : ℕ, x ^ j ∈ Subgroup.zpowers x := fun j => Subgroup.pow_mem _ (Subgroup.mem_zpowers x) j
    have hF' : IsCo (Subgroup.zpowers (g * x * g⁻¹)) d' fun c q => F (g⁻¹ • c) (g⁻¹ * q * g) := by
      refine ⟨fun c a ha b hb => ?_, fun c a ha hc => ?_⟩
      · obtain ⟨i, rfl⟩ := np a ha
        obtain ⟨j, rfl⟩ := np b hb
        have := hF.1 (g⁻¹ • c) _ (mm i) _ (mm j)
        simpa [mul_smul, mul_assoc] using this
      · obtain ⟨i, rfl⟩ := np a ha
        have hc' : x ^ i • g⁻¹ • c = g⁻¹ • c := by
          rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]; exact hc
        have a := h' _ i hc'
        have b := hF.2 _ _ (mm i) hc'
        rw [smul_inv_smul] at a
        rw [a, ← b]
        simp [mul_assoc]
    rw [transfer_eq_prod hF' (Subgroup.mem_zpowers _), transfer_eq_prod hF (Subgroup.mem_zpowers x),
      ← Equiv.prod_comp (MulAction.toPerm g⁻¹) fun c => F c x]
    simp [mul_assoc]
theorem stableCharactersExtend_holds : StableCharactersExtend := by
  intro Γ _ _ H f h1 h2
  have fp : ∀ x : H, PP (Subgroup.zpowers (x : Γ)) → ∀ j : ℕ, f ((x : Γ) ^ j) = f x ^ j := by
    intro x hx j
    have m := h1 _ ((Subgroup.zpowers_le).2 x.2) hx
    induction j with
    | zero =>
      have := m 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      simpa using this
    | succ j ih =>
      rw [pow_succ, pow_succ, m _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j) _ (Subgroup.mem_zpowers _), ih]
  let S : AddSubgroup ℤ :=
    { carrier := {n | ∃ ψ : H →* ℂˣ, ∀ x : H, PP (Subgroup.zpowers (x : Γ)) → ψ x = f x ^ n}
      zero_mem' := ⟨1, fun x _ => by simp⟩
      add_mem' := by
        rintro a b ⟨ψ, hψ⟩ ⟨χ, hχ⟩
        exact ⟨ψ * χ, fun x hx => by rw [MonoidHom.mul_apply, hψ x hx, hχ x hx, zpow_add]⟩
      neg_mem' := by
        rintro a ⟨ψ, hψ⟩
        exact ⟨ψ⁻¹, fun x hx => by rw [MonoidHom.inv_apply, hψ x hx, zpow_neg]⟩ }
  have hS : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ n ∧ (n : ℤ) ∈ S := by
    intro p hp
    haveI := Fact.mk hp
    obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
    letI : Fintype (H ⧸ (P : Subgroup H)) := Fintype.ofFinite _
    obtain ⟨N, n1, -, n3, -⟩ := orbitTransferSum_holds H (H ⧸ (P : Subgroup H))
    have st : ∀ c : H ⧸ (P : Subgroup H), IsPGroup p ((MulAction.stabilizer H c).map H.subtype) := by
      intro c
      apply IsPGroup.map
      rintro ⟨x, hx⟩
      induction c using QuotientGroup.induction_on with
      | H g =>
        have hx' : ((x * g : H) : H ⧸ (P : Subgroup H)) = (g : H ⧸ (P : Subgroup H)) := hx
        obtain ⟨k, hk⟩ := P.isPGroup' ⟨_, QuotientGroup.eq.1 hx'.symm⟩
        refine ⟨k, Subtype.ext ?_⟩
        have hk' : (g⁻¹ * (x * g)) ^ p ^ k = 1 := congrArg Subtype.val hk
        have e : g⁻¹ * (x * g) = g⁻¹ * x * g⁻¹⁻¹ := by group
        rw [e, conj_pow] at hk'
        show x ^ p ^ k = 1
        have e2 : x ^ p ^ k = g * (g⁻¹ * x ^ p ^ k * g⁻¹⁻¹) * g⁻¹ := by group
        rw [e2, hk']; simp
    have co : Coc (⊤ : Subgroup H) fun (_ : H ⧸ (P : Subgroup H)) (x : H) => f x := by
      refine ⟨fun c x _ y _ hx hy => ?_, fun c q _ x _ hx => ?_⟩
      · exact h1 _ (Subgroup.map_subtype_le _) ⟨p, hp, st c⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      · exact h2 _ q.2 _ x.2 ⟨p, hp, (st c).to_le ((Subgroup.zpowers_le).2 ⟨x, hx, rfl⟩)⟩
    refine ⟨(P : Subgroup H).index, P.not_dvd_index, MonoidHom.mk' (N fun _ x => f x)
      fun x y => n1 ⊤ _ co x trivial y trivial, fun x hx => ?_⟩
    rw [zpow_natCast, Subgroup.index, Nat.card_eq_fintype_card]
    exact n3 _ x (f x) fun c j _ => fp x hx j
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic S
  have a1 : a.natAbs = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hd
    obtain ⟨n, hn, m⟩ := hS p hp
    rw [ha, AddSubgroup.mem_closure_singleton] at m
    obtain ⟨k, hk⟩ := m
    apply hn (hd.trans _)
    have : a ∣ (n : ℤ) := ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    exact Int.natAbs_dvd_natAbs.2 this
  have one : (1 : ℤ) ∈ S := by
    rw [ha, AddSubgroup.mem_closure_singleton]
    refine ⟨a, ?_⟩
    rcases Int.natAbs_eq_iff.1 a1 with h | h <;> simp [h]
  obtain ⟨ψ, hψ⟩ := one
  exact ⟨ψ, fun x hx => by rw [hψ x hx, zpow_one]⟩
end NonSolubleDescent
end
end
section
open scoped Classical Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace RepresentationTraceTensor
section abs
variable {Q : Type} [Group Q]
theorem scalar {n : ℕ} (ρ : Q →* Mat n) (h : Irr ρ) (M : Mat n) (hc : ∀ g, ρ g * M = M * ρ g) :
    ∃ c : ℂ, M = c • (1 : Mat n) := by
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have inv : ∀ g, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) c,
      Matrix.mulVec (ρ g) v ∈ Module.End.eigenspace (Matrix.toLin' M) c := fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hc g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases h.2 _ inv with e | e
  · exact absurd (e ▸ hv.1 : v ∈ (⊥ : Submodule ℂ (Fin n → ℂ))) (by simpa using hv.2)
  · refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    have : w ∈ Module.End.eigenspace (Matrix.toLin' M) c := e ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at this
    rw [this]
    simp
theorem tr_lin {n : ℕ} (A : Mat n) : LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLin' A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']
theorem inter {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') (h : Irr θ) (h' : Irr θ')
    (T : Matrix (Fin n) (Fin n') ℂ) (hT : ∀ g, θ g * T = T * θ' g)
    (hne : ∃ g, (θ g).trace ≠ (θ' g).trace) : T = 0 := by
  by_contra h0
  have nz : T.mulVecLin = 0 → False := fun e => h0 (by
    ext i j
    have := congrFun (LinearMap.congr_fun e (Pi.single j 1)) i
    simpa using this)
  have k : LinearMap.ker T.mulVecLin = ⊥ := by
    rcases h'.2 (LinearMap.ker T.mulVecLin) (fun g v hv => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]) with e | e
    · exact e
    · exact (nz (LinearMap.ker_eq_top.1 e)).elim
  have r : LinearMap.range T.mulVecLin = ⊤ := by
    rcases h.2 (LinearMap.range T.mulVecLin) (fun g v hv => by
      obtain ⟨w, rfl⟩ := hv
      refine ⟨Matrix.mulVec (θ' g) w, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]) with e | e
    · exact (nz (LinearMap.range_eq_bot.1 e)).elim
    · exact e
  obtain ⟨E, hE⟩ : ∃ E : (Fin n' → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ w, E w = Matrix.mulVec T w :=
    ⟨LinearEquiv.ofBijective T.mulVecLin ⟨LinearMap.ker_eq_bot.1 k, LinearMap.range_eq_top.1 r⟩, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := hne
  apply hg
  rw [← tr_lin, ← tr_lin, ← LinearMap.trace_conj' (Matrix.toLin' (θ' g)) E]
  congr 1
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := E.surjective v
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
  simp only [hE]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]
theorem entry {n n' : ℕ} (A : Mat n) (B : Mat n') (i : Fin n) (j : Fin n') :
    (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_mul]
variable [Fintype Q]
theorem comm' {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') (X : Matrix (Fin n) (Fin n') ℂ) (g : Q) :
    θ g * (∑ q, θ q * X * θ' q⁻¹) = (∑ q, θ q * X * θ' q⁻¹) * θ' g := by
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun q => ?_
  have e : θ' (g * q)⁻¹ * θ' g = θ' q⁻¹ := by rw [← map_mul]; congr 1; group
  simp only [Equiv.coe_mulLeft, map_mul θ g q]
  rw [Matrix.mul_assoc (θ g * θ q * X), e]; simp only [Matrix.mul_assoc]
theorem sum_tr {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') (g : Q) :
    (θ g).trace * (θ' g⁻¹).trace =
      ∑ i, ∑ j, (θ g * Matrix.single i j (1 : ℂ) * θ' g⁻¹ : Matrix (Fin n) (Fin n') ℂ) i j := by
  simp only [entry, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
theorem sum_trace_mul_trace_inv_eq_zero {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') (h : Irr θ) (h' : Irr θ')
    (hne : ∃ g, (θ g).trace ≠ (θ' g).trace) : ∑ q, (θ q).trace * (θ' q⁻¹).trace = 0 := by
  have z : ∀ X : Matrix (Fin n) (Fin n') ℂ, ∑ q, θ q * X * θ' q⁻¹ = 0 := fun X =>
    inter θ θ' h h' _ (comm' θ θ' X) hne
  simp only [sum_tr]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congrFun (congrFun (z (Matrix.single i j 1)) i) j
  simpa [Matrix.sum_apply] using this
theorem schur1 {n : ℕ} (ρ : Q →* Mat n) (h : Irr ρ) :
    ∑ q, (ρ q).trace * (ρ q⁻¹).trace = Fintype.card Q := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let T : Mat n → Mat n := fun X => ∑ q, ρ q * X * ρ q⁻¹
  have tr : ∀ X, (T X).trace = Fintype.card Q * X.trace := fun X => by
    simp only [T, Matrix.trace_sum]
    have : ∀ q, (ρ q * X * ρ q⁻¹).trace = X.trace := fun q => by
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp [this]
  have key : ∀ i j, (T (Matrix.single i j 1)) i j = if i = j then (Fintype.card Q : ℂ) / n else 0 := fun i j => by
    obtain ⟨c, hc⟩ := scalar ρ h _ (fun g => comm' ρ ρ (Matrix.single i j 1) g)
    have t1 := tr (Matrix.single i j 1)
    change T _ = _ at hc
    rw [hc] at t1 ⊢
    by_cases e : i = j
    · subst e
      simp [Matrix.trace_smul, Matrix.trace_one] at t1 ⊢
      field_simp
      exact t1
    · simp [e]
  simp only [sum_tr]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ q, ∑ j, (ρ q * Matrix.single i j (1 : ℂ) * ρ q⁻¹ : Mat n) i j = (Fintype.card Q : ℂ) / n := fun i => by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ q, (ρ q * Matrix.single i j (1 : ℂ) * ρ q⁻¹ : Mat n) i j = if i = j then (Fintype.card Q : ℂ) / n else 0 := fun j => by
      rw [← key i j]; simp only [T, Matrix.sum_apply]
    simp [this]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
end abs
section sub
variable {Γ : Type} [Group Γ] [Fintype Γ]
theorem e0_val (G : Subgroup Γ) (f : G → ℂ) (g : G) : e0 G f (g : Γ) = f g := dif_pos g.2
theorem e0_not (G : Subgroup Γ) (f : G → ℂ) {x : Γ} (h : x ∉ G) : e0 G f x = 0 := dif_neg h
theorem sum_e0 (G : Subgroup Γ) (f f' : G → ℂ) :
    ∑ x : Γ, e0 G f x * e0 G f' x⁻¹ = ∑ g : G, f g * f' g⁻¹ := by
  refine (Fintype.sum_of_injective (Subtype.val) Subtype.val_injective _ _ (fun i hi => ?_) fun g => ?_).symm
  · have : i ∉ G := fun h => hi ⟨⟨i, h⟩, rfl⟩
    rw [e0_not G f this, zero_mul]
  · rw [e0_val, show ((g : Γ))⁻¹ = ((g⁻¹ : G) : Γ) from rfl, e0_val]
theorem extendedTrace_eq_iff (G : Subgroup Γ) {n n' : ℕ} (θ : G →* Mat n) (θ' : G →* Mat n') :
    trF G θ = trF G θ' ↔ ∀ g, (θ g).trace = (θ' g).trace := by
  constructor
  · intro e g
    have := congrFun e g
    simpa [trF, e0_val] using this
  · intro e
    funext x
    by_cases h : x ∈ G
    · have := e ⟨x, h⟩
      simpa [trF, e0, h] using this
    · simp [trF, e0, h]
theorem extendedTrace_orthogonality (G : Subgroup Γ) {n n' : ℕ} (θ : G →* Mat n) (θ' : G →* Mat n') (h : Irr θ) (h' : Irr θ') :
    ∑ x, trF G θ x * trF G θ' x⁻¹ = if trF G θ = trF G θ' then (Nat.card G : ℂ) else 0 := by
  have l : ∑ x, trF G θ x * trF G θ' x⁻¹ = ∑ g : G, (θ g).trace * (θ' g⁻¹).trace := sum_e0 G _ _
  rw [l]
  split_ifs with e
  · have e' := (extendedTrace_eq_iff G θ θ').1 e
    simp only [← e']
    rw [schur1 θ h, Nat.card_eq_fintype_card]
  · refine sum_trace_mul_trace_inv_eq_zero θ θ' h h' ?_
    by_contra c
    exact e ((extendedTrace_eq_iff G θ θ').2 fun g => by_contra fun hg => c ⟨g, hg⟩)
def tens {Q : Type} [Group Q] {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') : Q →* Mat (n * n') where
  toFun g := Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (θ g ⊗ₖ (θ' g⁻¹).transpose)
  map_one' := by simp
  map_mul' a b := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← map_mul, ← map_mul, mul_inv_rev]
theorem tens_tr {Q : Type} [Group Q] {n n' : ℕ} (θ : Q →* Mat n) (θ' : Q →* Mat n') (g : Q) :
    (tens θ θ' g).trace = (θ g).trace * (θ' g⁻¹).trace := by
  have : ∀ M : Matrix (Fin n × Fin n') (Fin n × Fin n') ℂ,
      (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv M).trace = M.trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun i => M i i)
  change (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv _).trace = _
  rw [this, Matrix.trace_kronecker, Matrix.trace_transpose]
theorem exists_tensor_dual_trivial_scalarCharacter {N G : Subgroup Γ} (χ : N →* ℂˣ) {n n' : ℕ} (θ : G →* Mat n) (θ' : G →* Mat n')
    (s : IsScalarCharacterOn θ χ) (s' : IsScalarCharacterOn θ' χ) : ∃ σ : G →* Mat (n * n'), IsScalarCharacterOn σ (1 : N →* ℂˣ) ∧
      ∀ x, trF G σ x = trF G θ x * trF G θ' x⁻¹ := by
  refine ⟨tens θ θ', fun x y e => ?_, fun x => ?_⟩
  · have a := s x y e
    have b := s' x⁻¹ y⁻¹ (by simp [e])
    change Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (θ y ⊗ₖ (θ' y⁻¹).transpose) = _
    have u : (χ x : ℂ) * (χ x⁻¹ : ℂ) = 1 := by rw [← Units.val_mul, ← map_mul]; simp
    rw [a, b, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, u]
    simp
  · by_cases h : x ∈ G
    · lift x to G using h
      rw [show ((x : Γ))⁻¹ = ((x⁻¹ : G) : Γ) from rfl]
      simp only [trF, e0_val]
      exact tens_tr θ θ' x
    · simp [trF, e0, h]
end sub
end RepresentationTraceTensor
end NonSolubleDescent
end
end
