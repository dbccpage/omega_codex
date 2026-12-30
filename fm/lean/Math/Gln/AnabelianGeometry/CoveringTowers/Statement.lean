import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

def surfaceRelator {g : ℕ} {Γ : Type*} [Group Γ] (x : Fin g ⊕ Fin g → Γ) : Γ :=
  (List.ofFn fun i => x (.inl i) * x (.inr i) * (x (.inl i))⁻¹ * (x (.inr i))⁻¹).prod

def PowerIndexSubgroup (p : ℕ) (Γ : Type) [Group Γ] : Type :=
  {N : FiniteIndexNormalSubgroup Γ // ∃ n, N.toSubgroup.index = p ^ n}

def productOfQuotients (p : ℕ) (Γ : Type) [Group Γ] : ProfiniteGrp :=
  .pi fun N : PowerIndexSubgroup p Γ => .ofFiniteGrp (.of (Γ ⧸ N.1.toSubgroup))

def toProductOfQuotients (p : ℕ) (Γ : Type) [Group Γ] : Γ →* productOfQuotients p Γ :=
  .mk' (fun x N => (QuotientGroup.mk x : Γ ⧸ N.1.toSubgroup)) fun _ _ => rfl

def proPCompletion (p : ℕ) (Γ : Type) [Group Γ] : ProfiniteGrp :=
  .ofClosedSubgroup (G := productOfQuotients p Γ)
    ⟨(toProductOfQuotients p Γ).range.topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩

def SurfaceGroup (p g : ℕ) : ProfiniteGrp :=
  proPCompletion p (PresentedGroup {surfaceRelator (g := g) FreeGroup.of})

section Subgroups

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def derived (H : Subgroup E) : ℕ → Subgroup E
  | 0 => H
  | k + 1 => ⁅derived H k, derived H k⁆.topologicalClosure

instance derived_normal (H : Subgroup E) [H.Normal] (k : ℕ) : (derived H k).Normal := by
  induction k with
  | zero => assumption
  | succ k _ => exact Subgroup.is_normal_topologicalClosure _

structure IsOpenIn (U P : Subgroup E) : Prop where
  le : U ≤ P
  isOpen : IsOpen (U.subgroupOf P : Set P)

end Subgroups

structure Extension (Δ : Type) [Group Δ] [TopologicalSpace Δ] (G : ProfiniteGrp.{0}) where
  group : ProfiniteGrp.{0}
  proj : group →ₜ* G
  proj_surjective : Function.Surjective proj
  nonempty_equiv : Nonempty (proj.toMonoidHom.ker ≃ₜ* Δ)

section Extensions

variable {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ'] [TopologicalSpace Δ']
  {G : ProfiniteGrp.{0}}

abbrev Extension.kernel (X : Extension Δ G) : Subgroup X.group := X.proj.toMonoidHom.ker

structure Extension.Surjection (Y : Extension Δ' G) (X : Extension Δ G) where
  hom : Y.group →ₜ* X.group
  surjective : Function.Surjective hom
  proj_hom : ∀ y, X.proj (hom y) = Y.proj y

end Extensions

abbrev Level (p g k : ℕ) (G : ProfiniteGrp.{0}) :=
  Extension (SurfaceGroup p g ⧸ derived (⊤ : Subgroup (SurfaceGroup p g)) k) G

variable {p g k : ℕ} {G : ProfiniteGrp.{0}}

structure Lift (X : Level p g k G) where
  level : Level p g (k + 1) G
  down : level.Surjection X

def Lift.Isomorphic {X : Level p g k G} (L L' : Lift X) : Prop :=
  ∃ f : L.level.group ≃ₜ* L'.level.group, ∀ y, L'.down.hom (f y) = L.down.hom y

variable [Fact p.Prime]

variable (p g G) in
structure FullRepresentation where
  hom : G →ₜ* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]
  multiplier : G →ₜ* ℤ_[p]
  similitude : ∀ γ, hom γ * J (Fin g) ℤ_[p] * (hom γ)ᵀ = multiplier γ • J (Fin g) ℤ_[p]
  full : ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∃ γ, hom γ = A

def Extension.LiesOver {Δ : Type} [Group Δ] [TopologicalSpace Δ] (X : Extension Δ G)
    (ρ : FullRepresentation p g G) : Prop :=
  ∃ f : X.kernel →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), Function.Surjective f ∧
    ∀ (e : X.group) (x : X.kernel), (f (MulAut.conjNormal e x)).toAdd = ρ.hom (X.proj e) *ᵥ (f x).toAdd

section Families

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

variable (p) in
def firstCohomology (N : Subgroup E) : Submodule (PadicAlgCl p) (N → PadicAlgCl p) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp only [Pi.add_apply, h.2, h'.2]; ring⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x y => by simp [h.2, mul_add]⟩

variable (p) in
def firstCohomologyMap (N : Subgroup E) [N.Normal] (e : E) :
    Module.End (PadicAlgCl p) (firstCohomology p N) :=
  (LinearMap.funLeft _ _ (MulAut.conjNormal e)).restrict fun _ h =>
    ⟨h.1.comp (Continuous.subtype_mk (by fun_prop : Continuous fun x : N => e * x * e⁻¹) _),
      fun x y => by simp only [LinearMap.funLeft_apply, map_mul, h.2]⟩

variable (p E) in
abbrev Family := Subgroup E → E → PadicAlgCl p

open Classical in
variable (p) in
def homologyTrace : Family p E := fun N e =>
  if _ : N.Normal then LinearMap.trace _ _ (firstCohomologyMap p N e) else 0

def eigenspaceTrace (t : E → PadicAlgCl p) (N : Subgroup E) {U : Subgroup E}
    (χ : U →* PadicAlgCl p) (e : E) : PadicAlgCl p :=
  (N.relIndex U : PadicAlgCl p)⁻¹ * ∑ᶠ u : U ⧸ N.subgroupOf U, χ u.out⁻¹ * t (u.out * e)

def characterStabilizer {U : Subgroup E} (χ : U →* PadicAlgCl p) : Subgroup E where
  carrier := {e | ∀ x : E,
    Function.extend Subtype.val χ 0 (e * x * e⁻¹) = Function.extend Subtype.val χ 0 x}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by rw [← hb x, ← ha (b * x * b⁻¹)]; group
  inv_mem' {a} ha x := by rw [← ha]; group

def Family.member (V : Family p E) {U : Subgroup E} (χ : U →* PadicAlgCl p) : E → PadicAlgCl p :=
  eigenspaceTrace (V (χ.ker.map U.subtype).normalCore) (χ.ker.map U.subtype).normalCore χ

def Generically (U : Subgroup E) (P : (U →* PadicAlgCl p) → Prop) : Prop :=
  ∃ S : Finset U, (∀ x ∈ S, (x : E) ∉ derived U 1) ∧
    ∀ χ : U →* PadicAlgCl p, IsOpen (χ.ker : Set U) → (∀ x ∈ S, χ x ≠ 1) → P χ

def IsIrreducibleCharacter (H : Subgroup E) (n : ℕ) (t : E → PadicAlgCl p) : Prop :=
  ∃ r : H →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p),
    Submodule.span (PadicAlgCl p) (Set.range r) = ⊤ ∧ ∀ e : H, t e = (r e).trace

end Families

structure IsIntegralFamily (ρ : FullRepresentation p g G) (X : Level p g k G)
    (V : Family p X.group) : Prop where
  character : ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    ∃ (n : ℕ) (r : X.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, V N e = (r e).trace
  invariants : ∀ (N' N : Subgroup X.group) [N'.Normal] [N.Normal], IsOpenIn N' X.kernel → N' ≤ N →
    N ≤ X.kernel → V N = eigenspaceTrace (V N') N' (1 : N →* PadicAlgCl p)
  deck : ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → ∀ x ∈ X.kernel,
    (x ∈ N → V N x = 2 + (2 * g - 2) * N.relIndex X.kernel) ∧ (x ∉ N → V N x = 2)
  base : ∀ e, V X.kernel e = algebraMap ℚ_[p] _ ((ρ.hom (X.proj e)).trace : ℤ_[p])
  abelian : 2 ≤ k → ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    derived X.kernel 1 ≤ N → V N = homologyTrace p N
  congruence : ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → ∀ e : X.group,
    ∃ a : ℤ_[p], V N e = algebraMap ℚ_[p] _ (1 + ρ.multiplier (X.proj e) +
      Nat.card ↥(X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)}) * a : ℤ_[p])

def Lift.family {X : Level p g k G} (L : Lift X) : Family p X.group := fun N e =>
  homologyTrace p (N.comap L.down.hom.toMonoidHom) (Function.surjInv L.down.surjective e)

def Agree (X : Level p g k G) (V W : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → V N = W N

structure Cover (X : Level p g k G) where
  subgroup : Subgroup X.group
  isOpenIn : IsOpenIn subgroup X.kernel
  derived_le : derived X.kernel (k - 1) ≤ subgroup

def IsGenericTwist (X : Level p g k G) (V W : Family p X.group) : Prop :=
  ∀ U : Cover X, Generically U.subgroup fun χ => ∃ ψ : characterStabilizer χ →ₜ* PadicAlgCl p,
    ∀ e : characterStabilizer χ, V.member χ e = ψ e * W.member χ e

def IsUnimodular (ρ : FullRepresentation p g G) (X : Level p g 1 G) (V : Family p X.group) : Prop :=
  ∃ s : G →ₜ* X.group, (∀ γ, X.proj (s γ) = γ) ∧
    ∀ χ : X.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set X.kernel) → χ ≠ 1 →
      ∃ (n : ℕ) (r : (characterStabilizer χ).comap s.toMonoidHom →ₜ*
          Matrix (Fin n) (Fin n) (PadicAlgCl p)),
        ∀ γ, (r γ).trace = V.member χ (s γ) ∧
          (r γ).det = algebraMap ℚ_[p] _ (ρ.multiplier γ : ℤ_[p]) ^ (g - 1)

def MetabelianTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G) (X : Level p g 1 G),
    2 ≤ g → 4 * g - 1 ≤ p → X.LiesOver ρ →
    (∀ L : Lift X, IsIntegralFamily ρ X L.family) ∧
    ∀ V, IsIntegralFamily ρ X V → IsUnimodular ρ X V →
      (∃ L : Lift X, Agree X V L.family ∧ ∀ L' : Lift X, Agree X V L'.family → L.Isomorphic L') ∧
      ∀ χ : X.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set X.kernel) → χ ≠ 1 →
        IsIrreducibleCharacter (characterStabilizer χ) (2 * g - 2) (V.member χ)

def LiftingTheorem : Prop :=
  ∀ (p g k : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G)
    (X : Level p g k G), 2 ≤ g → 4 * g - 1 ≤ p → 2 ≤ k → X.LiesOver ρ →
    (∀ L : Lift X, IsIntegralFamily ρ X L.family) ∧
    ∀ V, IsIntegralFamily ρ X V →
      (∃ L : Lift X, IsGenericTwist X V L.family ∧
        ∀ L' : Lift X, IsGenericTwist X V L'.family → L.Isomorphic L') ∧
      ∀ U : Cover X, Generically U.subgroup fun χ => IsIrreducibleCharacter (characterStabilizer χ)
        ((2 * g - 2) * U.subgroup.relIndex X.kernel) (V.member χ)

variable (p g G) in
structure Chain where
  level (k : ℕ) : Level p g (k + 1) G
  down (k : ℕ) : (level (k + 1)).Surjection (level k)

structure Chain.Cone (C : Chain p g G) (Φ : Extension (SurfaceGroup p g) G) where
  toLevel (k : ℕ) : Φ.Surjection (C.level k)
  compatible : ∀ k y, (C.down k).hom ((toLevel (k + 1)).hom y) = (toLevel k).hom y

def LimitTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}),
    (∀ Φ : Extension (SurfaceGroup p g) G, ∃ C : Chain p g G, Nonempty (C.Cone Φ)) ∧
    ∀ C : Chain p g G, ∃ (Φ : Extension (SurfaceGroup p g) G) (c : C.Cone Φ),
      ∀ (Φ' : Extension (SurfaceGroup p g) G) (c' : C.Cone Φ'),
        ∃ f : Φ.group ≃ₜ* Φ'.group, ∀ k y, (c'.toLevel k).hom (f y) = (c.toLevel k).hom y

end MainClauses.AnabelianReciprocity.Tower
