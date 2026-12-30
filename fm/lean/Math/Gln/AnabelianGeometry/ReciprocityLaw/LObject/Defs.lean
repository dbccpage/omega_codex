import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Matrix Function

section kOne
variable (A : Type) {B : Type} [Ring A] [Ring B]

def K₁.relations : Set (FreeGroup (Σ n, GL (Fin n) A)) :=
  {r | ∃ n g h, r = .of ⟨n, g * h⟩ / (.of ⟨n, g⟩ * .of ⟨n, h⟩)} ∪
  {r | ∃ (n m : ℕ) (g : GL (Fin n) A) (h : GL (Fin (n + m)) A),
    h.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks g.val 0 0 1) ∧
    r = .of ⟨n + m, h⟩ / .of ⟨n, g⟩}

def K₁ : Type := Abelianization (PresentedGroup (K₁.relations A))
deriving CommGroup

variable {A}

def K₁.mk {n : ℕ} (g : GL (Fin n) A) : K₁ A := Abelianization.of (PresentedGroup.of ⟨n, g⟩)

structure Resolution (π : A →+* B) where
  (n₀ n₁ n₂ : ℕ)
  d₀ : Fin n₀ → B
  d₁ : Matrix (Fin n₀) (Fin n₁) A
  d₂ : Matrix (Fin n₁) (Fin n₂) A
  surjective : Surjective fun x : Fin n₀ → A => d₀ ⬝ᵥ π ∘ x
  exact₀ : Exact d₁.mulVec fun x => d₀ ⬝ᵥ π ∘ x
  exact₁ : Exact d₂.mulVec d₁.mulVec
  injective : Injective d₂.mulVec

def IsTransfer (π : A →+* B) (b : B) (x : K₁ A) : Prop :=
  ∃ (P : Resolution π) (g₀ : GL (Fin P.n₀) A) (g₁ : GL (Fin P.n₁) A) (g₂ : GL (Fin P.n₂) A),
    P.d₀ ᵥ* g₀.val.map π = b • P.d₀ ∧ g₀.val * P.d₁ = P.d₁ * g₁.val ∧
    g₁.val * P.d₂ = P.d₂ * g₂.val ∧ x = K₁.mk g₀ / K₁.mk g₁ * K₁.mk g₂

end kOne

section series
variable {P S A k : Type} [Ring A] [CommRing k]

def zetaProduct [LinearOrder P] (a : P → A) : MvPowerSeries P A :=
  fun m => (m.support.sort.map fun v => a v ^ m v).prod

def eulerProduct (z : P → PowerSeries k) : MvPowerSeries P k :=
  fun m => m.prod fun v i => PowerSeries.coeff i (z v)

open Classical in
def HasValue [Finite S] (x : K₁ (MvPowerSeries P A)) (r : A → Matrix S S k)
    (Z : MvPowerSeries P k) : Prop :=
  letI := Fintype.ofFinite S
  ∃ D : K₁ (MvPowerSeries P A) →* MvPowerSeries P k, D x = Z ∧
    ∀ (n : ℕ) (g : GL (Fin n) (MvPowerSeries P A)), D (K₁.mk g) =
      det (R := MvPowerSeries P k) (of fun (i j : Fin n × S) m => r (g.val i.1 j.1 m) i.2 j.2)

end series

section groupRing
variable (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) {H : Type} [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H]

def completedGroupRing :
    Subalgebra ℤ_[ℓ] (∀ N : OpenNormalSubgroup G, MonoidAlgebra ℤ_[ℓ] (G ⧸ N.toSubgroup)) where
  carrier := {a | ∀ (M N : OpenNormalSubgroup G) (h : M ≤ N), MonoidAlgebra.mapDomainAlgHom ℤ_[ℓ] ℤ_[ℓ]
    (QuotientGroup.map M.toSubgroup N.toSubgroup (.id G) h) (a M) = a N}
  add_mem' ha hb M N h := (map_add _ _ _).trans (congrArg₂ _ (ha M N h) (hb M N h))
  mul_mem' ha hb M N h := (map_mul _ _ _).trans (congrArg₂ _ (ha M N h) (hb M N h))
  algebraMap_mem' c _ _ _ := AlgHom.commutes _ c

def CompletedGroupRing : Type := completedGroupRing ℓ G
deriving Ring, Algebra ℤ_[ℓ]

namespace CompletedGroupRing
variable {G}

def of : G →* CompletedGroupRing ℓ G :=
  (MonoidHom.pi fun N : OpenNormalSubgroup G =>
    (MonoidAlgebra.of ℤ_[ℓ] _).comp (QuotientGroup.mk' N.toSubgroup)).codRestrict
      (completedGroupRing ℓ G) fun _ _ _ _ => MonoidAlgebra.mapDomain_single

def component (N : OpenNormalSubgroup G) :
    CompletedGroupRing ℓ G →ₐ[ℤ_[ℓ]] MonoidAlgebra ℤ_[ℓ] (G ⧸ N.toSubgroup) :=
  (Pi.evalAlgHom _ _ N).comp (completedGroupRing ℓ G).val

def preimage (f : G →* H) (hf : Continuous f) (N : OpenNormalSubgroup H) : OpenNormalSubgroup G :=
  ⟨N.toOpenSubgroup.comap f hf, N.isNormal'.comap f⟩

def map (f : G →* H) (hf : Continuous f) : CompletedGroupRing ℓ G →+* CompletedGroupRing ℓ H :=
  (RingHom.pi fun N : OpenNormalSubgroup H => (MonoidAlgebra.mapDomainRingHom ℤ_[ℓ]
    (QuotientGroup.map (preimage f hf N).toSubgroup N.toSubgroup f le_rfl)).comp
      (component ℓ (preimage f hf N)).toRingHom).codRestrict (completedGroupRing ℓ H) <| by
    intro a M N h
    refine Eq.trans ?_ (congrArg (MonoidAlgebra.mapDomain _)
      (a.2 (preimage f hf M) (preimage f hf N) fun _ hx => h hx))
    refine congrArg MonoidAlgebra.ofCoeff (Finsupp.mapDomain_comp.symm.trans
      ((Finsupp.mapDomain_congr ?_).trans Finsupp.mapDomain_comp))
    rintro ⟨x⟩ _
    rfl

variable [IsTopologicalGroup G] [CompactSpace G]

def core (R : OpenSubgroup G) : OpenNormalSubgroup G :=
  have : R.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  ⟨⟨R.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ R.isClosed)⟩, Subgroup.normalCore_normal _⟩

open Classical in
def permutation (R : OpenSubgroup G) (a : CompletedGroupRing ℓ G) :
    Matrix (G ⧸ R.toSubgroup) (G ⧸ R.toSubgroup) ℚ_[ℓ] :=
  .of fun x y => (component ℓ (core R) a).coeff.sum fun g c => if g.out • y = x then c else 0

end CompletedGroupRing
end groupRing
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
