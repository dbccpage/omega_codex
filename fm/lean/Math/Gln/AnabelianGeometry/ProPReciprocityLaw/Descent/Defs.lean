import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology AnabelianReciprocityLaw
open scoped Pointwise

def globalGalois (k : Type) [Field k] : Filter (k ≃+* k) := ⨅ c : k, 𝓟 {σ | σ c = c}

variable (p : ℕ) [Fact p.Prime]

def localGalois : Filter (PadicAlgCl p ≃+* PadicAlgCl p) :=
  map AlgEquiv.toRingEquiv (𝓝 (1 : Gal(PadicAlgCl p/ℚ_[p])))

section members
variable (P : Type) [Group P] [TopologicalSpace P]

abbrev Character := P →* (PadicAlgCl p)ˣ

def generic : Filter (Character p P) :=
  𝓟 {t | IsOpen (t.ker : Set P)} ⊓
    ⨅ (y : P) (_ : ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1), 𝓟 {t | t y ≠ 1}

variable {P}

def layer (U : Subgroup P) : Submodule (PadicAlgCl p) (P → PadicAlgCl p) where
  carrier := {f | Continuous f ∧ (∀ x ∉ U, f x = 0) ∧ ∀ x ∈ U, ∀ y ∈ U, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x h => by simp [hf.2.1 x h, hg.2.1 x h],
    fun x hx y hy => by simp [hf.2.2 x hx y hy, hg.2.2 x hx y hy, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x h => by simp [hf.2.1 x h],
    fun x hx y hy => by simp [hf.2.2 x hx y hy, mul_add]⟩

variable {p} (t : Character p P)

def cohomology : Submodule (PadicAlgCl p) (P → PadicAlgCl p) where
  carrier := {f | f ∈ layer p t.ker ∧ ∀ γ x, f (γ * x * γ⁻¹) = t γ * f x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun γ x => by simp [hf.2, hg.2, mul_add]⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun γ x => by simp [hf.2, mul_left_comm]⟩

abbrev Member := Module.Dual (PadicAlgCl p) (cohomology t)

open Classical in
def pullback (s : Character p P) (α : MulAut P) : cohomology t →ₗ[PadicAlgCl p] cohomology s :=
  if h : ∀ f ∈ cohomology t, f ∘ α ∈ cohomology s then
    (LinearMap.funLeft (PadicAlgCl p) (PadicAlgCl p) α).restrict h else 0

def memberAction (α : MulAut P) : Module.End (PadicAlgCl p) (Member t) := (pullback t t α).dualMap

def AgreeProjectively {G : Type} (l : Filter G) (Φ Ψ : G → MulAut P) : Prop :=
  ∀ᶠ σ in l, ∃ c : PadicAlgCl p, ∀ f ∈ cohomology t, ∀ x, f (Ψ σ x) = c * f (Φ σ x)

def ActsIrreducibly {G : Type} (l : Filter G) (Φ : G → MulAut P) : Prop :=
  ∀ S ∈ l, Submodule.span (PadicAlgCl p) ((fun σ => memberAction t (Φ σ)) '' S) = ⊤

end members

section curves
variable (k : Type) [Field k] (P : Type) [Group P] [TopologicalSpace P]

structure UniversalCover (p : ℕ) (k : Type) [Field k] (P : Type) [Group P] [TopologicalSpace P] where
  E : Type
  [field : Field E]
  [algebra : Algebra k E]
  [action : MulSemiringAction P E]
  [commutes : SMulCommClass P k E]
  isOpen : ∀ y : E, IsOpen (MulAction.stabilizer P y : Set P)
  trdeg : Algebra.trdeg k E = 1
  fg : (FixedPoints.intermediateField P : IntermediateField k E).FG
  unramified : ∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap k E c ∈ V) →
    ∀ γ : P, γ • V = V → γ = 1
  exists_root : ∀ f : E, (∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap k E c ∈ V) →
    ∃ u, V.valuation f = V.valuation u ^ p) → ∃ u, f = u ^ p

attribute [instance] UniversalCover.field UniversalCover.algebra UniversalCover.action
  UniversalCover.commutes

def UniversalCover.level {p : ℕ} {k : Type} [Field k] {P : Type} [Group P] [TopologicalSpace P]
    (X : UniversalCover p k P) (U : Subgroup P) : IntermediateField k X.E :=
  FixedPoints.intermediateField U

structure Curve (p : ℕ) (k : Type) [Field k] (P : Type) [Group P] [TopologicalSpace P]
    extends UniversalCover p k P where
  constants : Finset k
  point : ValuationSubring E
  point_ne_top : point ≠ ⊤
  algebraMap_mem_point : ∀ c, algebraMap k E c ∈ point
  lift : (k ≃+* k) → E ≃+* E
  aut : (k ≃+* k) → MulAut P
  continuous_aut : ∀ σ, Continuous (aut σ)
  lift_smul : ∀ σ (γ : P) y, lift σ (γ • y) = aut σ γ • lift σ y
  lift_mem_point : ∀ σ y, lift σ y ∈ point ↔ y ∈ point
  lift_algebraMap : ∀ σ ∈ fixingSubgroup (k ≃+* k) (constants : Set k), ∀ c,
    lift σ (algebraMap k E c) = algebraMap k E (σ c)
  lift_mul : ∀ σ ∈ fixingSubgroup (k ≃+* k) (constants : Set k),
    ∀ τ ∈ fixingSubgroup (k ≃+* k) (constants : Set k), lift (σ * τ) = lift σ * lift τ
  eventually_lift_eq : ∀ y, ∀ᶠ σ in globalGalois k, lift σ y = y

abbrev Curve.galois {p : ℕ} {k : Type} [Field k] {P : Type} [Group P] [TopologicalSpace P]
    (X : Curve p k P) : Subgroup (k ≃+* k) := fixingSubgroup (k ≃+* k) (X.constants : Set k)

end curves

section extensions
variable {K : Type} [Field K] (X : Extension K)

structure ProModel (p : ℕ) {K : Type} [Field K] (X : Extension K) (k : Type) [Field k]
    [Algebra K k] where
  C : FieldCurve k
  cusps : C.cusps = ∅
  θ : AlgebraicClosure K →+* C.Ω
  θ_algebraMap : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)
  f : (C.Ω ≃ₐ[C.F] C.Ω) →* X.E
  continuous : Continuous f
  proj_apply : ∀ s y, θ (X.proj (f s) y) = s (θ y)
  map : C.geometric.map f = X.Δ
  eq_one_iff : ∀ s : C.geometric, f s = 1 ↔ ∀ N : OpenNormalSubgroup C.geometric,
    C.kernel.subgroupOf C.geometric ≤ N.toSubgroup → IsPGroup p (C.geometric ⧸ N.toSubgroup) → s ∈ N

structure Marking (P : Type) [Group P] [TopologicalSpace P] where
  hom : P →* X.Δ
  isOpenEmbedding : IsOpenEmbedding hom

def Marking.Induces {K : Type} [Field K] {X : Extension K} {P : Type} [Group P] [TopologicalSpace P]
    (j : Marking X P) {k : Type} [Field k] (ι : AlgebraicClosure K →+* k) (l : Filter (k ≃+* k))
    (Φ : (k ≃+* k) → MulAut P) : Prop :=
  ∀ U ∈ 𝓝 (1 : X.E), ∀ᶠ σ in l, ∃ e ∈ U, (∀ y, ι (X.proj e y) = σ (ι y)) ∧
    ∀ γ, (j.hom (Φ σ γ) : X.E) = e * j.hom γ * e⁻¹

end extensions
end MainClauses.AnabelianReciprocity.ProP
