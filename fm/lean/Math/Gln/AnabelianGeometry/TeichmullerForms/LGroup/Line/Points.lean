import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω]

variable (k Ω) in
structure Point where
  hom : integralClosure k[X] Ω →+* ℂ

namespace Point

@[ext] theorem ext {p q : Point k Ω} (h : ∀ f, p.hom f = q.hom f) : p = q := congrArg mk (RingHom.ext h)

instance instTopologicalSpace : TopologicalSpace (Point k Ω) := .induced (fun p f => p.hom f) inferInstance

theorem continuous_iff {Y : Type} [TopologicalSpace Y] {P : Y → Point k Ω} :
    Continuous P ↔ ∀ f, Continuous fun y => (P y).hom f := continuous_induced_rng.trans continuous_pi_iff

@[fun_prop] theorem continuous_hom (f) : Continuous fun p : Point k Ω => p.hom f :=
  continuous_iff.1 continuous_id f

def const (p : Point k Ω) : k →+* ℂ := p.hom.comp ((algebraMap k[X] _).comp C)

def coord (p : Point k Ω) : ℂ := p.hom (algebraMap k[X] _ X)

@[fun_prop] theorem continuous_coord : Continuous (coord (k := k) (Ω := Ω)) := continuous_hom _

theorem hom_algebraMap (p : Point k Ω) (f : k[X]) : p.hom (algebraMap _ _ f) = f.eval₂ p.const p.coord :=
  congr($(ringHom_ext (f := p.hom.comp (algebraMap k[X] _)) (g := eval₂RingHom p.const p.coord)
    (by simp [const]) (by simp [coord])) f)

end Point

variable {j : k →+* ℂ} {js : I → k →+* ℂ} {ℓ : I → ℂ} {Z Z' : Set ℂ} {p q x : Point k Ω}

def Follows (js : I → k →+* ℂ) (ℓ : I → ℂ) (p q : Point k Ω) : Prop :=
  ∃ P : Path p q, ∀ s, (P s).const = js s ∧ (P s).coord = ℓ s

abbrev Joins (j : k →+* ℂ) (Z : Set ℂ) (p q : Point k Ω) : Prop :=
  JoinedIn {x | x.const = j ∧ x.coord ∉ Z} p q

theorem Follows.source (h : Follows js ℓ p q) : p.const = js 0 ∧ p.coord = ℓ 0 := by
  simpa using h.choose_spec 0

theorem Follows.target (h : Follows js ℓ p q) : q.const = js 1 ∧ q.coord = ℓ 1 := by
  simpa using h.choose_spec 1

theorem Follows.continuous (h : Follows js ℓ p q) : Continuous ℓ :=
  (Point.continuous_coord.comp h.choose.continuous).congr fun s => (h.choose_spec s).2

theorem joins_iff : Joins j Z p q ↔ ∃ ℓ, (∀ s, ℓ s ∉ Z) ∧ Follows (fun _ => j) ℓ p q :=
  ⟨fun ⟨P, h⟩ => ⟨_, fun s => (h s).2, P, fun s => ⟨(h s).1, rfl⟩⟩,
    fun ⟨_, hZ, P, h⟩ => ⟨P, fun s => ⟨(h s).1, (h s).2 ▸ hZ s⟩⟩⟩

theorem Joins.anti (h : Joins j Z p q) (hZ : Z' ⊆ Z) : Joins j Z' p q :=
  h.mono fun _ hx => ⟨hx.1, fun h => hx.2 (hZ h)⟩

def cuspLoop : Option ℂ → ℝ → I → ℂ
  | none, ε, s => (circleMap 0 ε (2 * Real.pi * s))⁻¹
  | some z, ε, s => circleMap z ε (2 * Real.pi * s)

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] (γ : Ω ≃ₐ[RatFunc k] Ω)

instance instMulActionAlgEquivRatFuncPoint : MulAction (Ω ≃ₐ[RatFunc k] Ω) (Point k Ω) where
  smul γ p := ⟨p.hom.comp (MulSemiringAction.toRingHom _ _ γ⁻¹)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem Point.smul_hom (p : Point k Ω) (f) : (γ • p).hom f = p.hom (γ⁻¹ • f) := rfl

@[simp] theorem Point.smul_const (p : Point k Ω) : (γ • p).const = p.const := by ext; simp [const]

@[simp] theorem Point.smul_coord (p : Point k Ω) : (γ • p).coord = p.coord := by simp [coord]

instance instContinuousConstSMulAlgEquivRatFuncPoint : ContinuousConstSMul (Ω ≃ₐ[RatFunc k] Ω) (Point k Ω) :=
  ⟨fun γ => Point.continuous_iff.2 fun f => Point.continuous_hom (γ⁻¹ • f)⟩

theorem Follows.smul (h : Follows js ℓ p q) : Follows js ℓ (γ • p) (γ • q) :=
  ⟨h.choose.map (continuous_const_smul γ), by simpa using h.choose_spec⟩

theorem Joins.smul (h : Joins j Z p q) : Joins j Z (γ • p) (γ • q) :=
  joins_iff.2 ((joins_iff.1 h).imp fun _ h => ⟨h.1, h.2.smul γ⟩)

variable {r : ℕ} {G : Type} [Group G] [TopologicalSpace G]

def UnramifiedOff (S : Fin r → k) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G) : Prop :=
  ∀ p : Point k Ω, p.coord ∉ Set.range (p.const ∘ S) → ∀ γ : Ω ≃ₐ[RatFunc k] Ω, γ • p = p → μ γ = 1

structure IsBetti (j : k →+* ℂ) (S : Fin r → k) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1))
    (p : Point k Ω) : Prop where
  loops : μ '' {γ | Joins j (Set.range (j ∘ S)) (γ • p) p} = Set.range η
  lasso : ∀ i, ∀ᶠ ε in 𝓝[>] 0, ∃ (q : Point k Ω) (γ : Ω ≃ₐ[RatFunc k] Ω), μ γ = η (c i) ∧
    Joins j (Set.range (j ∘ S)) p q ∧
    Follows (fun _ => j) (cuspLoop (Fin.cases none (fun i => some (j (S i))) i) ε) (γ • q) q

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
