import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Polynomial
open scoped Pointwise

variable {G H P : Type} [Group G] [Group H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] {g n N : ℕ}

variable (G) in
def Completion : Type := ProfiniteGrp.ProfiniteCompletion.completion (.of G)
deriving Group, TopologicalSpace, IsTopologicalGroup, CompactSpace, T2Space, TotallyDisconnectedSpace

def η : G →* Completion G := (ProfiniteGrp.ProfiniteCompletion.eta (.of G)).hom

def Completion.lift (f : G →* P) : Completion G →ₜ* P :=
  (ProfiniteGrp.ProfiniteCompletion.lift (P := .of P) (GrpCat.ofHom f)).hom

def hat (f : G →* H) : Completion G →ₜ* Completion H := Completion.lift (η.comp f)

def power (u : P) : Completion (Multiplicative ℤ) →ₜ* P := Completion.lift (zpowersHom P u)

variable (P) in
def Aut := P ≃ₜ* P

instance instEquivLikeAut : EquivLike (Aut P) P P := inferInstanceAs (EquivLike (P ≃ₜ* P) P P)

instance instMulEquivClassAut : MulEquivClass (Aut P) P P := ⟨fun (α : P ≃ₜ* P) => map_mul α⟩

instance instGroupAut : Group (Aut P) where
  mul α β := β.trans α
  one := .refl P
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := ContinuousMulEquiv.self_trans_symm

instance instTopologicalSpaceAut : TopologicalSpace (Aut P) := .induced (fun α (x : P) => α x) inferInstance

def inn : P →* Aut P :=
  .mk' (fun γ => ⟨MulAut.conj γ, IsTopologicalGroup.continuous_conj γ,
    show Continuous (γ⁻¹ * · * γ) by fun_prop⟩)
    fun γ δ => DFunLike.ext _ _ fun x => congr($(map_mul MulAut.conj γ δ) x)

instance instNormalAutRangeInn : (inn (P := P)).range.Normal :=
  ⟨fun _ ⟨γ, h⟩ α => ⟨α γ, h ▸ eq_mul_inv_of_mul_eq (DFunLike.ext _ _ fun x =>
    show α γ * α x * (α γ)⁻¹ = α (γ * x * γ⁻¹) by simp)⟩⟩

variable (P) in
abbrev Out := Aut P ⧸ (inn (P := P)).range

def outer : Aut P →* Out P := QuotientGroup.mk' _

variable (g n) in
def SurfaceGroup := PresentedGroup (α := Fin g ⊕ Fin g ⊕ Fin n)
  {AnabelianReciprocityLaw.surfaceWord (.of <| .inl ·) (.of <| .inr <| .inl ·) (.of <| .inr <| .inr ·)}
deriving Group

namespace SurfaceGroup

def a (i : Fin g) : SurfaceGroup g n := PresentedGroup.of (.inl i)

def b (i : Fin g) : SurfaceGroup g n := PresentedGroup.of (.inr (.inl i))

def c (i : Fin n) : SurfaceGroup g n := PresentedGroup.of (.inr (.inr i))

theorem map_surfaceWord (f : G →* H) (u v : Fin g → G) (w : Fin n → G) :
    f (AnabelianReciprocityLaw.surfaceWord u v w) = AnabelianReciprocityLaw.surfaceWord (f <| u ·) (f <| v ·) (f <| w ·) := by
  simp [AnabelianReciprocityLaw.surfaceWord, map_list_prod, Function.comp_def]

theorem relation : AnabelianReciprocityLaw.surfaceWord (G := SurfaceGroup g n) a b c = 1 :=
  (map_surfaceWord (PresentedGroup.mk _) ..).symm.trans (PresentedGroup.one_of_mem rfl)

def lift (u v : Fin g → G) (w : Fin n → G) (h : AnabelianReciprocityLaw.surfaceWord u v w = 1) : SurfaceGroup g n →* G :=
  PresentedGroup.toGroup (f := Sum.elim u (Sum.elim v w)) (by simpa [map_surfaceWord] using h)

def fill (h : n ≤ N) : SurfaceGroup g N →* SurfaceGroup g n :=
  lift a b (fun i => if hi : i.1 < n then c ⟨i, hi⟩ else 1) (by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa [AnabelianReciprocityLaw.surfaceWord, List.ofFn_add] using relation)

end SurfaceGroup
open SurfaceGroup

variable (g n) in
def PureAut : Subgroup (MulAut (SurfaceGroup g n)) where
  carrier := {f | ∀ i, IsConj (c i) (f (c i))}
  one_mem' _ := .refl _
  mul_mem' {f _} hf hf' i := (hf i).trans (f.toMonoidHom.map_isConj (hf' i))
  inv_mem' {f} hf i := by simpa using f⁻¹.toMonoidHom.map_isConj (hf i).symm

variable (g) in
def BraidGroup (h : n ≤ N) : Subgroup (MulAut (SurfaceGroup g N)) where
  carrier := {f | f ∈ PureAut g N ∧ ∃ γ, ∀ x, fill h (f x) = γ * fill h x * γ⁻¹}
  one_mem' := ⟨one_mem _, 1, by simp⟩
  mul_mem' := fun ⟨hf, γ, hγ⟩ ⟨hf', δ, hδ⟩ => ⟨mul_mem hf hf', γ * δ, by simp [hγ, hδ, mul_assoc]⟩
  inv_mem' {f} := fun ⟨hf, γ, hγ⟩ => ⟨inv_mem hf, γ⁻¹, f.surjective.forall.2 (by simp [hγ, mul_assoc])⟩

variable (g n) in
abbrev ProSurface := Completion (SurfaceGroup g n)

variable (g) in
abbrev ConfigurationGroup (h : n ≤ N) := Completion (BraidGroup g h)

def fibre (h : n ≤ N) : ProSurface g N →ₜ* ConfigurationGroup g h :=
  hat <| MulAut.conj.codRestrict _ fun γ => ⟨fun _ => isConj_iff.2 ⟨γ, rfl⟩, fill h γ, by simp⟩

variable (g) in
def inertia (i : Fin n) : Subgroup (ProSurface g n) := (Subgroup.zpowers (η (c i))).topologicalClosure

def KeepsCusps (α : Aut (ProSurface g n)) : Prop :=
  ∀ i : Fin n, ∃ γ : ProSurface g n, α '' inertia g i = inn γ '' inertia g i

structure IsLift (h : n ≤ N) (α : Aut (ProSurface g n)) (β : Aut (ProSurface g N)) : Prop where
  extension : ∃ γ : Aut (ConfigurationGroup g h), ∀ x, γ (fibre h x) = fibre h (β x)
  keepsCusps : KeepsCusps β
  fill_apply : ∀ x, hat (fill h) (β x) = α (hat (fill h) x)

variable (g n) in
def admissible : Set (Out (ProSurface g n)) :=
  outer '' {α | ∀ N (h : n ≤ N), ∃ β, IsLift h α β}

variable (g n) in
def mappingClasses : Set (Out (ProSurface g n)) :=
  outer '' {α : Aut (ProSurface g n) | ∃ f ∈ PureAut g (n + 1),
    ∀ x, α (η (fill (n.le_add_right 1) x)) = η (fill (n.le_add_right 1) (f x))}

abbrev Tripod := ProSurface 0 3

def word (u v : P) : Tripod →ₜ* P :=
  Completion.lift (lift ![] ![] ![u, v, (u * v)⁻¹] (by simp [AnabelianReciprocityLaw.surfaceWord]))

def tripod : Tripod →ₜ* ProSurface g (n + 2) :=
  word (η (c (Fin.last n).castSucc)) (η (c (Fin.last (n + 1))))

def TripodValue (s : Out (ProSurface g n)) (t : Out Tripod) : Prop :=
  ∃ α β φ, outer α = s ∧ outer φ = t ∧ IsLift (n.le_add_right 2) α β ∧
    ∀ w, β (tripod w) = tripod (φ w)

structure IsDrinfeldPair (m : Completion (Multiplicative ℤ)) (f : Tripod) (φ : Aut Tripod) : Prop where
  commutator : f ∈ (commutator Tripod).topologicalClosure
  twoCycle : f * word (η (c 1)) (η (c 0)) f = 1
  hexagon : ∀ x y z : Tripod, x * y * z = 1 →
    word z x f * power z m * word y z f * power y m * word x y f * power x m = 1
  pentagon : ∀ (Q : ProfiniteGrp.{0}) (σ₁ σ₂ σ₃ : Q), σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ →
    σ₂ * σ₃ * σ₂ = σ₃ * σ₂ * σ₃ → σ₁ * σ₃ = σ₃ * σ₁ →
    let x₁₂ := σ₁ ^ 2; let x₂₃ := σ₂ ^ 2; let x₃₄ := σ₃ ^ 2
    let x₁₃ := σ₂ * x₁₂ * σ₂⁻¹; let x₂₄ := σ₃ * x₂₃ * σ₃⁻¹
    word x₁₂ (x₂₃ * x₂₄) f * word (x₁₃ * x₂₃) x₃₄ f =
      word x₂₃ x₃₄ f * word (x₁₂ * x₁₃) (x₂₄ * x₃₄) f * word x₁₂ x₂₃ f
  apply_x : φ (η (c 0)) = power (η (c 0)) m ^ 2 * η (c 0)
  apply_y : φ (η (c 1)) = f⁻¹ * (power (η (c 1)) m ^ 2 * η (c 1)) * f

def grothendieckTeichmuller : Set (Out Tripod) := outer '' {φ | ∃ m f, IsDrinfeldPair m f φ}

abbrev Functions := AlgebraicClosure (RatFunc ℂ)

def PointOver (z : ℂ) : Set (integralClosure ℂ[X] Functions →+* ℂ) :=
  {q | ∀ p : ℂ[X], q (algebraMap _ _ p) = p.eval z}

def IsMonodromy (p : integralClosure ℂ[X] Functions →+* ℂ) (ℓ : ℝ → ℂ)
    (γ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ)) : Prop :=
  ∃ q : ℝ → _, (∀ s, q s ∈ PointOver (ℓ s)) ∧ ∀ f,
    ContinuousOn (q · f) (Set.Icc 0 (2 * Real.pi)) ∧ q 0 f = p f ∧ q (2 * Real.pi) f = p (γ • f)

structure IsStandardMarking (μ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ) →ₜ* Tripod) : Prop where
  unramified : ∀ z, z ≠ 0 → z ≠ 1 → ∀ q ∈ PointOver z, ∀ γ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ),
    (∀ f, q (γ • f) = q f) → μ γ = 1
  loops : ∃ p γ₀ γ₁, IsMonodromy p (circleMap 0 (1 / 2)) γ₀ ∧ IsMonodromy p (circleMap 1 (-1 / 2)) γ₁ ∧
    μ γ₀ = η (c 0) ∧ μ γ₁ = η (c 1)

def ActsOnTripod (τ : ℂ ≃+* ℂ) (φ : Aut Tripod) : Prop :=
  ∃ (μ : _) (e : Functions ≃+* Functions), IsStandardMarking μ ∧
    (∀ p : ℂ[X], e (algebraMap _ _ p) = algebraMap _ _ (p.map (τ : ℂ →+* ℂ))) ∧
    ∀ γ γ' : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ), (∀ f, e (γ f) = γ' (e f)) → φ (μ γ) = μ γ'

variable {K : Type} [Field K] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K)

def IharaValue (σ : AnabelianReciprocityLaw.GaloisGroup K) (t : Out Tripod) : Prop :=
  ∃ τ φ, ActsOnTripod τ φ ∧ outer φ = t ∧ ∀ z w : algebraicClosure ℚ ℂ, τ z = w → σ (θ z) = θ w

variable (g n) in
def dualGroup : Set (Out (ProSurface g n)) := {s ∈ admissible g n | TripodValue s 1}

variable (g n) in
def lGroup : Set (Out (ProSurface g n) × AnabelianReciprocityLaw.GaloisGroup K) :=
  {p | p.1 ∈ admissible g n ∧ ∃ t, TripodValue p.1 t ∧ IharaValue θ p.2 t}

def IsParameter (ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n)) : Prop := ∀ σ, (ρ σ, σ) ∈ lGroup g n θ

def HasRationalCusps (X : AnabelianReciprocityLaw.Extension K) : Prop :=
  ∀ I ∈ X.cuspGroups, ∀ e : X.E, ∃ d ∈ X.Δ, MulAut.conj e • I = MulAut.conj d • I

def IsOuterAction (X : AnabelianReciprocityLaw.Extension K) (ρ : AnabelianReciprocityLaw.GaloisGroup K → Out (ProSurface g n)) : Prop :=
  ∃ j : ProSurface g n →* X.E, Continuous j ∧ Function.Injective j ∧ j.range = X.Δ ∧
    X.cuspGroups = {I | ∃ i, ∃ d ∈ X.Δ, I = MulAut.conj d • (inertia g i).map j} ∧
    ∀ e, ∃ α, outer α = ρ (X.proj e) ∧ ∀ x, j (α x) = e * j x * e⁻¹

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
