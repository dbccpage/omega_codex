import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace L0
def HomologyIsHodgeTate {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ1 : G1 → MulAut F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
    {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V,
        ψ ⟨ρ1 σ (u : F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u}

structure Arith (X : Ctx p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 → MulAut X.F
  co : G1 → G1 → X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  co_cont : Continuous fun q : G1 × G1 => co q.1 q.2
  ρ_mul : ∀ (s t : G1) (y : X.F), ρ1 s (ρ1 t y) = co s t * ρ1 (s * t) y * (co s t)⁻¹
  co_co : ∀ s t u : G1, ρ1 s (co t u) * co s (t * u) = co s t * co (s * t) u
  co_one_left : ∀ t : G1, co 1 t = 1
  co_one_right : ∀ s : G1, co s 1 = 1
  co_in : ∀ s t : G1, (s : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (t : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → co s t = 1
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  marked : ∀ c : Fin X.n, ∃ e : Multiplicative ℤ_[p] →* X.F, Continuous e ∧ e (Multiplicative.ofAdd 1) = X.x c ∧
    ∀ σ : G1, ∃ t : X.F, ρ1 σ (X.x c) =
      t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹
  ht : HomologyIsHodgeTate ρ1

namespace Arith
variable {X : Ctx p} (A : Arith X)
@[simp] theorem ρ_one : A.ρ1 1 = 1 := by rw [A.res 1 1 rfl, map_one]
attribute [simp] co_one_left co_one_right
theorem ρ_mul' (s t : A.G1) (y : X.F) : A.ρ1 (s * t) y = (A.co s t)⁻¹ * A.ρ1 s (A.ρ1 t y) * A.co s t := by
  rw [A.ρ_mul]; group
theorem ρ_inv_ρ (s : A.G1) (y : X.F) : A.ρ1 s⁻¹ (A.ρ1 s y) = A.co s⁻¹ s * y * (A.co s⁻¹ s)⁻¹ := by
  rw [A.ρ_mul, inv_mul_cancel, A.ρ_one]; rfl
theorem ρ_ρ_inv (s : A.G1) (y : X.F) : A.ρ1 s (A.ρ1 s⁻¹ y) = A.co s s⁻¹ * y * (A.co s s⁻¹)⁻¹ := by
  rw [A.ρ_mul, mul_inv_cancel, A.ρ_one]; rfl
theorem ρ_co_inv (s : A.G1) : A.ρ1 s (A.co s⁻¹ s) = A.co s s⁻¹ := by
  have h := A.co_co s s⁻¹ s
  simpa using h
theorem co_small (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p),
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ A.G1 ∧
      ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ U → (t : padicAbsGaloisGroup p) ∈ U → A.co s t ∈ N := by
  have h1 : (fun q : A.G1 × A.G1 => A.co q.1 q.2) ⁻¹' (N : Set X.F) ∈ nhds ((1, 1) : A.G1 × A.G1) :=
    (hN.preimage A.co_cont).mem_nhds (by simp)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨w, hw, hwo, hw1⟩ := mem_nhds_iff.1 (Filter.inter_mem hu hv)
  have hV : IsOpen (Subtype.val '' w) := A.G1_open.isOpenEmbedding_subtypeVal.isOpenMap _ hwo
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, hw1, rfl⟩
  refine ⟨U.toSubgroup, U.isOpen, fun g hg => ?_, fun s t hs ht => ?_⟩
  · obtain ⟨g', -, rfl⟩ := hU hg
    exact g'.2
  · obtain ⟨s', hs', e1⟩ := hU hs
    obtain ⟨t', ht', e2⟩ := hU ht
    obtain rfl : s' = s := Subtype.ext e1
    obtain rfl : t' = t := Subtype.ext e2
    exact huv (Set.mk_mem_prod (hw hs').1 (hw ht').2)
end Arith
end L0

namespace CrossedProductTowers
open L0
@[ext] structure GroupCrossedProduct {X : Ctx p} (A : L0.Arith X) : Type where
  left : X.F
  right : A.G1

namespace GroupCrossedProduct
variable {X : Ctx p} {A : L0.Arith X}
instance instMul : Mul (GroupCrossedProduct A) := ⟨fun a b => ⟨a.left * A.ρ1 a.right b.left * A.co a.right b.right, a.right * b.right⟩⟩
instance instOne : One (GroupCrossedProduct A) := ⟨⟨1, 1⟩⟩
instance instInv : Inv (GroupCrossedProduct A) := ⟨fun a => ⟨(A.co a.right⁻¹ a.right)⁻¹ * A.ρ1 a.right⁻¹ a.left⁻¹, a.right⁻¹⟩⟩
@[simp] theorem mul_left (a b : GroupCrossedProduct A) : (a * b).left = a.left * A.ρ1 a.right b.left * A.co a.right b.right := rfl
@[simp] theorem mul_right (a b : GroupCrossedProduct A) : (a * b).right = a.right * b.right := rfl
@[simp] theorem one_left : (1 : GroupCrossedProduct A).left = 1 := rfl
@[simp] theorem one_right : (1 : GroupCrossedProduct A).right = 1 := rfl
@[simp] theorem inv_left (a : GroupCrossedProduct A) : a⁻¹.left = (A.co a.right⁻¹ a.right)⁻¹ * A.ρ1 a.right⁻¹ a.left⁻¹ := rfl
@[simp] theorem inv_right (a : GroupCrossedProduct A) : a⁻¹.right = a.right⁻¹ := rfl
instance instGroup : Group (GroupCrossedProduct A) := Group.ofLeftAxioms
  (fun a b c => by
    refine GroupCrossedProduct.ext ?_ (mul_assoc _ _ _)
    simp only [mul_left, mul_right, map_mul, A.ρ_mul, mul_assoc, A.co_co, inv_mul_cancel_left])
  (fun a => GroupCrossedProduct.ext (by simp) (by simp))
  (fun a => GroupCrossedProduct.ext (by simp [mul_assoc]) (by simp))
def inl : X.F →* GroupCrossedProduct A where
  toFun v := ⟨v, 1⟩
  map_one' := rfl
  map_mul' v w := GroupCrossedProduct.ext (by simp) (by simp)
def inr (s : A.G1) : GroupCrossedProduct A := ⟨1, s⟩
def rightHom : GroupCrossedProduct A →* A.G1 where
  toFun := GroupCrossedProduct.right
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem left_inl (v : X.F) : (inl v : GroupCrossedProduct A).left = v := rfl
@[simp] theorem right_inl (v : X.F) : (inl v : GroupCrossedProduct A).right = 1 := rfl
@[simp] theorem left_inr (s : A.G1) : (inr s : GroupCrossedProduct A).left = 1 := rfl
@[simp] theorem right_inr (s : A.G1) : (inr s : GroupCrossedProduct A).right = s := rfl
@[simp] theorem rightHom_eq (a : GroupCrossedProduct A) : rightHom a = a.right := rfl
theorem inl_injective : Function.Injective (inl : X.F → GroupCrossedProduct A) := fun _ _ h => congrArg GroupCrossedProduct.left h
@[simp] theorem inl_inj {v w : X.F} : (inl v : GroupCrossedProduct A) = inl w ↔ v = w := inl_injective.eq_iff
theorem inl_left_mul_inr_right (a : GroupCrossedProduct A) : inl a.left * inr a.right = a := GroupCrossedProduct.ext (by simp) (by simp)
theorem inr_one : (inr 1 : GroupCrossedProduct A) = 1 := rfl
theorem inr_mul_inr (s t : A.G1) : (inr s * inr t : GroupCrossedProduct A) = inl (A.co s t) * inr (s * t) :=
  GroupCrossedProduct.ext (by simp) (by simp)
theorem mul_inl (a : GroupCrossedProduct A) (v : X.F) : a * inl v = inl (a.left * A.ρ1 a.right v * a.left⁻¹) * a :=
  GroupCrossedProduct.ext (by simp) (by simp)
theorem conj_inl (a : GroupCrossedProduct A) (v : X.F) : a * inl v * a⁻¹ = inl (a.left * A.ρ1 a.right v * a.left⁻¹) := by
  rw [mul_inl, mul_inv_cancel_right]
theorem inl_aut (s : A.G1) (v : X.F) : (inl (A.ρ1 s v) : GroupCrossedProduct A) = inr s * inl v * (inr s)⁻¹ := by
  rw [conj_inl]; simp
theorem eq_inl (a : GroupCrossedProduct A) (h : a.right = 1) : a = inl a.left := GroupCrossedProduct.ext rfl h
instance instTopologicalSpace : TopologicalSpace (GroupCrossedProduct A) := TopologicalSpace.induced (fun a => (a.left, a.right)) inferInstance
theorem continuous_pair : Continuous fun a : GroupCrossedProduct A => (a.left, a.right) := continuous_induced_dom
theorem continuous_left : Continuous (GroupCrossedProduct.left : GroupCrossedProduct A → X.F) := continuous_pair.fst
theorem continuous_right : Continuous (GroupCrossedProduct.right : GroupCrossedProduct A → A.G1) := continuous_pair.snd
end GroupCrossedProduct
end CrossedProductTowers

end
end AbsoluteGrothendieck.CrossedProductExtension
