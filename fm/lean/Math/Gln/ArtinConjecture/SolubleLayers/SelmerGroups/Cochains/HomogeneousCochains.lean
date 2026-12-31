import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.DiscreteModules
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.CochainComplexes
noncomputable section
namespace ArtinSoluble.DiscreteCohomology

abbrev Fn (G M : Type) (k : ℕ) : Type := (Fin k → G) → M

section dF
variable {G G' M M' : Type} [AddCommGroup M] [AddCommGroup M'] {k : ℕ}

def dF : Fn G M k →+ Fn G M (k + 1) where
  toFun f x := ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • f fun j => x (i.succAbove j)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [Finset.sum_add_distrib]

theorem dF_apply (f : Fn G M k) (x) :
    dF f x = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • f fun j => x (i.succAbove j) := rfl

theorem dF_smul {R : Type} [Ring R] [Module R M] (r : R) (f : Fn G M k) : dF (r • f) = r • dF f := by
  ext x; simp only [dF_apply, Pi.smul_apply, Finset.smul_sum, smul_comm r]

theorem dF_natural {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (φ : F) (s : G' → G)
    (f : Fn G M k) : dF (fun x => φ (f fun i => s (x i))) = fun x => φ (dF f fun i => s (x i)) := by
  ext x; simp only [dF_apply, map_sum, map_zsmul]

theorem dF_map {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (φ : F) (f : Fn G M k) :
    dF (fun x => φ (f x)) = fun x => φ (dF f x) := dF_natural φ id f

theorem dF_nil (f : Fn G M 0) (x) : dF f x = f ![] := by
  simp only [dF_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero,
    pow_zero, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

theorem dF_cons (f : Fn G M (k + 1)) (a : G) (x : Fin (k + 1) → G) :
    dF f (Matrix.vecCons a x) = f x - dF (fun y => f (Matrix.vecCons a y)) x := by
  rw [dF_apply, Fin.sum_univ_succ, dF_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 3; ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp

@[simp] theorem dF_dF (f : Fn G M k) : dF (dF f) = 0 := by
  induction k with
  | zero => ext x; rw [← Matrix.cons_head_tail x, dF_cons]; simp only [dF_nil, sub_self, Pi.zero_apply]
  | succ k ih =>
    ext x; rw [← Matrix.cons_head_tail x, dF_cons]
    have : (fun y => dF f (Matrix.vecCons (Matrix.vecHead x) y)) =
        f - dF fun y => f (Matrix.vecCons (Matrix.vecHead x) y) := funext fun y => dF_cons f _ y
    rw [this, map_sub, ih]; simp
end dF

variable {G : Type} [Group G] {K K' : Subgroup G} {R R' : Type} [Ring R] [Ring R'] {M M' M₂ : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M₂] [Module R' M₂] {k : ℕ}

def Through {α : Type} (N : Subgroup G) (f : Fn G α k) : Prop :=
  ∀ x y : Fin k → G, (∀ i, y i * (x i)⁻¹ ∈ N) → f y = f x

namespace Through
variable {α β γ : Type} {N N' : Subgroup G}
theorem anti {f : Fn G α k} (h : Through N f) (l : N' ≤ N) : Through N' f :=
  fun x y e => h x y fun i => l (e i)
theorem of_le_bot (f : Fn G α k) (l : N ≤ ⊥) : Through N f :=
  fun _ _ e => congrArg f (funext fun i => mul_inv_eq_one.1 (l (e i)))
theorem comp₂ {f : Fn G α k} {g : Fn G β k} (h : Through N f) (h' : Through N g) (F : α → β → γ) :
    Through N fun x => F (f x) (g x) := fun x y e => by simp only [h x y e, h' x y e]
theorem comp {f : Fn G α k} (h : Through N f) (F : α → β) : Through N fun x => F (f x) :=
  fun x y e => congrArg F (h x y e)
theorem zero : Through N (0 : Fn G M k) := fun _ _ _ => rfl
theorem add {f g : Fn G M k} (h : Through N f) (h' : Through N g) : Through N (f + g) := h.comp₂ h' (· + ·)
theorem sub {f g : Fn G M k} (h : Through N f) (h' : Through N g) : Through N (f - g) := h.comp₂ h' (· - ·)
theorem smul {f : Fn G M k} (h : Through N f) (r : R) : Through N (r • f) := h.comp (r • ·)
theorem d {f : Fn G M k} (h : Through N f) : Through N (dF f) := fun x y e => by
  rw [dF_apply, dF_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _ _ fun _ => e _)
theorem conj {f : Fn G α k} (h : Through N f) (F : α → β) (g : G) (l : ∀ ν ∈ N', g⁻¹ * ν * g ∈ N) :
    Through N' fun x => F (f fun i => g⁻¹ * x i) :=
  fun x y e => congrArg F (h _ _ fun i => by simpa [mul_assoc] using l _ (e i))
end Through

def Compat (ρ : Representation R K M) (H : Subgroup G) (ρ' : Representation R' K' M₂) (H' : Subgroup G)
    (g : G) (φ : M → M₂) : Prop :=
  ∀ h' : K', (h' : G) ∈ H' → ∃ h : K, (h : G) ∈ H ∧ (h : G) = g⁻¹ * h' * g ∧ ∀ m, φ (ρ h m) = ρ' h' (φ m)

section
variable {ρ : Representation R K M} {H H' : Subgroup G}
theorem Compat.mem {ρ' : Representation R' K' M₂} {g φ} (c : Compat ρ H ρ' H' g φ) {ν : G}
    (hν : ν ∈ K' ⊓ H') : g⁻¹ * ν * g ∈ K ⊓ H := by
  obtain ⟨h, hh, e, -⟩ := c ⟨ν, hν.1⟩ hν.2
  rw [← e]; exact ⟨h.2, hh⟩
theorem EquivOn.compat {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) : Compat ρ H ρ' H 1 φ :=
  fun h hh => ⟨h, hh, by simp, e h hh⟩
theorem Compat.gal (ρ : Representation R K M) (g : K) (l : ∀ h ∈ H', (g : G)⁻¹ * h * g ∈ H) :
    Compat ρ H ρ H' g (ρ g) :=
  fun h hh => ⟨g⁻¹ * h * g, l _ hh, rfl, by simp⟩
end

variable [TopologicalSpace G]

structure IsCochain (ρ : Representation R K M) (H N : Subgroup G) (f : Fn G M k) : Prop where
  smooth : ∃ U : OpenNormalSubgroup G, Through U.toSubgroup f
  equiv : ∀ g : K, (g : G) ∈ H → ∀ x : Fin k → G, (f fun i => g * x i) = ρ g (f x)
  through : Through (K ⊓ H ⊓ N) f
  nil : k = 0 → f = 0

namespace IsCochain
variable {ρ : Representation R K M} {H N H' N' : Subgroup G} {f f' : Fn G M k}
theorem zero : IsCochain ρ H N (0 : Fn G M k) := ⟨⟨default, .zero⟩, by simp, .zero, fun _ => rfl⟩
theorem add (h : IsCochain ρ H N f) (h' : IsCochain ρ H N f') : IsCochain ρ H N (f + f') := by
  obtain ⟨U, hU⟩ := h.smooth; obtain ⟨V, hV⟩ := h'.smooth
  exact ⟨⟨U ⊓ V, (hU.anti inf_le_left).add (hV.anti inf_le_right)⟩,
    fun g hg x => by simp [h.equiv g hg, h'.equiv g hg], h.through.add h'.through,
    fun e => by simp [h.nil e, h'.nil e]⟩
theorem smul (h : IsCochain ρ H N f) (r : R) : IsCochain ρ H N (r • f) :=
  ⟨h.smooth.imp fun _ hU => hU.smul r, fun g hg x => by simp [h.equiv g hg], h.through.smul r,
    fun e => by simp [h.nil e]⟩
theorem neg (h : IsCochain ρ H N f) : IsCochain ρ H N (-f) := by simpa using h.smul (-1)
theorem sub (h : IsCochain ρ H N f) (h' : IsCochain ρ H N f') : IsCochain ρ H N (f - f') :=
  sub_eq_add_neg f f' ▸ h.add h'.neg
theorem d (h : IsCochain ρ H N f) : IsCochain ρ H N (dF f) :=
  ⟨h.smooth.imp fun _ hU => hU.d, fun g hg x => by simp only [dF_apply, h.equiv g hg, map_sum, map_zsmul],
    h.through.d, by simp⟩
theorem anti' (h : IsCochain ρ H N f) (lH : K ⊓ H' ≤ H) (lN : K ⊓ H' ⊓ N' ≤ N) : IsCochain ρ H' N' f :=
  ⟨h.smooth, fun g hg => h.equiv g (lH ⟨g.2, hg⟩), h.through.anti fun _ e => ⟨⟨e.1.1, lH e.1⟩, lN e⟩, h.nil⟩
theorem anti (h : IsCochain ρ H N f) (lH : H' ≤ H) (lN : N' ≤ N) : IsCochain ρ H' N' f :=
  h.anti' (inf_le_right.trans lH) (inf_le_right.trans lN)
theorem conj (h : IsCochain ρ H N f) {ρ' : Representation R' K' M₂} {g : G} {φ : M → M₂}
    (c : Compat ρ H ρ' H' g φ) (z : φ 0 = 0) (lN : ∀ ν ∈ N', g⁻¹ * ν * g ∈ N) :
    IsCochain ρ' H' N' fun x => φ (f fun i => g⁻¹ * x i) := by
  refine ⟨h.smooth.imp fun U hU => hU.conj φ g fun ν hν => U.isNormal'.conj_mem' ν hν g, fun a ha x => ?_,
    h.through.conj φ g fun ν hν => ⟨c.mem hν.1, lN ν hν.2⟩, fun e => by rw [h.nil e]; exact funext fun _ => z⟩
  obtain ⟨b, hb, e, hφ⟩ := c a ha
  rw [← hφ, ← h.equiv b hb, e]; simp [mul_assoc]
theorem map (h : IsCochain ρ H N f) {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) :
    IsCochain ρ' H N fun x => φ (f x) := by
  simpa using h.conj (N' := N) e.compat (map_zero φ) (by simp)
end IsCochain

variable (ρ : Representation R K M) (H N : Subgroup G)

def cochains (k : ℕ) : Submodule R (Fn G M k) where
  carrier := {f | IsCochain ρ H N f}
  zero_mem' := IsCochain.zero
  add_mem' := IsCochain.add
  smul_mem' r _ h := IsCochain.smul h r

def cxD (n : ℕ) : cochains ρ H N (n + 1) →ₗ[R] cochains ρ H N (n + 1 + 1) where
  toFun f := ⟨dF f.1, IsCochain.d f.2⟩
  map_add' f g := Subtype.ext (map_add dF f.1 g.1)
  map_smul' r f := Subtype.ext (dF_smul r f.1)

@[simp] theorem cxD_val (n f) : (cxD ρ H N n f).1 = dF f.1 := rfl

abbrev cx : Cx R where
  X n := cochains ρ H N (n + 1)
  d := cxD ρ H N
  dd _ f := Subtype.ext (dF_dF f.1)

variable {H N} {H' N' : Subgroup G}

def cochainsRes (lH : H' ≤ H) (lN : N' ≤ N) : (cx ρ H N).Hom (cx ρ H' N') :=
  ⟨fun _ => Submodule.inclusion fun _ h => IsCochain.anti h lH lN, fun _ _ => rfl⟩

variable {ρ}

def cxMap {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (N : Subgroup G) :
    (cx ρ H N).Hom (cx ρ' H N) where
  f _ := { toFun := fun f => ⟨fun x => φ (f.1 x), IsCochain.map f.2 e⟩
           map_add' := by intros; ext; simp
           map_smul' := by intros; ext; simp }
  comm _ f := Subtype.ext (dF_map φ f.1)

def cochainsConjBy {ρ' : Representation R K' M'} {g : G} {φ : M →ₗ[R] M'} (c : Compat ρ H ρ' H' g φ)
    (lN : ∀ ν ∈ N', g⁻¹ * ν * g ∈ N) : (cx ρ H N).Hom (cx ρ' H' N') where
  f _ := { toFun := fun f => ⟨fun x => φ (f.1 fun i => g⁻¹ * x i), IsCochain.conj f.2 c (map_zero φ) lN⟩
           map_add' := by intros; ext; simp
           map_smul' := by intros; ext; simp }
  comm _ f := Subtype.ext (dF_natural φ (g⁻¹ * ·) f.1)

@[simp] theorem cochainsRes_val (lH : H' ≤ H) (lN : N' ≤ N) (n f) : ((cochainsRes ρ lH lN).f n f).1 = f.1 := rfl
@[simp] theorem cxMap_val {ρ' : Representation R K M'} {φ} (e : EquivOn ρ ρ' H φ) (n f x) :
    ((cxMap e N).f n f).1 x = φ (f.1 x) := rfl
@[simp] theorem cochainsConjBy_val {ρ' : Representation R K' M'} {g : G} {φ : M →ₗ[R] M'} (c : Compat ρ H ρ' H' g φ)
    (lN : ∀ ν ∈ N', g⁻¹ * ν * g ∈ N) (n f x) : ((cochainsConjBy c lN).f n f).1 x = φ (f.1 fun i => g⁻¹ * x i) := rfl

structure ModSES {M₁ : Type} [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R K M₁) (ρ : Representation R K M)
    (ρ' : Representation R K M') (H : Subgroup G) (i : M₁ →ₗ[R] M) (q : M →ₗ[R] M') : Prop where
  ei : EquivOn ρ₁ ρ H i
  eq : EquivOn ρ ρ' H q
  inj : Function.Injective i
  exact : Function.Exact i q
  surj : Function.Surjective q
  smooth : Smooth ρ

structure IsCoind (ρ : Representation R K M) (H : Subgroup G) (ρ' : Representation R K' M') (H' : Subgroup G)
    (π : M →ₗ[R] M') : Prop where
  compat : Compat ρ H ρ' H' 1 π
  inj : ∀ m, (∀ h : K, (h : G) ∈ H → π (ρ h m) = 0) → m = 0
  surj : ∀ F : G → M', (∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ∀ x, F (u * x) = F x) →
    (∀ l : K', (l : G) ∈ H' → ∀ x, F (l * x) = ρ' l (F x)) → ∃ m, ∀ h : K, (h : G) ∈ H → π (ρ h m) = F h

variable (K) in
def inhomogeneousOneCochain (f : Fn G M 2) (a : K) : M := f ![1, a]
variable (K) in
def inhomogeneousTwoCochain (f : Fn G M 3) (a b : K) : M := f ![1, a, a * b]

variable (ρ H N) in
def evalCohomologyZero : (cx ρ H N).H 0 →ₗ[R] M :=
  Cx.desc _ ⟨⟨fun f => f.1.1 ![1], fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun f h => by
    show f.1.1 _ = 0
    rw [(Cx.mem_B_zero _).1 h]; rfl
@[simp] theorem evalCohomologyZero_cls (f hf) : evalCohomologyZero ρ H N (Cx.cls _ f hf) = f.1 ![1] := rfl

end ArtinSoluble.DiscreteCohomology
