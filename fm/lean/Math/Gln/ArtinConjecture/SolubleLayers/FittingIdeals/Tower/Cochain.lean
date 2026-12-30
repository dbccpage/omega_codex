import Mathlib
namespace ArtinSoluble.R.LayerTower

variable {G M X : Type} [Group G] [AddCommGroup M] [DistribSMul G M]

def d1 (b : G → M) (x y : G) : M := x • b y - b (x * y) + b x

structure ActsOn (B : Subgroup G) (M : Type) [AddCommGroup M] [DistribSMul G M] : Prop where
  one : ∀ m : M, (1 : G) • m = m
  mul : ∀ x ∈ B, ∀ y ∈ B, ∀ m : M, (x * y) • m = x • y • m

theorem ActsOn.mono {B B' : Subgroup G} (h : ActsOn B M) (hB : B' ≤ B) : ActsOn B' M :=
  ⟨h.one, fun x hx y hy => h.mul x (hB hx) y (hB hy)⟩

def IsTwoCocycleOn₂ (B : Subgroup G) (c : G → G → M) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x • c y z - c (x * y) z + c x (y * z) - c x y = 0

def Inv1 {M : Type} (J : Set G) (B : Subgroup G) (b : G → M) : Prop :=
  ∀ t ∈ J, t ∈ B → ∀ x ∈ B, b (x * t) = b x

def Inv2 {M : Type} (J : Set G) (B : Subgroup G) (c : G → G → M) : Prop :=
  ∀ t ∈ J, t ∈ B → ∀ x ∈ B, ∀ y ∈ B, c (x * t) y = c x y ∧ c x (y * t) = c x y

def transp (c : G → G → M) (g : G) (m : M) (b : G → M) (x : G) : M :=
  g • b (g⁻¹ * x * g) + m - x • m + c x g - c g (g⁻¹ * x * g)

theorem factorSet₂_d1 {B : Subgroup G} (h : ActsOn B M) (b : G → M) : IsTwoCocycleOn₂ B (d1 b) := by
  intro x hx y hy z hz
  simp only [d1, smul_add, smul_sub, h.mul x hx y hy, mul_assoc]
  abel

theorem inv2_d1 {J : Set G} {B : Subgroup G} (hJ : ∀ t ∈ J, ∀ g ∈ B, g⁻¹ * t * g ∈ J)
    (h : ActsOn B M) {b : G → M} (hb : Inv1 J B b)
    (hM : ∀ t ∈ J, t ∈ B → ∀ y ∈ B, t • b y = b y) : Inv2 J B (d1 b) := by
  intro t ht htB x hx y hy
  have e : x * t * y = x * y * (y⁻¹ * t * y) := by group
  constructor
  · rw [d1, d1, h.mul x hx t htB, hM t ht htB y hy, hb t ht htB x hx, e,
      hb _ (hJ t ht y hy) (mul_mem (mul_mem (inv_mem hy) htB) hy) _ (mul_mem hx hy)]
  · rw [d1, d1, hb t ht htB y hy, ← mul_assoc, hb t ht htB _ (mul_mem hx hy)]

theorem d1_transp {B : Subgroup G} (h : ActsOn B M) {c : G → G → M} (hc : IsTwoCocycleOn₂ B c) {g x y : G}
    (hg : g ∈ B) (hx : x ∈ B) (hy : y ∈ B) (m : M) {b : G → M}
    (hb : d1 b (g⁻¹ * x * g) (g⁻¹ * y * g) = c (g⁻¹ * x * g) (g⁻¹ * y * g)) :
    d1 (transp c g m b) x y = c x y := by
  have hx' : g⁻¹ * x * g ∈ B := mul_mem (mul_mem (inv_mem hg) hx) hg
  have hy' : g⁻¹ * y * g ∈ B := mul_mem (mul_mem (inv_mem hg) hy) hg
  have e1 : ∀ x, g * (g⁻¹ * x * g) = x * g := fun x => by group
  have e2 : g⁻¹ * x * g * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g := by group
  have h1 := hc g hg _ hx' _ hy'
  have h2 := hc x hx g hg _ hy'
  have h3 := hc x hx y hy g hg
  rw [← hb] at h1
  simp only [d1, smul_add, smul_sub, ← h.mul g hg _ hx', e1, e2, h.mul x hx g hg] at h1 h2
  simp only [d1, transp, smul_add, smul_sub, h.mul x hx y hy]
  linear_combination (norm := abel) h1 - h2 + h3

variable [TopologicalSpace G] [TopologicalSpace M] [MulAction G X]

structure LocCond (𝒟 : X → Subgroup G) (Z : Set X) (B : Subgroup G) (A : AddSubgroup M)
    (c : G → G → M) (Λ : X → Set (G → M)) : Prop where
  exists_mem : ∀ v ∈ Z, ∃ b ∈ Λ v, Continuous b ∧ (∀ x ∈ 𝒟 v, b x ∈ A) ∧
    ∀ x ∈ 𝒟 v, ∀ y ∈ 𝒟 v, d1 b x y = c x y
  conj : ∀ v ∈ Z, ∀ b ∈ Λ v, ∀ g ∈ B, ∀ m ∈ A, ∀ b' : G → M,
    (∀ x ∈ 𝒟 (g • v), b' x = transp c g m b x) → b' ∈ Λ (g • v)

def BaseCase (p : ℕ) (𝒟 : X → Subgroup G) (Z : Set X) (J : Set G) (Ok : Subgroup G → Prop) : Prop :=
  ∀ B, Ok B → ∀ c : G → G → ZMod p, Continuous (Function.uncurry c) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, c y z - c (x * y) z + c x (y * z) - c x y = 0) → Inv2 J B c →
    ∀ Λ : X → Set (G → ZMod p),
    (∀ v ∈ Z, ∃ b ∈ Λ v, Continuous b ∧ ∀ x ∈ 𝒟 v, ∀ y ∈ 𝒟 v, b y - b (x * y) + b x = c x y) →
    (∀ v ∈ Z, ∀ b ∈ Λ v, ∀ g ∈ B, ∀ b' : G → ZMod p,
      (∀ x ∈ 𝒟 (g • v), b' x = b (g⁻¹ * x * g) + c x g - c g (g⁻¹ * x * g)) → b' ∈ Λ (g • v)) →
    ∃ B', Ok B' ∧ B' ≤ B ∧ ∃ b : G → ZMod p, Continuous b ∧
      (∀ x ∈ B', ∀ y ∈ B', b y - b (x * y) + b x = c x y) ∧ Inv1 J B' b ∧ ∀ v ∈ Z, b ∈ Λ v

end ArtinSoluble.R.LayerTower
