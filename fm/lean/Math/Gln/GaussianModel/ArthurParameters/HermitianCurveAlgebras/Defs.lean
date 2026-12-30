import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Cohomology

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module

noncomputable section

variable {k : Type} [Field k] {r : ℕ}

variable (k r) in
abbrev base : Variety k := space k (Fin (r + 1))

variable (𝔅 : (base k r).Alg)

def coord (i : Fin (r + 1)) : 𝔅.B := algebraMap (base k r).A 𝔅.B (MvPolynomial.X i)

structure Bundle where
  ι : Type
  [fintype : Fintype ι]
  (twist c : ℕ)
  e : Fin (r + 1) → Matrix ι ι 𝔅.B
  mem (i a b) : e i a b ∈ 𝔅.deg (c : ℤ)
  mul (i j) : e i * e j = coord 𝔅 i ^ c • e j

attribute [instance] Bundle.fintype

variable {𝔅}

def column {B F ι κ : Type} [Ring B] [AddCommGroup F] [Module B F] [Fintype ι] (f : Matrix κ ι B) (x : ι → F) (a : κ) : F := ∑ b, f a b • x b

namespace Bundle

def sections (W : Bundle 𝔅) (F : Type) [AddCommGroup F] [Module 𝔅.B F] : Set (W.ι → F) := {x | ∀ i, column (W.e i) x = coord 𝔅 i ^ W.c • x}

def IsExt (U V W : Bundle 𝔅) : Prop := ∃ (f : Matrix V.ι U.ι 𝔅.B) (g : Matrix W.ι V.ι 𝔅.B),
  (∀ a b, f a b ∈ 𝔅.deg (V.twist - U.twist : ℤ)) ∧ (∀ a b, g a b ∈ 𝔅.deg (W.twist - V.twist : ℤ)) ∧
  ∀ (F : Type) [AddCommGroup F] [Module 𝔅.B F] (i), Bijective (coord 𝔅 i • · : F → F) →
    Set.BijOn (column f) (U.sections F) {x ∈ V.sections F | column g x = 0} ∧ column g '' V.sections F = W.sections F

def IsAdditive (ν : Bundle 𝔅 → ℝ) : Prop := ∀ U V W, IsExt U V W → ν V = ν U + ν W

end Bundle

structure IsBoundedBundleCombination (c : ℕ) (w : Bundle 𝔅 →₀ ℝ) : Prop where
  degrees : ∀ W ∈ w.support, W.twist ≤ c ∧ W.c ≤ c
  cost : (w.sum fun W a => |a| * Fintype.card W.ι) ≤ c

def IsRound {n : ℕ} (c : ℕ) (θ : Fin n → Bundle 𝔅 →₀ ℝ) : Prop := ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ∃ w, IsBoundedBundleCombination c w ∧
  ∀ ν, Bundle.IsAdditive ν → Finsupp.linearCombination ℝ ν w = ∑ i, v i * Finsupp.linearCombination ℝ ν (θ i)

variable (𝔅) in
structure Sheaf where
  mod : (base k r).Mod
  [action : Module 𝔅.B mod]
  [tower : IsScalarTower (base k r).A 𝔅.B mod]
  smul_mem {i j : ℤ} {x : 𝔅.B} {m : mod} : x ∈ 𝔅.deg i → m ∈ mod.deg j → x • m ∈ mod.deg (i + j)
  finite (j : ℤ) : Module.Finite k (mod.deg j)
  good (j : ℕ) : mod.Good (j : ℤ)

attribute [instance] Sheaf.action Sheaf.tower Sheaf.finite

structure Sheaf.Map (M N : Sheaf 𝔅) (i : ℤ) where
  hom : M.mod →ₗ[𝔅.B] N.mod
  mem {j : ℤ} {m : M.mod} : m ∈ M.mod.deg j → hom m ∈ N.mod.deg (j + i)

instance {M N : Sheaf 𝔅} {i} : CoeFun (M.Map N i) fun _ => M.mod → N.mod := ⟨fun f => f.hom⟩

structure BimoduleSheaf (𝔏 ℜ : (base k r).Alg) extends Sheaf 𝔏 where
  fg : Module.Finite (base k r).A mod
  right : ℜ.B →+* Module.End 𝔏.B mod
  right_algebraMap (a : (base k r).A) (m : mod) : right (algebraMap _ _ a) m = a • m
  right_mem {i j : ℤ} {x : ℜ.B} {m : mod} : x ∈ ℜ.deg i → m ∈ mod.deg j → right x m ∈ mod.deg (i + j)

variable {𝔏 ℜ : (base k r).Alg} (N : BimoduleSheaf 𝔏 ℜ)

def BimoduleSheaf.sections (V : Bundle 𝔏) (W : Bundle ℜ) (j : ℤ) : Submodule k (W.ι → V.ι → N.mod) := .span k
  {x | (∀ a b, x a b ∈ N.mod.deg (j + V.twist + W.twist : ℤ)) ∧ (∀ a, x a ∈ V.sections N.mod) ∧
    ∀ i a b, ∑ a', N.right (W.e i a a') (x a' b) = coord 𝔏 i ^ W.c • x a b}

structure Network (b l m : ℕ) (s : ℝ) where
  G : Type
  [fintype : Fintype G]
  [nonempty : Nonempty G]
  σ : Fin l → Equiv.Perm G
  (K M : Sheaf 𝔏)
  (U V J : G → Sheaf 𝔏)
  small (g) : ∀ F ∈ [U g, V g, J g], ∀ j ≤ b, finrank k (F.mod.deg (j : ℤ)) ≤ s / Fintype.card G
  ker : K.Map M 0
  quot : M.Map N.toSheaf 0
  quot_ker (x) : quot (ker x) = 0
  short : ∀ j ≤ b, Set.BijOn ker (K.mod.deg (j : ℤ)) {x ∈ M.mod.deg (j : ℤ) | quot x = 0} ∧ Set.SurjOn quot (M.mod.deg (j : ℤ)) (N.mod.deg (j : ℤ))
  res (g) : M.Map (U g) 0
  glue (a g) : (U (σ a g)).Map (V g) 0
  glue_res (x g) : ∑ a, glue a g (res _ x) = 0
  exact : ∀ j ≤ b, Set.BijOn (fun x g => res g x) (M.mod.deg (j : ℤ)) {u | ∀ g, u g ∈ (U g).mod.deg (j : ℤ) ∧ ∑ a, glue a g (u _) = 0}
  jet (j : ℕ) (μ : Fin m) (g) : N.Map (J g) (-j)
  jet_quot (j : ℕ) (μ g) : ∃ f : (U g).Map (J g) (-j), ∀ x, jet j μ g (quot x) = f (res g x)
  detects (j n : ℕ) : n + j ≤ b → ∀ x ∈ N.mod.deg (n + j : ℤ), (∀ μ g, jet j μ g x = 0) → x = 0
  ρ : G → ℜ.B →ₐ[k] Matrix (Fin m) (Fin m) k
  ρ_coord (g) : ρ g (coord ℜ 0) = 1
  jet_right {i : ℕ} {y : ℜ.B} (j μ g x) : y ∈ ℜ.deg (i : ℤ) → jet (i + j) μ g (N.right y x) = ∑ ν, ρ g y μ ν • jet j ν g x

attribute [instance] Network.fintype Network.nonempty

structure Ball (𝔏 ℜ : (base k r).Alg) (c : ℕ) (l m : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) where
  N : BimoduleSheaf 𝔏 ℜ
  d : ℝ
  pos : 0 < d
  small (j : ℕ) : finrank k (N.mod.deg (j : ℤ)) ≤ s j * d
  network (b : ℕ) : Network N b (l b) (m b) (s b * d)
  θ : Fin n → Bundle ℜ →₀ ℝ
  round : IsRound c θ
  dual (u : EuclideanSpace ℝ (Fin n)) : ‖u‖ ≤ 1 → ∃ w : Bundle 𝔏 →₀ ℝ, IsBoundedBundleCombination c w ∧
    ∀ i, ∀ᶠ j : ℤ in Filter.atTop, (w.sum fun V a => (θ i).sum fun W a' => a * a' * finrank k (N.sections V W j)) = d * u i

variable (𝔅) in
structure Bounded (c : ℕ) : Prop where
  nonneg : ∀ j < (0 : ℤ), 𝔅.deg j = ⊥
  good : ∀ j ≥ (c : ℤ), 𝔅.mod.Good j

variable (k) in
def Exists : Prop := ∃ (r c : ℕ) (l m : ℕ → ℕ) (s : ℕ → ℝ), ∀ n, ∃ 𝔏 ℜ : (base k r).Alg, Bounded 𝔏 c ∧ Bounded ℜ c ∧ Nonempty (Ball 𝔏 ℜ c l m s n)

end

end ArthurParameters.Spectator
