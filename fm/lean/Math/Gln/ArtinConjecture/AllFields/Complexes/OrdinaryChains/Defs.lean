import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
noncomputable section
open scoped Classical
open Matrix Topology
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K) (S : Set (Pl K))

variable (K) in
abbrev Pos : Type := Pl K → Finset ℕ

def Side.pos (F : CoordSubspace K N) (a : GA K N) : Pos K := fun v => .map Fin.valEmbedding
  {i : Fin N | (∃ x, a.val.map (ev v) *ᵥ x ∈ X.loc F v ∧ x i ≠ 0 ∧ ∀ j > i, x j = 0) ↔ v ∉ X.P}

def Side.cnt (v : Pl K) (I : Finset ℕ) (i : ℕ) : ℕ := {j ∈ I | j < i ↔ v ∉ X.P}.card

def Side.Spec (I I' : Pos K) : Prop := ∀ v ∈ S, (I v).card = (I' v).card ∧ ∀ i, X.cnt v (I v) i ≤ X.cnt v (I' v) i

def Side.IsSupp (A : Set (Pos K)) : Prop := ∀ I ∈ A, ∀ I', X.Spec S I I' → I' ∈ A

def Side.HasType (I : Pos K) (T : Finset ℕ) : Prop := X.Spec S (fun _ => T) I

def IsStd (I : Pos K) (T : Finset ℕ) : Prop := ∀ v ∈ S, I v = T

@[ext] structure Types where
  all : Set (Finset ℕ)
  std : Set (Finset ℕ)

def Side.allow (𝓘 : Types) : Set (Pos K) := {I | (∃ T ∈ 𝓘.all, X.HasType S I T) ∧ ∀ T, IsStd S I T → T ∈ 𝓘.std}

def endType (n : ℕ) (b : Bool) : Finset ℕ := if b then .range n else {n}

def step (n : ℕ) (𝓘 : Types) (B : Set Bool) : Types :=
  ⟨{I | I ∩ .range n ∈ 𝓘.all ∪ {∅, .range n}}, {I | I ∩ .range n ∈ 𝓘.std} ∪ endType n '' B⟩

def fam (e : ℕ → Bool) : ℕ → Types
  | 0 | 1 => ⟨.univ, ∅⟩
  | n + 2 => step (n + 1) (fam e (n + 1)) {e (n + 1)}

def IsProper (n : ℕ) (𝓘 : Types) : Prop := ∅ ∉ 𝓘.std ∧ .range n ∉ 𝓘.std

def Side.lines (n : ℕ) : Set (Pos K) := {I | X.HasType X.P I {n}}

def Side.Allows (A : Set (Pos K)) (F : CoordSubspace K N) (a : GA K N) : Prop := F = ⊥ ∨ F = ⊤ ∨ X.pos F a ∈ A

def Side.alive (A : Set (Pos K)) (s : List (SubspaceFlagVertex K N)) : Set (GA K N) := {a | ∀ F, Shares s F → X.Allows A F a}

def coef (U : Subgroup (GA K N)) (π : Submodule R (GA K N → W)) : Submodule R (GA K N → W) where
  carrier := {f | (∀ x, (fun a => f (x * part S a)) ∈ π) ∧ (∀ u ∈ U, ∀ a, f (a * part Sᶜ u) = f a) ∧ (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) ∧
    ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → f a = 0}
  zero_mem' := ⟨fun _ => π.zero_mem, by simp, by simp, ∅, by simp⟩
  add_mem' := fun ⟨a, b, c, C, k, e⟩ ⟨a', b', c', C', k', e'⟩ => ⟨fun x => π.add_mem (a x) (a' x), fun u h _ => by simp [b u h, b' u h],
    (c.and c').mono fun _ h _ => by simp [h.1, h.2], _, k.union k', by simp +contextual [e, e']⟩
  smul_mem' := fun r _ ⟨a, b, c, C, k, e⟩ => ⟨fun x => π.smul_mem r (a x), fun u h _ => by simp [b u h],
    c.mono fun _ h _ => by simp [h], _, k, by simp +contextual [e]⟩

def typed (σ : Representation R (GA K N) W) : Submodule R (GA K N → W) where
  carrier := {f | ∀ a x, σ (part S x) (f (a * part S x)) = f a}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

def locOp (φ : (GA K N → W) → W') (f : GA K N → W) (x : GA K N) : W' := φ fun a => f (x * part S a)

def heckeT (v : Pl K) (i : ℕ) (f : GA K N → W) (a : GA K N) : W := if i ≤ N then
  let U := (cong 1 K N).map (part {v})
  ∑ᶠ x ∈ MulAction.orbit U ((diag fun j => if j.1 < i then (unif v)⁻¹ else 1 : GA K N) : GA K N ⧸ U), f (a * x.out) else 0

def heckeP (v : Pl K) (i : ℕ) (f : GA K N → W) : GA K N → W := ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : ℤ) • heckeT v i f

def Side.twist (χ : (Af K)ˣ → R) (f : GA K N → W) (a : GA K N) : W := χ (X.cls a) • f a

@[simps] def Side.sys (𝒮 : Submodule R (GA K N → W)) (A : Set (Pos K)) : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) :=
  ⟨(· • ·), fun γ f a => f ((X.emb γ)⁻¹ * a), fun _ => 𝒮, fun s => vanish R W (X.alive A s)⟩

@[simps!] def Side.rel (𝒮 : Submodule R (GA K N → W)) (A₀ A : Set (Pos K)) : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) :=
  { X.sys 𝒮 A with sub := fun s => 𝒮 ⊓ vanish R W (X.alive A₀ s) }

def Side.IsTri (b : GA K N) (t : Fin N → (Af K)ˣ) : Prop := ∀ i j, j ≤ i → b.val i j = (X.nat (diag t)).val i j

variable [Fact p.Prime] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

def Side.wt : (Fin N → (Af K)ˣ) →* Rˣ :=
  ∏ i, (δ i * eps p X.P R ^ i.1 * eps p X.Pᶜ R ^ i.rev.1)⁻¹.comp ((part S).comp (Pi.evalMonoidHom _ i))

variable (W) in
def Side.principalSeriesAt : Submodule R (GA K N → W) where
  carrier := {f | ∀ b t, X.IsTri b t → ∀ a, f (a * part S b) = (X.wt S δ t : R) • f a}
  zero_mem' := by simp
  add_mem' f g b t h a := by simp [f b t h, g b t h]
  smul_mem' r _ f b t h a := by simp only [Pi.smul_apply, f b t h, smul_comm r]

variable (W) in
abbrev Side.ps : Submodule R (GA K N → W) := coef S (cong p K N) (X.principalSeriesAt W S δ)

abbrev Side.ord (A : Set (Pos K)) (W : Type) [AddCommGroup W] [Module R W] := X.sys (X.ps W S δ) A

variable (p) in
structure IsChar : Prop where
  lev : IsLev p S
  nil : IsNilpotent (p : R)
  smooth : ∀ i, IsLocallyConstant (δ i ∘ part S)

end ArtinAllFields.Cx
