import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Defs

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function

structure Ops (G : Type) (V : Values) : Type 1 where
  space : Mod ℤ V
  op : G → Module.End V.R space.M

structure System (G : Type) : Type 1 where
  {ι κ : Type}
  [unknowns : Fintype ι]
  [equations : Fintype κ]
  a : ι → FreeRing G
  b : κ → ι → FreeRing G

attribute [instance] System.unknowns System.equations

variable {G G' A B ι : Type} {V V' : Values}

abbrev System.image (y : FreeRing G) : System G := ⟨fun _ : Unit => y, Empty.elim⟩

namespace Ops

variable (X Y : Ops G V)

abbrev M : Type := X.space.M
def act : FreeRing G →+* Module.End V.R X.M := FreeRing.lift X.op
abbrev comap (f : G' → G) : Ops G' V := ⟨X.space, fun g => X.op (f g)⟩
abbrev tuple : Orders.Tuple G := ⟨V, X.M, X.space.finite, X.act⟩

def row [Fintype ι] (a : ι → FreeRing G) : (ι → X.M) →ₗ[V.R] X.M := ∑ i, X.act (a i) ∘ₗ .proj i
def solved (f : System G) : Submodule V.R X.M := (⨅ k, (X.row (f.b k)).ker).map (X.row f.a)

def type (f : System G) : ℝ := X.space.dim (X.solved f)

def IsHom (S : Set G) (f : X.M →ₗ[V.R] Y.M) : Prop := ∀ g ∈ S, ∀ v, f (X.op g v) = Y.op g (f v)

end Ops

structure Stage (S : Set G) (B : Type) (X : ι → Ops G V) : Type 1 where
  values : Values
  obj : ι → Ops B values
  map (i j : ι) : ((X i).M →ₗ[V.R] (X j).M) → (obj i).M →ₗ[values.R] (obj j).M
  hom {i j f} : (X i).IsHom (X j) S f → (obj i).IsHom (obj j) .univ (map i j f)
  map_id (i) : map i i 1 = 1
  map_comp {i j k f g} : (X i).IsHom (X j) S f → (X j).IsHom (X k) S g → map i k (g ∘ₗ f) = map j k g ∘ₗ map i j f
  map_add {i j f g} : (X i).IsHom (X j) S f → (X i).IsHom (X j) S g → map i j (f + g) = map i j f + map i j g
  exact {i j k f g} : (X i).IsHom (X j) S f → (X j).IsHom (X k) S g → Exact f g → Surjective g → Exact (map i j f) (map j k g)
  onto {i j f} : (X i).IsHom (X j) S f → Surjective f → Surjective (map i j f)

abbrev Stage.word {S : Set G} {X : ι → Ops G V} (s : Stage S B X) (i : ι) (ω : G' → Module.End V.R (X i).M) (tag : G' → FreeRing B) : Ops G' s.values :=
  ⟨(s.obj i).space, fun g => s.map i i (ω g) * (s.obj i).act (tag g)⟩

def Ops.Commutes (X : Ops G V) (arr : A → G) (tag : G → FreeRing B) : Prop := ∀ g, tag g ≠ 0 → ∀ a, Commute (X.op g) (X.op (arr a))

variable (A B) in
structure Rule : Type 1 where
  IsLift ⦃V : Values⦄ ⦃ι : Type⦄ ⦃X : ι → Ops A V⦄ : Stage .univ B X → Prop
  C : NNReal
  nonempty {V : Values} {ι : Type} (X : ι → Ops A V) : ∃ s : Stage .univ B X, IsLift s
  len_le {V : Values} {ι : Type} {X : ι → Ops A V} {s : Stage .univ B X} : IsLift s → ∀ i, (s.obj i).space.len ≤ C * (X i).space.len
  unique {V V' : Values} {ι ι' : Type} {X : ι → Ops A V} {X' : ι' → Ops A V'} {s : Stage .univ B X} {s' : Stage .univ B X'} : IsLift s → IsLift s' →
    ∀ {G : Type} (arr : A → G) (tag : G → FreeRing B) {i i'} (ω ω') {r : ℝ}, ω ∘ arr = (X i).op → ω' ∘ arr = (X' i').op →
      Ops.Commutes ⟨_, ω⟩ arr tag → Ops.Commutes ⟨_, ω'⟩ arr tag → 0 < r →
      Ops.type ⟨_, ω⟩ = r • Ops.type ⟨_, ω'⟩ → (s.word i ω tag).type = r • (s'.word i' ω' tag).type

variable (A B G) in
structure Layout where
  arr : ℕ → A → G
  tag : ℕ → G → FreeRing B
  tag_arrow (m j a) : tag m (arr j a) = if j = m then 0 else 1

def Layout.Valid (L : Layout G A B) (X : Ops G V) : Prop := ∀ m, X.Commutes (L.arr m) (L.tag m)

namespace Rule

variable (R : Rule A B) (L : Layout G A B)

def stage (m : ℕ) (X : Ops G V) : Stage .univ B fun _ : Unit => X.comap (L.arr m) := (R.nonempty _).choose

def type : List ℕ → ∀ ⦃V⦄, Ops G V → System G → ℝ
  | [], _, X => X.type
  | m :: l, _, X => type l ((R.stage L m X).word () X.op (L.tag m))

def gauge (l : List ℕ) (y : FreeRing G) (X : Ops G V) : ℝ := R.type L l X (.image 1) - R.type L l X (.image y)

end Rule

end FormsAsCovers.Summit.Far.Words
