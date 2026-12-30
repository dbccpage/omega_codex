import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

noncomputable section

open Filter

namespace ArtinSoluble

def Tends (A : Type) [CommRing A] {α X : Type} [AddCommGroup X] [Module A X] (l : Filter α) (f : α → X) (x : X) : Prop :=
  ∃ N : Submodule A X, N.FG ∧ ∀ n : ℕ, ∀ᶠ a in l, f a - x ∈ Ring.jacobson A ^ n • N

variable {G X I α m n : Type} [Group G] [AddCommGroup X]

namespace MatRep

variable (A : Type) {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing R] [Algebra A R] (ρ : MatRep G ι R)

def alg : MonoidAlgebra ℤ G →+* Matrix ι ι R := (MonoidAlgebra.lift ℤ (Matrix ι ι R) G ρ).toRingHom

def block (D : Matrix m n (MonoidAlgebra ℤ G)) : Matrix (m × ι) (n × ι) R := .of fun i j => ρ.alg (D i.1 j.1) i.2 j.2

def lim (l : Ultrafilter α) (x : α → MonoidAlgebra ℤ G) : Matrix ι ι R := Classical.epsilon (Tends A l fun a => ρ.alg (x a))

def limRow (l : Ultrafilter α) (u : α → n → MonoidAlgebra ℤ G) : Matrix ι (n × ι) R :=
  .of fun i j => ρ.lim A l (fun a => u a j.1) i j.2

def limMat (l : Ultrafilter α) (D : α → Matrix m n (MonoidAlgebra ℤ G)) : Matrix (m × ι) (n × ι) R :=
  .of fun i j => ρ.lim A l (fun a => D a i.1 j.1) i.2 j.2

end MatRep

namespace Net

def groupRingDot [Fintype n] (π : Representation ℤ G X) (u : n → MonoidAlgebra ℤ G) (x : n → X) : X :=
  ∑ j, π.asAlgebraHom (u j) (x j)

def ModelsOn [Fintype n] (π : Representation ℤ G X) (F : Set (I → X)) (D : Matrix m n (MonoidAlgebra ℤ G))
    (u : I → n → MonoidAlgebra ℤ G) : Prop :=
  Set.BijOn (fun x t => groupRingDot π (u t) x) {x | ∀ i, groupRingDot π (D i) x = 0} F

variable [TopologicalSpace G]

def QuotientIsVirtuallyProP (p : ℕ) (H : Subgroup G) : Prop :=
  ∃ N : OpenNormalSubgroup G, H ≤ N.toSubgroup ∧
    ∀ U : OpenNormalSubgroup G, H ≤ U.toSubgroup → ∀ g ∈ N, ∃ k : ℕ, g ^ p ^ k ∈ U

structure Stage (H : Subgroup G) where
  k : ℕ
  U : OpenNormalSubgroup G
  le : H ≤ U.toSubgroup

variable {H : Subgroup G}

structure Stage.Mod (p : ℕ) (s : Stage H) (π : Representation ℤ G X) : Prop where
  finite : Finite X
  torsion : ∀ x : X, p ^ s.k • x = 0
  trivial : ∀ g ∈ s.U, ∀ x, π g x = x

instance : Preorder (Stage H) where
  le s t := s.k ≤ t.k ∧ ∀ g ∈ t.U, g ∈ s.U
  le_refl _ := ⟨le_rfl, fun _ => id⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1, fun g h => a.2 g (b.2 g h)⟩

instance : Inhabited (Stage H) := ⟨⟨0, ⟨⊤, inferInstanceAs (⊤ : Subgroup G).Normal⟩, le_top⟩⟩

instance : IsDirectedOrder (Stage H) :=
  ⟨fun s t => ⟨⟨max s.k t.k, s.U ⊓ t.U, fun _ h => ⟨s.le h, t.le h⟩⟩, ⟨le_max_left _ _, fun _ h => h.1⟩,
    le_max_right _ _, fun _ h => h.2⟩⟩

variable (H) in
def stages : Ultrafilter (Stage H) := .of atTop

variable (G I) in
structure Eqns where
  eqs : Set (List (ℤ × G × I))
  paths : Set (G → I)

def Eqns.Sol (e : Eqns G I) (A : Type) [CommRing A] [Module A X] (act : G → X → X) (b : I → X) : Prop :=
  (∀ l ∈ e.eqs, (l.map fun q => q.1 • act q.2.1 (b q.2.2)).sum = 0) ∧ ∀ γ ∈ e.paths, IsCont A fun g => b (γ g)

def Eqns.cocycle (J : Set G) : Eqns G G where
  eqs := (⋃ (g) (g'), {[(1, 1, g), (1, g, g'), (-1, 1, g * g')]}) ∪ ⋃ g ∈ J, {[(1, 1, g)]}
  paths := {id}

def Eqns.symbol {Ω : Type} [MulAction G Ω] (J : Set G) (Z : Set Ω) : Eqns G (Ω × Ω) where
  eqs := (⋃ (z) (z') (_ : ¬ (z ∈ Z ∧ z' ∈ Z)), {[(1, 1, z, z')]}) ∪
    (⋃ (z ∈ Z) (z' ∈ Z) (z'' ∈ Z), {[(1, 1, z, z'), (1, 1, z', z''), (-1, 1, z, z'')]}) ∪
    (⋃ (g : G) (z : Ω) (z' : Ω), {[(1, 1, g • z, g • z'), (-1, g, z, z')]}) ∪ ⋃ (z ∈ Z) (g ∈ J), {[(1, 1, z, g • z)]}
  paths := ⋃ z ∈ Z, {fun g => (z, g • z)}

theorem forall_mem_iUnion {β : Type} {κ : Sort*} (s : κ → Set β) (P : β → Prop) :
    (∀ x ∈ ⋃ i, s i, P x) ↔ ∀ i, ∀ x ∈ s i, P x := Set.iUnion_subset_iff (t := {x | P x})

variable {A R : Type} [CommRing A] [CommRing R] [Module A X] [Module R X] {π : Representation R G X} {J : Set G}

theorem Eqns.sol_cocycle {h : G → X} : (Eqns.cocycle J).Sol A (fun g => π g) h ↔ IsContCocycle A π J h := by
  simp only [Sol, cocycle, Set.mem_union, or_imp, forall_and, forall_mem_iUnion, Set.mem_singleton_iff, forall_eq,
    List.map, List.sum_cons, List.sum_nil, map_one, Module.End.one_apply, one_smul, neg_smul, add_zero, ← add_assoc,
    add_neg_eq_zero]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨fun g g' => (a g g').symm, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨fun g g' => (a g g').symm, b⟩, c⟩⟩

theorem Eqns.sol_symbol {Ω : Type} [MulAction G Ω] {Z : Set Ω} {b : Ω × Ω → X} :
    (Eqns.symbol J Z).Sol A (fun g => π g) b ↔ IsSymbol A π J Z b := by
  simp only [Sol, symbol, Set.mem_union, or_imp, forall_and, forall_mem_iUnion, Set.mem_singleton_iff, forall_eq,
    List.map, List.sum_cons, List.sum_nil, map_one, Module.End.one_apply, one_smul, neg_smul, add_zero, ← add_assoc,
    add_neg_eq_zero]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

def Eqns.Bounded (e : Eqns G I) : Prop :=
  ∃ P ⊆ e.paths, P.Finite ∧ ∃ T : Set I, T.Finite ∧ ∀ (X : Type) [AddCommGroup X] (A : Type) [CommRing A] [Module A X]
    (π : Representation ℤ G X) (b : I → X), e.Sol A (fun g => π g) b → (∀ γ ∈ P, ∀ g, b (γ g) = 0) →
    (∀ t ∈ T, b t = 0) → b = 0

def Eqns.IsModel [Fintype n] (p : ℕ) (e : Eqns G I) (D : Stage H → Matrix m n (MonoidAlgebra ℤ G))
    (u : Stage H → I → n → MonoidAlgebra ℤ G) : Prop :=
  ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
    ModelsOn π {b | e.Sol ℤ (fun g => π g) b} (D s) (u s)

end Net

end ArtinSoluble
