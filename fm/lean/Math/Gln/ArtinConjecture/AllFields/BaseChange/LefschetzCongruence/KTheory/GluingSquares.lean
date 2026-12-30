import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory
open Function Set

section
variable {A B C D P X Y ι : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

structure IsGlue (f : C(A, B)) (g : C(A, C)) (u : C(B, D)) (v : C(C, D)) : Prop where
  comm : ∀ a, u (f a) = v (g a)
  inj_f : Injective f
  inj_v : Injective v
  cover : ∀ d, d ∈ range u ∨ d ∈ range v
  mem : ∀ b c, u b = v c → b ∈ range f
  injOn : InjOn u (range f)ᶜ

def IsFreeOn [Fintype ι] (π : C(P, X)) (e : ι → K P) : Prop := Bijective fun x : ι → K X => ∑ i, pull π (x i) * e i

abbrev Fib (f : C(Y, X)) (π : C(P, X)) := {z : Y × P // f z.1 = π z.2}

def Fib.fst (f : C(Y, X)) (π : C(P, X)) : C(Fib f π, Y) := ⟨fun z => z.1.1, by fun_prop⟩
def Fib.snd (f : C(Y, X)) (π : C(P, X)) : C(Fib f π, P) := ⟨fun z => z.1.2, by fun_prop⟩

instance Fib.compactSpace [CompactSpace Y] [CompactSpace P] [T2Space X] (f : C(Y, X)) (π : C(P, X)) : CompactSpace (Fib f π) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact

variable (X) in
def NoOdd : Prop := Surjective (pull (.fst : C(X × Circle, X)))
end

structure Cohomology where
  H : ℤ → CompHaus.{0} → Type
  [group : ∀ i X, AddCommGroup (H i X)]
  map : ∀ i {X Y : CompHaus.{0}}, C(X, Y) → H i Y →+ H i X
  map_id : ∀ i {X : CompHaus.{0}} x, map i (.id X) x = x
  map_map : ∀ i {X Y Z : CompHaus.{0}} (f : C(X, Y)) (g : C(Y, Z)) x, map i f (map i g x) = map i (g.comp f) x
  homotopic : ∀ i {X Y : CompHaus.{0}} {f g : C(X, Y)}, f.Homotopic g → map i f = map i g
  empty : ∀ i (X : CompHaus.{0}) [IsEmpty X], Subsingleton (H i X)
  point : ∀ i (X : CompHaus.{0}) [Unique X], Module.Finite ℤ (H i X)
  δ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}, IsGlue f g u v →
    ∀ i, H i A →+ H (i + 1) D
  δ_natural : ∀ {A B C D A' B' C' D' : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v)
    {f' : C(A', B')} {g' : C(A', C')} {u' : C(B', D')} {v' : C(C', D')} (s' : IsGlue f' g' u' v')
    (a : C(A, A')) (b : C(B, B')) (c : C(C, C')) (d : C(D, D')), b.comp f = f'.comp a → d.comp u = u'.comp b → d.comp v = v'.comp c →
    ∀ i x, δ s i (map i a x) = map (i + 1) d (δ s' i x)
  exact₁ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v) i w,
    map (i + 1) u w = 0 ∧ map (i + 1) v w = 0 ↔ ∃ x, δ s i x = w
  exact₂ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}, IsGlue f g u v → ∀ i y z,
    map i f y = map i g z → ∃ w, map i u w = y ∧ map i v w = z
  exact₃ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v) i x,
    δ s i x = 0 ↔ ∃ y z, map i f y + map i g z = x
  zero : ∀ X : CompHaus.{0}, H 0 X ≃+ K X
  zero_natural : ∀ {X Y : CompHaus.{0}} (f : C(X, Y)) x, zero X (map 0 f x) = pull f (zero Y x)

attribute [instance] Cohomology.group

end ArtinAllFields.ComplexKTheory
