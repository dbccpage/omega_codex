import Gln.GaussianModel.Ramanujan.Cycles.Basic

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [CommRing k] (X : Variety k) (S : Set X.Point) {B : Type*} [AddCommGroup B] [Module ℂ B]

inductive KGroup.Relation : (X.Mod →₀ ℂ) → Prop
  | junk {V : X.Mod} : ¬ X.Coherent V → Relation (.single V 1)
  | off {V : X.Mod} : Disjoint S (X.supp V) → Relation (.single V 1)
  | exact {U V W : X.Mod} (f : U ⟶ V) (g : V ⟶ W) : V.IsCoherentSupportedIn .univ → Injective f → Exact f g → Surjective g →
    Relation (.single V 1 - (.single U 1 + .single W 1))

def KGroup : Type 1 := (X.Mod →₀ ℂ) ⧸ Submodule.span ℂ {r | KGroup.Relation X S r}

namespace KGroup
instance instAddCommGroup : AddCommGroup (KGroup X S) := inferInstanceAs (AddCommGroup (_ ⧸ Submodule.span ℂ {r | Relation X S r}))
instance : Module ℂ (KGroup X S) := inferInstanceAs (Module ℂ (_ ⧸ Submodule.span ℂ {r | Relation X S r}))

variable {X}

def of (V : X.Mod) : KGroup X S := Submodule.Quotient.mk (.single V 1)

structure IsRule (l : X.Mod → B) : Prop where
  additive : IsAdditive .univ l
  off {V : X.Mod} : X.Coherent V → Disjoint S (X.supp V) → l V = 0

variable {S} {V : X.Mod} {l : X.Mod → B}

@[irreducible] def lift (l : X.Mod → B) : KGroup X S →ₗ[ℂ] B := Classical.epsilon fun φ => ∀ V : X.Mod, X.Coherent V → φ (of S V) = l V

def twist (g : X.G) : Module.End ℂ (KGroup X S) := lift fun V => of S (V.twist g)

theorem of_eq_zero (h : Disjoint S (X.supp V)) : of S V = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Relation.off h))

variable (S) in
theorem isAdditive_of : IsAdditive .univ (of S) where
  null {V} h := of_eq_zero (by simp [V.null_iff.1 h])
  exact f g o i e s := (Submodule.Quotient.eq _).2 (Submodule.subset_span (Relation.exact f g o i e s))

theorem mem_of_coherent {P : Submodule ℂ (KGroup X S)} (h : ∀ V : X.Mod, X.Coherent V → of S V ∈ P) (t : KGroup X S) : t ∈ P := by
  let q : (X.Mod →₀ ℂ) →ₗ[ℂ] KGroup X S := Submodule.mkQ _
  obtain ⟨a, rfl⟩ : ∃ a, q a = t := Submodule.mkQ_surjective _ t
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b p r => rw [map_add]; exact add_mem p r
  | single V c =>
    rw [← Finsupp.smul_single_one, map_smul]
    refine P.smul_mem _ ?_
    by_cases o : X.Coherent V
    · exact h V o
    · exact (show q _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Relation.junk o))) ▸ zero_mem P

theorem hom_ext {φ ψ : KGroup X S →ₗ[ℂ] B} (h : ∀ V : X.Mod, X.Coherent V → φ (of S V) = ψ (of S V)) : φ = ψ :=
  LinearMap.ext (mem_of_coherent (P := LinearMap.eqLocus φ ψ) h)

variable [IsNoetherianRing X.A]

theorem IsRule.lift_of (h : IsRule S l) (o : X.Coherent V) : lift l (of S V) = l V := by
  classical
  rw [lift]
  refine Classical.epsilon_spec (p := fun φ : KGroup X S →ₗ[ℂ] B => ∀ V : X.Mod, X.Coherent V → φ (of S V) = l V)
    ⟨Submodule.liftQ _ (Finsupp.linearCombination ℂ fun V : X.Mod => if X.Coherent V then l V else 0) (Submodule.span_le.2 ?_), fun V o =>
      (Finsupp.linearCombination_single ..).trans (by simp [o])⟩ V o
  rintro _ (n | d | ⟨f, g, o, i, e, s⟩)
  · simp [n]
  · simpa using fun o => h.off o d
  · simp [o.1, (o.of_injective f i).1, (o.of_surjective g s).1, h.additive.exact f g o i e s]

theorem mem_of_sheaf {P : Submodule ℂ (KGroup X S)} (h : ∀ (x : X.Point) g, of S (x.sheaf.twist g) ∈ P) : ∀ t, t ∈ P :=
  mem_of_coherent fun _ o => (isAdditive_of S).mem ⟨o, Set.subset_univ _⟩ P.toAddSubgroup fun x _ => h x

theorem twist_of (o : X.Coherent V) (g : X.G) : twist g (of S V) = of S (V.twist g) :=
  IsRule.lift_of ⟨(isAdditive_of S).twist g, fun {V} _ => of_eq_zero (V := V.twist g)⟩ o

@[simp] theorem twist_zero : (twist 0 : Module.End ℂ (KGroup X S)) = 1 :=
  hom_ext fun _ o => (twist_of o 0).trans ((isAdditive_of S).twist_zero ⟨o, Set.subset_univ _⟩)

theorem twist_add (g h : X.G) : (twist (g + h) : Module.End ℂ (KGroup X S)) = twist g * twist h := hom_ext fun V o => by
  rw [Module.End.mul_apply, twist_of o, twist_of o, twist_of (V := V.twist h) o, (isAdditive_of S).twist_twist ⟨o, Set.subset_univ _⟩]

theorem twist_twist (g h : X.G) (t : KGroup X S) : twist g (twist h t) = twist (g + h) t := by rw [twist_add]; rfl

theorem twist_comm (g h : X.G) (t : KGroup X S) : twist g (twist h t) = twist h (twist g t) := by rw [twist_twist, twist_twist, add_comm]

theorem twist_nsmul (n : ℕ) (g : X.G) : (twist (n • g) : Module.End ℂ (KGroup X S)) = twist g ^ n := by
  induction n <;> simp [succ_nsmul, twist_add, pow_succ, *]

end KGroup
end ArthurParameters.Cut
