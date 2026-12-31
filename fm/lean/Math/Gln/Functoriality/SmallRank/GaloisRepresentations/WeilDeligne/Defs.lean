import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeilDeligneTheory

def LocalInertiaGroup (k : Fld) (P : Ideal Zb) : Subgroup G := Ine P ⊓ Gal k
def IsDeg (k : Fld) (P : Ideal Zb) (g : G) (n : ℤ) : Prop :=
  g ∈ Gal k ∧ ∃ a b : ℕ, n = (a : ℤ) - b ∧
    ∀ x : Zb, (g • x) ^ GaloisComparison.qq k P ^ b - x ^ GaloisComparison.qq k P ^ a ∈ P
def WW (k : Fld) (P : Ideal Zb) : Subgroup G := Subgroup.closure {φ | IsFrob k P φ}
def deg (k : Fld) (P : Ideal Zb) (g : G) : ℤ := Classical.epsilon (IsDeg k P g)
def Phi (k : Fld) (P : Ideal Zb) : G := (Classical.epsilon (IsFrob k P))⁻¹
def nrm (k : Fld) (P : Ideal Zb) (s : ℂ) (g : G) : ℂ := (GaloisComparison.qq k P : ℂ) ^ ((deg k P g : ℂ) * s)

abbrev Mat (n : ℕ) (E : Type) : Type := Matrix (Fin n) (Fin n) E
section reps
variable {E : Type} [Field E] {n : ℕ}
def subgroupExtendByZero₃ {A : Type} [Zero A] {H : Subgroup G} (f : H → A) : G → A :=
  fun g => if h : g ∈ H then f ⟨g, h⟩ else 0
def ch {H : Subgroup G} (ρ : H →* Mat n E) : G → E := subgroupExtendByZero₃ fun g => (ρ g).trace
def Smooth {k : Fld} {P : Ideal Zb} (ρ : WW k P →* Mat n E) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : WW k P, (g : G) ∈ LocalInertiaGroup k P → (g : G) ∈ Gal N → ρ g = 1
def Irred {H : Type} [Group H] (ρ : H →* Mat n E) : Prop := 0 < n ∧
  ∀ V : Submodule E (Fin n → E), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def Bdd {H : Type} [Group H] (ρ : H →* Mat n ℂ) : Prop := ∃ C : ℝ, ∀ g i j, ‖ρ g i j‖ ≤ C
def trOn (A : Mat n E) (U : Submodule E (Fin n → E)) : E :=
  if h : ∀ v ∈ U, A.mulVecLin v ∈ U then LinearMap.trace E U (A.mulVecLin.restrict h) else 0
def detOn (A : Mat n E) (U : Submodule E (Fin n → E)) : E :=
  if h : ∀ v ∈ U, A.mulVecLin v ∈ U then LinearMap.det (A.mulVecLin.restrict h) else 0
end reps

def IsCh (k : Fld) (P : Ideal Zb) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : WW k P →* Mat n ℂ, Smooth ρ ∧ θ = ch ρ
def IsIrr (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : WW k P →* Mat n ℂ), Smooth ρ ∧ Irred ρ ∧ Bdd ρ ∧ θ = ch ρ
def BoundedIrreducibleWeilCharacter (k : Fld) (P : Ideal Zb) : Type := {θ : G → ℂ // IsIrr k P θ}
def triv (H : Subgroup G) : G → ℂ := subgroupExtendByZero₃ fun _ : H => 1
theorem isIrr_triv (k : Fld) (P : Ideal Zb) : IsIrr k P (triv (WW k P)) := by
  refine ⟨1, 1, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, ⟨one_pos, fun V _ => ?_⟩, ⟨1, fun g i j => ?_⟩, ?_⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V
  · rw [Subsingleton.elim i j]; simp
  · funext g; simp [triv, ch, subgroupExtendByZero₃]
def trivialIrreducibleWeilCharacter (k : Fld) (P : Ideal Zb) : BoundedIrreducibleWeilCharacter k P := ⟨_, isIrr_triv k P⟩
def mk0 (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : BoundedIrreducibleWeilCharacter k P := if h : IsIrr k P θ then ⟨θ, h⟩ else trivialIrreducibleWeilCharacter k P
def boundedConstituents (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Multiset (BoundedIrreducibleWeilCharacter k P) :=
  Classical.epsilon fun M => (M.map fun a => a.1).sum = θ
def dec (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Multiset (BoundedIrreducibleWeilCharacter k P × ℝ) :=
  Classical.epsilon fun M => (M.map fun a => a.1.1 * nrm k P a.2).sum = θ
def restrictConjCharacter (H : Subgroup G) (s : G) (θ : G → ℂ) : G → ℂ := subgroupExtendByZero₃ fun g : H => θ (s⁻¹ * g * s)
def induceCharacter (H H' : Subgroup G) (θ : G → ℂ) : G → ℂ :=
  subgroupExtendByZero₃ fun g : H => ∑ᶠ x : H ⧸ H'.subgroupOf H, θ ((x.out⁻¹ * g * x.out : H) : G)
def IsUnramifiedIrreducible {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) : Prop := ∀ g ∈ LocalInertiaGroup k P, a.1 g = 1

structure WeilDeligneRep₂ (k : Fld) (P : Ideal Zb) (E : Type) [Field E] (n : ℕ) where
  ρ : WW k P →* Mat n E
  N : Mat n E
  smooth : Smooth ρ
  nil : IsNilpotent N
  rel : ∀ w, ρ w * N = (GaloisComparison.qq k P : E) ^ deg k P w • (N * ρ w)
namespace WeilDeligneRep₂
variable {k : Fld} {P : Ideal Zb} {E : Type} [Field E] {n : ℕ}
instance instNonempty : Nonempty (WeilDeligneRep₂ k P E n) :=
  ⟨⟨1, 0, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, IsNilpotent.zero, fun _ => by simp⟩⟩
def Iso (V V' : WeilDeligneRep₂ k P E n) : Prop :=
  ∃ X : GL (Fin n) E, X.val * V.N = V'.N * X.val ∧ ∀ w, X.val * V.ρ w = V'.ρ w * X.val
def IsFrobeniusSemisimple (V : WeilDeligneRep₂ k P E n) : Prop :=
  ∀ w : WW k P, (w : G) ∉ LocalInertiaGroup k P → Module.End.IsSemisimple (V.ρ w).mulVecLin
def IsFrobeniusSemisimplification (V V' : WeilDeligneRep₂ k P E n) : Prop := V'.N = V.N ∧ ∃ (F : WW k P) (u : GL (Fin n) E),
  IsFrob k P (F : G)⁻¹ ∧ IsNilpotent (u.val - 1) ∧ Commute u.val (V.ρ F) ∧
  Module.End.IsSemisimple (V'.ρ F).mulVecLin ∧ ∀ w, V'.ρ w = V.ρ w * (u ^ deg k P w).val
def map {E' : Type} [Field E'] (ι : E →+* E') (V : WeilDeligneRep₂ k P E n) : WeilDeligneRep₂ k P E' n where
  ρ := (RingHom.mapMatrix ι).toMonoidHom.comp V.ρ
  N := V.N.map ι
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by simp [h.2 g a b]⟩
  nil := V.nil.map (RingHom.mapMatrix ι)
  rel := fun w => by
    have := congrArg (RingHom.mapMatrix ι) (V.rel w)
    rw [map_mul] at this
    refine this.trans ?_
    ext i j; simp [Matrix.mul_apply]
def K (V : WeilDeligneRep₂ k P E n) (j : ℕ) : Submodule E (Fin n → E) :=
  LinearMap.ker V.N.mulVecLin ⊓ LinearMap.range (V.N ^ j).mulVecLin
def prim (V : WeilDeligneRep₂ k P E n) (j : ℕ) : G → E :=
  subgroupExtendByZero₃ fun w : WW k P => trOn (V.ρ w) (V.K j) - trOn (V.ρ w) (V.K (j + 1))
def par (V : WeilDeligneRep₂ k P ℂ n) : Multiset ((BoundedIrreducibleWeilCharacter k P × ℕ) × ℝ) :=
  ∑ j ∈ Finset.range n, (dec k P (V.prim j)).map fun c => ((c.1, j), c.2 - (j : ℝ) / 2)
def inv (V : WeilDeligneRep₂ k P E n) : Submodule E (Fin n → E) :=
  ⨅ σ : WW k P, ⨅ _ : (σ : G) ∈ LocalInertiaGroup k P, LinearMap.ker (V.ρ σ - 1).mulVecLin
def invN (V : WeilDeligneRep₂ k P E n) : Submodule E (Fin n → E) := V.inv ⊓ LinearMap.ker V.N.mulVecLin
def Fr (V : WeilDeligneRep₂ k P E n) : Mat n E := subgroupExtendByZero₃ (fun w => V.ρ w) (Phi k P)
def InverseLFactor₂ (V : WeilDeligneRep₂ k P ℂ n) (s : ℂ) : ℂ := detOn (1 - (GaloisComparison.qq k P : ℂ) ^ (-s) • V.Fr) V.invN
def IsSpecialUnramifiedTwist (V : WeilDeligneRep₂ k P E n) : Prop := ∃ (α : Eˣ) (X : GL (Fin n) E),
  X.val * V.N * X⁻¹.val = Matrix.of (fun i j : Fin n => if j.val = i.val + 1 then (1 : E) else 0) ∧
  ∀ w, X.val * V.ρ w * X⁻¹.val = Matrix.diagonal fun j : Fin n =>
    ((α ^ (-deg k P w) : Eˣ) : E) * (GaloisComparison.qq k P : E) ^ (-(deg k P w * j.val))
end WeilDeligneRep₂

section ladic
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def IsTameInertiaHom (k : Fld) (P : Ideal Zb) (t : G → Ql l) : Prop :=
  (∀ a ∈ LocalInertiaGroup k P, ∀ b ∈ LocalInertiaGroup k P, t (a * b) = t a + t b) ∧ ContinuousOn t (LocalInertiaGroup k P) ∧ ∃ a ∈ LocalInertiaGroup k P, t a ≠ 0
def IsAttachedWeilDeligne (k : Fld) (P : Ideal Zb) (r : G → Mat n (Ql l)) (V : WeilDeligneRep₂ k P (Ql l) n) : Prop :=
  ∃ (F : G) (t : G → Ql l), IsFrob k P F⁻¹ ∧ IsTameInertiaHom k P t ∧ ∀ (a : ℤ), ∀ σ ∈ LocalInertiaGroup k P, ∀ w : WW k P,
    (w : G) = F ^ a * σ → r w = V.ρ w * IsNilpotent.exp (t σ • V.N)
def wd (k : Fld) (P : Ideal Zb) (r : G → Mat n (Ql l)) : WeilDeligneRep₂ k P (Ql l) n :=
  Classical.epsilon (IsAttachedWeilDeligne k P r)
def sp {m : ℕ} (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) : Prop :=
  FiniteDimensional ℚ k ∧ P.IsMaximal ∧ IsRep (AutomorphyLiftingStatement.loc k P) ρ ∧ ∃ V V' : WeilDeligneRep₂ k P (Ql l) m,
    IsAttachedWeilDeligne k P (fun g => (gen ρ g).val) V ∧ V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist
end ladic
end WeilDeligneTheory
