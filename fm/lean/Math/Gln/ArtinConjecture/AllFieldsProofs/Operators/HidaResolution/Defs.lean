import Gln.ArtinConjecture.AllFieldsProofs.Operators.HidaResolution.KoszulDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockConjugationInduction
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh

section
variable {N M : ℕ} {K : Type} [Field K] [NumberField K]

def uniformiserAtPlace (v : Pl K) : NumberField.RingOfIntegers K := Classical.epsilon fun π => π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2

def unif (v : Pl K) : (Af K)ˣ := Classical.epsilon fun x : (Af K)ˣ =>
  part {v} x = x ∧ ev v (x : Af K) = algebraMap K (v.adicCompletion K) (uniformiserAtPlace v : K)

variable (p : ℕ) [Fact p.Prime] (B : Blk N M K)

def vars : Finset (Pl K × Fin N) :=
  ((finite_wild p K).toFinset ×ˢ Finset.univ).filter fun x => ¬ B.Has x.1 x.2

noncomputable instance : LinearOrder (vars p B) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

variable {p}

def uniformiserDiagonal (x : Pl K × Fin N) : Fin N → (Af K)ˣ := fun i =>
  if x.1 ∈ B.V ∧ B.o x.1 + M ≤ x.2 then (if x.2 ≤ i then (unif x.1)⁻¹ else 1) else (if i ≤ x.2 then unif x.1 else 1)

def tor (x : Pl K × Fin N) : GA K N := diag (uniformiserDiagonal B x)

def torusMonomial (z : vars p B → ℤ) : GA K N := diag fun i => ∏ x : vars p B, uniformiserDiagonal B x.1 i ^ z x

variable (X : Side p K)

def parabolicTorusParameter (b : GA K N) : Fin N → (Af K)ˣ := Classical.epsilon fun t => B.IsTri X b 1 t

def IsIntegralUnitAboveP (p : ℕ) (t : Fin N → (Af K)ˣ) : Prop := ∀ i, ∀ v ∈ wild p K, Valued.v (ev v (t i : Af K)) = 1

def nAll : Subgroup (GA K N) := Subgroup.closure {b | part (wild p K) b = b ∧ B.IsTri X b 1 1}

def nInt : Subgroup (GA K N) := nAll B X ⊓ cong 1 K N

def conjugateSubgroupBy (t : GA K N) (H : Subgroup (GA K N)) : Subgroup (GA K N) := H.map (MulAut.conj t).toMonoidHom

end

variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (J : Subgroup (GA K M))

def eig (x : Pl K × Fin N) : Rˣ := X.wt (wild p K) δ (parabolicTorusParameter B X (tor B x))

def integralParabolicRelation : Set (GA K N × J × R) :=
  {b | ∃ t, B.IsTri X (part (wild p K) b.1) b.2.1 t ∧ IsIntegralUnitAboveP p t ∧ b.2.2 = ((X.wt (wild p K) δ t)⁻¹ * Par.nu R X B b.2.1).val}

def iwahoriRelation (n : ℕ) : Set (GA K N × J × R) :=
  {b | part (wild p K) b.1 ∈ cong 1 K N ∧ ∃ c ∈ cong (p ^ n) K N, ∃ t, B.IsTri X (part (wild p K) b.1 * part (wild p K) c) b.2.1 t ∧ IsIntegralUnitAboveP p t ∧
    b.2.2 = ((X.wt (wild p K) δ t)⁻¹ * Par.nu R X B b.2.1).val}

variable (W : Rep.{0} R J)

abbrev CompactIndFromParabolicZero : Rep.{0} R (GA K N) := (ind (integralParabolicRelation X δ B J)).obj W

abbrev CompactIndFromIwahori (n : ℕ) : Rep.{0} R (GA K N) := (ind (iwahoriRelation X δ B J n)).obj W

abbrev HidaResolutionTarget : Rep.{0} R (GA K N) := (par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj W)

def hecke (n : ℕ) (x : Pl K × Fin N) : CompactIndFromIwahori X δ B J W n ⟶ CompactIndFromIwahori X δ B J W n :=
  lin _ _ fun f => if h : (fun g => ∑ᶠ q : nInt B X ⧸ (conjugateSubgroupBy (tor B x) (nInt B X)).subgroupOf (nInt B X), f.1 (g * q.out * tor B x)) ∈
    indSub (iwahoriRelation X δ B J n) W then ⟨_, h⟩ else 0

def heckeE (n : ℕ) (x : vars p B) : CompactIndFromIwahori X δ B J W n ⟶ CompactIndFromIwahori X δ B J W n := hecke X δ B J W n x.1 - (eig X δ B x.1 : R) • 𝟙 _

def phi (n : ℕ) : CompactIndFromIwahori X δ B J W n ⟶ CompactIndFromParabolicZero X δ B J W :=
  lin _ _ fun f => if h : (fun g => ∑ᶠ q : nAll B X ⧸ (nInt B X).subgroupOf (nAll B X), f.1 (g * q.out)) ∈ indSub (integralParabolicRelation X δ B J) W then ⟨_, h⟩ else 0

def transZ (z : vars p B → ℤ) : CompactIndFromParabolicZero X δ B J W ⟶ CompactIndFromParabolicZero X δ B J W :=
  lin _ _ fun F => if h : (fun g => F.1 (g * torusMonomial B z)) ∈ indSub (integralParabolicRelation X δ B J) W then ⟨_, h⟩ else 0

def eigenvalueZpowProd (z : vars p B → ℤ) : Rˣ := ∏ x : vars p B, eig X δ B x.1 ^ z x

def levi : GA K M →* GA K N := Classical.epsilon fun ι : GA K M →* GA K N =>
  Continuous ι ∧ ∀ g, ι (part B.V g) = ι g ∧ B.IsTri X (ι g) (part B.V g) 1

def hidaAugmentation : CompactIndFromParabolicZero X δ B J W ⟶ HidaResolutionTarget X δ B J W :=
  lin _ _ fun F =>
    let inner : GA K N → GA K M → W := fun a y =>
      (Par.nu R X B y : R) • ∑ᶠ z : vars p B → ℤ, (((X.wt (wild p K) δ (parabolicTorusParameter B X (torusMonomial B z)))⁻¹ : Rˣ) : R) • F.1 (a * levi X B y * torusMonomial B z)
    let outer : GA K N → (compactInductionFunctor R B.V J).obj W := fun a =>
      if h : inner a ∈ indSub {b : GA K M × J × R | part B.V b.1 = b.2.1 ∧ b.2.2 = 1} W then ⟨_, h⟩ else 0
    if h : outer ∈ indSub (parRel X (wild p K) δ B) ((compactInductionFunctor R B.V J).obj W) then ⟨_, h⟩ else 0

def Lev (p : ℕ) {K R : Type} [Field K] [NumberField K] [CommRing R] {M : ℕ} (J : Subgroup (GA K M)) (W : Rep.{0} R J) (n : ℕ) : Prop := ∀ j : J, (j : GA K M) ∈ cong (p ^ n) K M → ∀ w, W.ρ j w = w

end ArtinAllFieldsProofs.BlockConjugationInduction
