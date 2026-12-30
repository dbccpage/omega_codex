import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.ConjugateHomomorphisms
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ThetaBound (PeriodFrame Rank IsAlgebraicMap)

section
variable {α β κ : Type}

theorem reduceMod_mul_eq_mul [Fintype β] (n : ℕ+) (x : Matrix α β ProfiniteIntegerRing) (y : Matrix β κ ProfiniteIntegerRing) : rd n (x * y) = rd n x * rd n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype)

theorem reduceMod_intCast_eq (n : ℕ+) (a : Matrix α β ℤ) : rd n (zc ProfiniteIntegerRing a) = zc (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype) _

theorem ext_of_reduceMod_mulVec [Fintype β] [DecidableEq β] {x y : Matrix α β ProfiniteIntegerRing} (h : ∀ n p, rd n x *ᵥ p = rd n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem cast_mulVec (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (zc R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem cast_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((zc ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic →+* ℂ}

def ad (P : Geo A) : AbelianVarietyPoints.Geo (av A) := Additive.ofMul P

theorem inj : Function.Injective (AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl : AbelianVarietyPoints.Geo (av A) →+ _) :=
  ThetaGeometricPoints.ptMap_injective (ThetaUniformization.UniformizationLemmas.cv (av A)) e rfl

variable {Φ : Fr A g} {Φ' : Fr B g'} {F : PeriodFrame (av A) e g} {F' : PeriodFrame (av B) e g'}
  {φ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B)} {a : Matrix (Rank g') (Rank g) ℤ}

theorem map_torsion_eq_torsion_mulVec (h : IsRationalRepresentationMatrix F F' φ a)
    (t : ∀ (n : ℕ+) (m : Rank g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : Rank g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : Rank g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (zc (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, cast_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (cast_mulVec (ZMod n) a m)).trans (t' n _))).symm)

theorem law (Φ : Fr A g) (s : Gal K) (n : ℕ+) (p) :
    gal s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (rd n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end AbelianUniformBounds.P.ConjugateHomomorphisms

open AbelianUniformBounds.P.ConjugateHomomorphisms Matrix Multiplicative in
theorem AbelianUniformBounds.P.normalityOfFrameSystems_holds₂ (_ : AbelianUniformBounds.CoherentResidueProperties) (lin : AbelianUniformBounds.ComplexLinearityOfHoms) : AbelianUniformBounds.NormalityOfFrameSystems := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (ThetaGeometricPoints.MorphismStabilizer.isAlg_conj p (gal s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, ext_of_reduceMod_mulVec fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := map_torsion_eq_torsion_mulVec r' t t' n (rd n (Φ.L.ρ s) *ᵥ q)
    rw [← law Φ s n q] at h1
    change gal s • φ ((gal s)⁻¹ • gal s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, map_torsion_eq_torsion_mulVec r t t', law] at h1
    have k := (Φ'.tors n).1 h1
    rw [reduceMod_mul_eq_mul, reduceMod_mul_eq_mul, reduceMod_intCast_eq, reduceMod_intCast_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
