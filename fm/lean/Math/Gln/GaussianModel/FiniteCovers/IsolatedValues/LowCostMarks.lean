import Gln.GaussianModel.FiniteCovers.IsolatedValues.TranslateSpace
import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.FiniteCovers.Probes.Defs

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Rules Entropy Probes Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

structure Bounds (Q : ℝ) (w : ℕ) (h ξ ℓ : ℝ) : Prop where
  width : (w : ℝ) ∈ Icc (h * ℓ + 1) Q
  thick : h ∈ Icc Q⁻¹ Q
  length : ℓ ∈ Icc Q⁻¹ (1 / 2)
  pos : exp |ξ| ≤ Q

def IsBoundedMark (C : ℕ) (Q : ℝ) (m : Z → L.SubspaceFlag) : Prop :=
  ∀ ⦃w h ξ ℓ⦄, Bounds Q w h ξ ℓ → NearBoundedHeightFlag (Q ^ C) Q⁻¹ (cellFlag (P.K w) (strip h ξ ℓ) m)

def IsBoundedTestFunction (C : ℕ) (Q ξ : ℝ) (τ : Z → L.SubspaceFlag) : Prop := ∀ ⦃w : ℕ⦄ ⦃h ℓ : ℝ⦄, (w : ℝ) ∈ Icc 1 Q → h ∈ Ioc 0 (Q ^ C)⁻¹ → ℓ ∈ Icc Q⁻¹ (1 / 2) →
  ∃ τ', dist (cellFlag (P.K w) (strip h ξ ℓ) τ) τ' ≤ Q⁻¹ ∧
    ∀ t, Bdl (τ' t).1 ∧ ht (τ' t).1 ≤ comass (strip h ξ ℓ : Z → ℝ) * (1 - rk (τ' t) + ℓ + Q⁻¹)

structure Coef.IsRounding (F : Coef Z) (n : ℕ) (r : Z → Z) : Prop where
  stepwise : Stepwise r
  near {z} : F.a * |Z.pos z| ≤ n → F.Near n (r z) z

def Push.bits (u : Push) : ℝ := u.entropy / log 2

def LongBoundedAssumption (G : Gauss P.c.C) (F : Coef Z) : Prop := ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃Q : ℝ⦄ ⦃r : Z → Z⦄, 2 ≤ n → 2 ≤ Q → F.IsRounding n r →
  (∀ (M : Model G (Box F.D n)) ⦃k : ReadingData⦄, k.cap ∈ Ioc 0 (n : ℝ) → k.Tame n → k.IsLong n (Q ^ C) →
    IsBoundedMark P C Q fun z => (√k.bits)⁻¹ • M.flag (k.var (F.form (r z)))) ∧
  ∀ ⦃u : Push⦄ (M : Model G (Box F.D n × u.κ)) ⦃ξ : ℝ⦄, 0 < u.entropy → u.IsLong n (Q ^ C) → C * |ξ| ≤ n →
    IsBoundedTestFunction P C Q ξ fun z => (√u.bits)⁻¹ • M.neg (u.var (F.dir (r z)))

def LegsAreBounded : Prop := ∀ (G : Gauss P.c.C) (F : Coef Z), Disjoint G.sites P.sites → F.IsPolynomial P.ι → LongBoundedAssumption P G F

end FiniteCoverTheory.Isolation
