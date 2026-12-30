import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.Generators
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def IsotrivialFrobeniusWithGenerators : Prop :=
  ∀ (p : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] [CharP k p], p.Prime → IsAlgClosed k →
    IsFunField k E → ¬ IsNonIsotrivial k E → ∃ (J : Finset E) (s : ConstantPreservingAut₃ k E) (N : ℕ),
      Subfield.closure (Set.range (algebraMap k E) ∪ (J : Set E)) = ⊤ ∧ 1 ≤ N ∧
      (∀ c : k, s.σ (algebraMap k E c) = algebraMap k E (c ^ p ^ N)) ∧ ∀ y ∈ J, s.σ y = y

def IsotrivialOfFrobeniusAutomorphism : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime →
    IsFunField k F → ∀ (J : Finset F) (τ : RingAut F) (N : ℕ),
      Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ → 1 ≤ N →
      (∀ c : k, τ (algebraMap k F c) = algebraMap k F (c ^ p ^ N)) → (∀ y ∈ J, τ y = y) →
      ¬ IsNonIsotrivial k F

def AutomorphismPowerCommutes : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Finite (E ≃ₐ[k] E) → ∀ σ : RingAut E,
    (∀ c : k, ∃ c' : k, σ (algebraMap k E c) = algebraMap k E c') →
    (∀ c : k, ∃ c' : k, σ.symm (algebraMap k E c) = algebraMap k E c') →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (γ : E ≃ₐ[k] E) (z : E), (σ ^ m) (γ z) = γ ((σ ^ m) z)

def CommutingGaloisDescent : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [IsGalois F E], IsAlgClosed k → IsFunField k F → IsFunField k E →
    ∀ (J : Finset E) (σ : RingAut E) (Q : ℕ), 0 < Q →
      Subfield.closure (Set.range (algebraMap k E) ∪ (J : Set E)) = ⊤ →
      (∀ c : k, σ (algebraMap k E c) = algebraMap k E (c ^ Q)) → (∀ y ∈ J, σ y = y) →
      (∀ (γ : E ≃ₐ[F] E) (z : E), σ (γ z) = γ (σ z)) →
      ∃ (J' : Finset F) (τ : RingAut F),
        Subfield.closure (Set.range (algebraMap k F) ∪ (J' : Set F)) = ⊤ ∧
        (∀ c : k, τ (algebraMap k F c) = algebraMap k F (c ^ Q)) ∧ ∀ y ∈ J', τ y = y

theorem nonIsotrivial_ascent_of_descent (hFs : IsotrivialFrobeniusWithGenerators) (hFc : IsotrivialOfFrobeniusAutomorphism) (hCm : AutomorphismPowerCommutes) (hAr : CommutingGaloisDescent) (hHw : FunctionFieldRiemannHurwitz)
    (hBase : PadicSections.V.CurveBasicProperties.{0}) (hAut : PadicSections.V.AutomorphismGroupFinite.{0}) : MoU := by
  intro p k F E _ _ _ _ _ _ _ _ _ hp hk hFF hFE g hg hg2 hMoF
  have := hk
  by_contra hME
  obtain ⟨J, s, N, hJ, hN, hsc, hsJ⟩ := hFs p k E hp hk hFE hME
  obtain ⟨g', hg'⟩ := (hBase k E hFE).1
  have hGE : NonHyperellipticDiagonalPair.GenEx := fun k F _ _ _ hk hF => by
    have := hk
    exact (hBase k F hF).1
  have h2' : (2 : ℤ) ≤ g' := GenusAscent.hGenUp hHw hGE k F E hk hFF hFE (IsScalarTower.toAlgHom k F E) g g'
    hg hg' (by exact_mod_cast hg2)
  have hfin := hAut k E hFE g' hg' (by exact_mod_cast h2')
  obtain ⟨m, hm, hcomm⟩ := hCm k E hfin s.σ s.keep s.keep_symm
  have hpow : ∀ (i : ℕ) (c : k), (s.σ ^ i) (algebraMap k E c) =
      algebraMap k E (c ^ (p ^ N) ^ i) := by
    intro i
    induction i with
    | zero => intro c; simp
    | succ i ih =>
      intro c
      rw [ringAut_pow_succ_apply₂, ih, hsc, ← pow_mul, pow_succ (p ^ N) i]
  have hpowJ : ∀ (i : ℕ), ∀ y ∈ J, (s.σ ^ i) y = y := by
    intro i
    induction i with
    | zero => intro y _; rfl
    | succ i ih =>
      intro y hy
      rw [ringAut_pow_succ_apply₂, ih y hy, hsJ y hy]
  obtain ⟨J', τ, hJ', hτc, hτJ⟩ := hAr k F E hk hFF hFE J (s.σ ^ m) ((p ^ N) ^ m)
    (pow_pos (pow_pos hp.pos N) m) hJ (hpow m) (hpowJ m)
    (fun γ z => hcomm (γ.restrictScalars k) z)
  refine hFc p k F hp hFF J' τ (N * m) hJ' (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_ hτJ hMoF
  intro c
  rw [hτc, ← pow_mul]

end PadicSections.G.Mv
