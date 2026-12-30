import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def IsFixedByLocalMaximalCompact (v : Pl k) (φ : G k n → ℂ) : Prop := ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g

def FxS (v : Pl k) : Submodule ℂ (G k n → ℂ) where
  carrier := {φ | IsFixedByLocalMaximalCompact v φ}
  add_mem' := fun ha hb x hx g => by simp only [Pi.add_apply, ha x hx g, hb x hx g]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ ha x hx g => by simp only [Pi.smul_apply, ha x hx g]

def RightTranslationMap (y : G k n) : (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) := LinearMap.funLeft ℂ ℂ fun g => g * y

theorem rightTranslationMap_apply (y : G k n) (φ : G k n → ℂ) (g : G k n) : RightTranslationMap y φ g = φ (g * y) := rfl

def hk (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) : (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) :=
  ∑ a ∈ (H k v n t).toFinset, RightTranslationMap (finitePlaceEmbedding v a.out)

theorem hk_eq (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (φ : G k n → ℂ) : hk H v t φ = hecke v t φ := by
  funext g
  unfold hk hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ (H k v n t), LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem on_mul {S : Finset (Pl k)} {y y' : G k n} (h : IsTrivialOffPlaces S y) (h' : IsTrivialOffPlaces S y') : IsTrivialOffPlaces S (y * y') :=
  ⟨by rw [map_mul, h.1, h'.1, one_mul], fun w hw => by rw [map_mul, h.2 w hw, h'.2 w hw, one_mul]⟩

theorem on_j (c : St_cmp) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v x : G k n) :=
  ⟨((c k n).jF v x).1, fun w hw => ((c k n).jF v x).2.2 w (by simpa using hw)⟩

theorem on_one (S : Finset (Pl k)) : IsTrivialOffPlaces S (1 : G k n) := ⟨map_one _, fun _ _ => map_one _⟩

theorem self_mem (S : Finset (Pl k)) (φ : G k n → ℂ) : φ ∈ spn S φ :=
  Submodule.subset_span ⟨1, on_one S, by funext g; rw [mul_one]⟩

theorem rightTranslationMap_mem_span {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (h : ψ ∈ spn S φ) {y : G k n} (hy : IsTrivialOffPlaces S y) : RightTranslationMap y ψ ∈ spn S φ := by
  have : spn S φ ≤ (spn S φ).comap (RightTranslationMap y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y', hy', rfl⟩
    exact Submodule.subset_span ⟨y * y', on_mul hy hy', by funext g; show φ (g * y * y') = _; rw [mul_assoc]⟩
  exact this h

theorem hk_mem (c : St_cmp) (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) {φ ψ : G k n → ℂ} (h : ψ ∈ spn {v} φ) :
    hk H v t ψ ∈ spn {v} φ := by
  unfold hk
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun a _ => rightTranslationMap_mem_span h (on_j c v _)

theorem lev_iff (K : AdelicBasicFacts) (levj : LocalZetaFunction.LevelIffLocalLevel) (v : Pl k) (φ : G k n → ℂ) : Lev {v} 1 φ ↔ IsFixedByLocalMaximalCompact v φ := by
  rw [levj k v n 1 φ]
  constructor
  · intro h x hx g
    refine h x ⟨hx, fun a b => ?_⟩ g
    have hi : ∀ a b, x.val a b ∈ v.adicCompletionIntegers k := fun a b => (((K.bas k).nrm v _).1).1 ((((K.cmp k n).ko v x).1 hx a b).1)
    have h1 : (x.val - 1) a b ∈ v.adicCompletionIntegers k := by
      rw [Matrix.sub_apply, Matrix.one_apply]
      refine sub_mem (hi a b) ?_
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [(((K.bas k).nrm v _).2.2 _).1, Units.val_one, map_one, map_one]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h1
  · intro h x hx g
    exact h x hx.1 g

end GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
