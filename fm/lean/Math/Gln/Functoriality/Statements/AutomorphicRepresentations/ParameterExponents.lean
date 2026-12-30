import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace ParameterExponents
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymmetricPowerDeduction.Loc (sup Unr)
theorem unr_zero (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (hu : Unr φ) (hs : ∀ z ∈ SymmetricPowerDeduction.Loc.sat φ, ‖z‖ = 1) :
    ∀ a ∈ sup φ, a.2 = 0 := by
  rw [AutomorphicRepresentationsGL.Lc.sup_unr hu]
  intro a ha
  have h1 := hs _ (Multiset.mem_map_of_mem _ ha)
  have h2 : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := WeilDeligneTheory.IsUnramifiedIrreducible.norm LocalCoefficients.wlf.weil x (hu a ha).2
  have hq : 1 < x.q := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have hq' : (1 : ℝ) < x.q := by exact_mod_cast hq
  have h3 : ((x.q : ℝ)) ^ (-a.2) = 1 := by
    have e : ‖((x.q : ℕ) : ℂ) ^ (-(a.2 : ℂ))‖ = (x.q : ℝ) ^ (-a.2) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
    rw [← e]
    change ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * ((x.q : ℕ) : ℂ) ^ (-(a.2 : ℂ))‖ = 1 at h1
    rwa [norm_mul, h2, one_mul] at h1
  rcases lt_trichotomy a.2 0 with h | h | h
  · have := Real.one_lt_rpow hq' (show 0 < -a.2 by linarith); linarith
  · exact h
  · have := Real.rpow_lt_one_of_one_lt_of_neg hq' (show -a.2 < 0 by linarith); linarith
section
variable {k : Fld} [NumberField k]
theorem cong_sup (v : AutomorphicTensorProduct.Pl k) (ρ : AutomorphicTensorProduct.CF k) (h : ∀ a ∈ sup (ρ.f.par (WeilDeligneTheory.ptV k v)), a.2 = 0) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v ρ) := fun a ha b hb => by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hb
  exact ⟨0, by simp [h c hc, h d hd]⟩
theorem cong_ess (v : AutomorphicTensorProduct.Pl k) (ρ : AutomorphicTensorProduct.CF k) (a) (t : ℝ) (h : ρ.f.par (WeilDeligneTheory.ptV k v) = {(a, t)}) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v ρ) := fun x hx y hy => by
  unfold CyclicBaseChange.exF at hx hy
  rw [h] at hx hy
  simp only [sup, Multiset.singleton_bind, Multiset.mem_map] at hx hy
  obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hy
  exact ⟨(j : ℤ) - i, by push_cast; ring⟩
theorem atEmbedding_cuspFamily {n : ℕ} (π : Cusp k (Fin n)) (t : k →+* ℂ) : AdmissibleField.In.atEm (famC π) t = π.parameterAtEmbedding t := by
  unfold AdmissibleField.In.atEm Cusp.parameterAtEmbedding
  split_ifs <;> rfl
theorem cong_inf (ρ : AutomorphicTensorProduct.CF k) (t : k →+* ℂ) (l : Fin ρ.rk → ℤ) (s : Fin ρ.rk → ℂ)
    (he : ρ.f.parameterAtEmbedding t = Finset.univ.val.map fun i => (l i, s i))
    (h : ∀ i j, ∃ d : ℤ, (s i + l i / 2 - (s j + l j / 2)).re = d) : CyclicBaseChange.Cong 1 (CyclicBaseChange.exI t ρ) := fun x hx y hy => by
  unfold CyclicBaseChange.exI at hx hy
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, he] at hx hy
  simp only [pz, Multiset.map_map, Multiset.mem_map, Function.comp] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  obtain ⟨d, hd⟩ := h i j
  exact ⟨d, by simpa using hd⟩
theorem int_inf (ρ : AutomorphicTensorProduct.CF k) (t : k →+* ℂ) (h : ∀ p ∈ ρ.f.parameterAtEmbedding t, p.2.re = 0) :
    ∀ e ∈ CyclicBaseChange.exI t ρ, ∃ m : ℤ, 2 * e = m := fun x hx => by
  unfold CyclicBaseChange.exI at hx
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq] at hx
  simp only [pz, Multiset.map_map, Multiset.mem_map, Function.comp] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨p.1, ?_⟩
  have := h p hp
  simp [this]
  ring
end
theorem real_comp {k : Fld} {K : Type} [Field K] (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    simpa using RingHom.congr_fun h (σ x)
  · intro h
    ext y
    simpa using RingHom.congr_fun h (σ.symm y)
end ParameterExponents
end AutomorphicRepComparison
end
