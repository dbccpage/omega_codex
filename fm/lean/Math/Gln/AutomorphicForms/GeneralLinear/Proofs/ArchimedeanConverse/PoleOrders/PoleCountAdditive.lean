import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters

open NumberField IsDedekindDomain RamanujanSelberg Filter Complex

namespace GeneralLinearForms.Proofs₂.PoleCountAdditivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem eig {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  exact this.mono fun v hv => ⟨a v, h v hv⟩

theorem conj_eq [IsTotallyReal k] (τ : k →+* ℂ) : ComplexEmbedding.conjugate τ = τ :=
  ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))

theorem syP [IsTotallyReal k] {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (h : ArchimedeanParameterAssignment P) (f : Form k) (τ : k →+* ℂ) (hf : Eigen f) : IsSignSymmetricList (P f τ) := by
  have := (h.re f τ hf).2.2.1
  rwa [conj_eq] at this

theorem symmetric_realShift {a : Multiset (ℤ × ℂ)} (h : IsSignSymmetricList a) (y : ℝ) : IsSignSymmetricList (shR a y) := by
  unfold IsSignSymmetricList shR at *
  rw [Multiset.map_map]
  conv_rhs => rw [← h, Multiset.map_map]
  rfl

theorem symmetric_bind {ι : Type} (m : Multiset ι) (g : ι → Multiset (ℤ × ℂ)) (h : ∀ x ∈ m, IsSignSymmetricList (g x)) : IsSignSymmetricList (m.bind g) := by
  unfold IsSignSymmetricList at *
  rw [Multiset.map_bind]
  exact Multiset.bind_congr h

theorem poleCount_add (a b : Multiset (ℤ × ℂ)) (s : ℂ) : pc (a + b) s = pc a s + pc b s := by
  simp [pc, lR, Multiset.map_add, Multiset.filter_add]

end GeneralLinearForms.Proofs₂.PoleCountAdditivity
