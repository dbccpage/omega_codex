import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.DiagonalElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ext_cs (x : Fin m → ℝ) (j : Fin m) : ext x j.castSucc = x j := by
  unfold ext; rw [dif_pos (by simp)]; rfl
theorem ext_last (x : Fin m → ℝ) : ext x (Fin.last m) = 0 := by
  unfold ext; rw [dif_neg (by simp)]
theorem ext_abs (x : Fin m → ℝ) (A : ℝ) (A0 : 0 ≤ A) (h : ∀ j, |x j| ≤ A) (a : Fin (m + 1)) : |ext x a| ≤ A := by
  unfold ext; split_ifs
  · exact h _
  · simpa using A0

variable [AdeleTopologyProperties k] {S : Finset (Pl k)} {u₀ u₁ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ} {M : (Ad k)ˣ} {F : G k (m + 1) → ℂ}

theorem apply_rat_mul (h : TwoPlaceDecayHypotheses S u₀ u₁ δ ϖ₀ M F) (γ : GL (Fin (m + 1)) k) (g : G k (m + 1)) : F (rat γ * g) = F g :=
  h.inv _ _ fun a _ h => absurd a.2 (by omega)

theorem cuD (hc : St_cmp) (hcu : ConverseTheoremPreliminaries.SimpleTypeAutomorphicCuspidal) (h : TwoPlaceDecayHypotheses S u₀ u₁ δ ϖ₀ M F) (g : G k (m + 1)) (hg : Ofs S g) :
    IsCuspidalFunction₂ fun h' : G k m => F (uh h' * g) := by
  refine hcu k m u₀ δ ϖ₀ _ h.u0.2.1 h.u0.2.2 (h.mg.choose_spec.1.1.comp (continuous_adelicBlockEmbed.mul continuous_const)) ?_ ?_
  · intro γ h' _
    show F (uh (rat γ * h') * g) = F (uh h' * g)
    rw [map_mul, adelicBlockEmbed_rational, mul_assoc]; exact apply_rat_mul h _ _
  · intro u x h' hJ
    show F (uh (h' * finitePlaceEmbedding u₀ x) * g) = _ * F (uh h' * g)
    rw [map_mul, mul_assoc, ← commute_adelicBlockEmbed_localEmbed hc hg h.u0.1 x, ← mul_assoc]
    exact h.typ u x _ hJ

theorem van_blk (hm : ReductionTheory.St_mat) (hc : St_cmp) (hcu : ConverseTheoremPreliminaries.SimpleTypeAutomorphicCuspidal) (h : TwoPlaceDecayHypotheses S u₀ u₁ δ ϖ₀ M F) (g : G k (m + 1)) (hg : Ofs S g) (i : ℕ) (i0 : 0 < i)
    (im : i < m) (h₁ : G k m) : avg (fun x => F (V (posB m i) x * (uh h₁ * g))) = 0 := by
  rw [← (cuD hc hcu h g hg).2 i i0 im h₁]
  congr 1; funext x
  show _ = F (uh (uni x * h₁) * g)
  rw [← up_uni hm, map_mul, mul_assoc]

theorem van_row (h : TwoPlaceDecayHypotheses S u₀ u₁ δ ϖ₀ M F) (g : G k (m + 1)) (hg : ∃ h', gv u₁ g = up m.le_succ h') :
    avg (fun x => F (V (posR m) x * g)) = 0 := by
  rw [← h.mu g hg]
  unfold mU
  congr 1; funext x
  rw [row_eq]

end GeneralLinearForms.Proofs₂.EigenvectorDecay
