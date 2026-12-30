import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.ArchimedeanCharacters

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

variable {K : Type} [Field K] [NumberField K]

def G (x : K) : logSpace K := fun w => (mult w.val : ℝ) * Real.log (w.val x)

lemma G_unit (u : (𝓞 K)ˣ) : G ((u : 𝓞 K) : K) = logEmbedding K (Additive.ofMul u) := by
  funext w
  rfl

lemma G_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : G (x * y) = G x + G y := by
  funext w
  simp only [G, map_mul, Pi.add_apply]
  rw [Real.log_mul (pos_iff.2 hx).ne' (pos_iff.2 hy).ne']
  ring

lemma G_pow (x : K) (n : ℕ) : G (x ^ n) = (n : ℝ) • G x := by
  funext w
  simp only [G, map_pow, Real.log_pow, Pi.smul_apply, smul_eq_mul]
  ring

lemma G_inv (x : K) : G x⁻¹ = - G x := by
  funext w
  simp only [G, map_inv₀, Real.log_inv, Pi.neg_apply]
  ring

def aL (l : logSpace K →ₗ[ℝ] ℝ) : InfinitePlace K → ℝ := fun w =>
  if h : w = w₀ then 0 else l (fun j => if (⟨w, h⟩ : {w : InfinitePlace K // w ≠ w₀}) = j then 1 else 0)

lemma lam (l : logSpace K →ₗ[ℝ] ℝ) (x : K) :
    ∑ w : InfinitePlace K, aL l w * (mult w : ℝ) * Real.log (w x) = l (G x) := by
  rw [LinearMap.pi_apply_eq_sum_univ l (G x),
    Fintype.sum_eq_add_sum_subtype_ne (fun w => aL l w * (mult w : ℝ) * Real.log (w x)) w₀]
  have h0 : aL l w₀ = 0 := by simp [aL]
  rw [h0, zero_mul, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [aL]
  rw [dif_neg w.2, smul_eq_mul]
  simp only [G, Subtype.coe_eta]
  ring

def B : Module.Basis (Fin (rank K)) ℝ (logSpace K) := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)

lemma B_apply (i : Fin (rank K)) : (B : Module.Basis _ ℝ (logSpace K)) i = G ((fundSystem K i : 𝓞 K) : K) := by
  rw [G_unit, logEmbedding_fundSystem, B, Module.Basis.ofZLatticeBasis_apply]

lemma B_int (u : (𝓞 K)ˣ) (i : Fin (rank K)) : ∃ z : ℤ, (B : Module.Basis _ ℝ (logSpace K)).repr (G ((u : 𝓞 K) : K)) i = z := by
  have hmem : logEmbedding K (Additive.ofMul u) ∈ unitLattice K := ⟨Additive.ofMul u, trivial, rfl⟩
  refine ⟨(basisUnitLattice K).repr ⟨_, hmem⟩ i, ?_⟩
  rw [G_unit, B]
  exact Module.Basis.ofZLatticeBasis_repr_apply ℝ (unitLattice K) (basisUnitLattice K) ⟨_, hmem⟩ i

end GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter
