import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.HalfPeriodEigenfunctions
noncomputable section
open Matrix NumberField
namespace ArtinSoluble.Z.K.Model
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ : (n × X.Φ → ℂ) → ℂ}

open HalfPeriodEigenfunction in
theorem normal (hL : tors L = X.M n) (h : IsPol L H) (hθ : IsInt X.ι L (16 • H) θ) :
    θ ∈ AddSubmonoid.closure {f | ∃ a b, IsInt X.ι L (8 • H) a ∧ IsInt X.ι L (8 • H) b ∧ f = a * b} := by
  have h8 : IsPol (HalfPeriodEigenfunction.half L) (8 • H) := by simpa only [smul_smul, Nat.reduceMul] using (pol_half h).nsmul two_ne_zero
  replace h := h.nsmul (m := 8) (by simp)
  rw [show 16 • H = 2 • 8 • H from mul_smul 2 8 H] at hθ
  generalize 8 • H = K at *
  have h2 := h.nsmul two_ne_zero
  refine eigen_induction h2 (h8.nsmul two_ne_zero) ?_ hθ fun a ha h1 θ hθ eθ => ?_
  · have := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 X.odd)
    rw [map_inv₀, map_ofNat, norm_inv, ← map_ofNat (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', ← Nat.cast_two, this, inv_one]
  obtain ⟨y, hy⟩ := hL.le ha
  obtain ⟨⟨_, G, _, hG⟩, rfl, u⟩ := X.exists_unit_two (tors_half.trans hL) h8 {y}
  replace u : ‖X.ι (shift (2 • K) a G 0)‖ = 1 := by rw [← normalizedValue_eq_shift_zero, ← hy]; exact (u y (by simp)).2
  have iG := int_shift (ι := X.ι) h2 ha h1 ⟨theta_anti le_half hG.1, fun x hx => hG.le x (tors_half.ge hx)⟩
  have R := riemann_mem_theta h1 hθ.1.1 iG.1.1 eθ fun t ht => by rw [Th.shift_comm h2.pos.1, hG.1.2 t ht]
  generalize shift (2 • K) a G = F at u iG R
  have F0 : F 0 ≠ 0 := fun e => by simp [e] at u
  obtain ⟨r, x, b, hb, -, ex⟩ := X.exists_basis hL h
  rw [show θ = ∑ i, (fun v => normalisedValue K (riemannTheta₂ θ F · v) (x i)) * (F 0)⁻¹ • b i from funext fun z => ?_]
  · refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨_, _, ⟨Submodule.smul_mem _ (Complex.exp _) (R (x i)).2, fun v hv => ?_⟩,
      (hb i).2.smul (c := (F 0)⁻¹) (by simp [u]), rfl⟩
    have hx : x i ∈ tors L := (hb i).1.elim fun _ e => ⟨_, by simp, e⟩
    refine (congrArg (‖X.ι ·‖) (normalizedValue_rie_eq _ _)).trans_le ?_
    exact (complexPadicIntegers X.ι).mul_mem (hθ.le _ (half_mem_tors (add_mem_tors hx hv))) (iG.le _ (half_mem_tors (add_mem_tors hx (neg_mem_tors hv))))
  have := congrFun (ex _ (R z).1) z
  rw [riemannTheta₂, add_neg_cancel, smul_zero, show (2⁻¹ : ℂ) • (z + z) = z by module, ← eq_mul_inv_iff_mul_eq₀ F0] at this
  simp [this, Finset.sum_mul, mul_assoc, mul_comm (F 0)⁻¹]

end ArtinSoluble.Z.K.Model
