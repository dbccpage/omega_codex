import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Constants
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {K : Type} [CommRing K] (A : Subring K)
theorem exists_coeffs_of_mem_span_pair (e1 e2 x : K) (hx : x ∈ Submodule.span A ({e1, e2} : Set K)) :
    ∃ c1 ∈ A, ∃ c2 ∈ A, x = c1 * e1 + c2 * e2 := by
  obtain ⟨c1, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hx
  obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c1, c1.2, c2, c2.2, by simp [Subring.smul_def]⟩
theorem exists_coeffs_of_mem_span_four (e1 e2 e3 e4 x : K) (hx : x ∈ Submodule.span A ({e1, e2, e3, e4} : Set K)) :
    ∃ c : Fin 4 → K, (∀ i, c i ∈ A) ∧ x = c 0 * e1 + c 1 * e2 + c 2 * e3 + c 3 * e4 := by
  obtain ⟨c1, z1, hz1, rfl⟩ := Submodule.mem_span_insert.mp hx
  obtain ⟨c2, z2, hz2, rfl⟩ := Submodule.mem_span_insert.mp hz1
  obtain ⟨c3, z3, hz3, rfl⟩ := Submodule.mem_span_insert.mp hz2
  obtain ⟨c4, rfl⟩ := Submodule.mem_span_singleton.mp hz3
  refine ⟨![c1, c2, c3, c4], fun i => by fin_cases i <;> simp, by simp [Subring.smul_def]; ring⟩
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem isUnit_psi_x_sub_point (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) (Tr : Subring S.K) (hTr : IsClosed (Tr : Set S.K))
    (hcT : ∀ s, S.C.c s ∈ Tr) (hx : (T.p i).1 ∈ Tr)
    (hun : ∀ j, T.e j = 0 → Un Tr ((T.p i).1 - S.C.c (S'.C.co T.x j 0))) : IsUnit (W.ψ T.x - W.C.c (T.p i).1) := by
  have hSh := T.sh.1
  exact isUnit_sub_const_of_factorization W.C Tr hTr S.C.c (norm_cover_const_le S) hcT (W.ψ T.x) (S'.C.co T.x) (fun j n => W.ok.2 T.x j n)
    (fun j n => ((S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1) j n) (fun j => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j) T.e
    (fun j n hn => ((hSh.2.2.2.2.2 j).1 n).2.2.1 hn) (fun j hj => (hSh.2.2.2.2.2 j).2 hj) (T.p i).1 hx (T.on i).1.1 hun

theorem chord_module_inverse_family_derivation (h1 : L1) (h3 : L3) (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) (z : S.K) (hz : (T.p i).2 * z = 1)
    (hu : IsUnit (W.ψ T.x - W.C.c (T.p i).1)) : ∃ m n : Fin 2 → W.K, m 0 = 1 ∧ m 1 = T.g W i ∧ ∑ k, n k * m k = 1 ∧
      (∀ j k, n j * m k ∈ W.C.A) ∧ ∑ k, n k * CoeffDerivation₃ h1 S W (m k) =
        W.C.c (S.C.c 2⁻¹ * z * S.C.de (T.p i).2) + W.C.c (S.C.c 2⁻¹ * z * S.C.de (T.p i).1) * T.g W i := by
  have hSh := T.sh.1
  have hv := Ring.mul_inverse_cancel _ hu
  have hz' : W.C.c (T.p i).2 * W.C.c z = 1 := by rw [← map_mul, hz, map_one]
  have ht : (2 : W.K) * W.C.c (S.C.c 2⁻¹) = 1 := by
    rw [show (2 : W.K) = W.C.c (S.C.c 2) by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]
  have hY : W.ψ T.y ^ 2 = W.ψ T.x * (W.ψ T.x - 1) * (W.ψ T.x - W.C.c (S.C.c E.la.1)) := by
    have := congrArg W.ψ hSh.2.2.2.2.1
    simpa only [map_pow, map_mul, map_sub, map_one, psi_const₂] using this
  have hy : W.C.c (T.p i).2 ^ 2 = W.C.c (T.p i).1 * (W.C.c (T.p i).1 - 1) * (W.C.c (T.p i).1 - W.C.c (S.C.c E.la.1)) := by
    have := congrArg W.C.c (T.on i).2.2.1
    simpa only [map_pow, map_mul, map_sub, map_one] using this
  have hQ := point_module_inverse_family W.C.A (CoeffDerivation₃ h1 S W) (coeffDerivation_mul₃ h1 W) (W.ψ T.x) (W.ψ T.y) (W.C.c (T.p i).1) (W.C.c (T.p i).2)
    (Ring.inverse (W.ψ T.x - W.C.c (T.p i).1)) (W.C.c z) (W.C.c (S.C.c 2⁻¹)) (W.C.c (S.C.c E.la.1)) hv hz' ht hY hy
    (doubleSeries_psi_mem_A W _ hSh.1) (doubleSeries_psi_mem_A W _ hSh.2.1) (const_mem_doubleSeries_A h3 W _) (const_mem_doubleSeries_A h3 W _) (const_mem_doubleSeries_A h3 W _)
    (const_mem_doubleSeries_A h3 W _) (const_mem_doubleSeries_A h3 W _)
  refine ⟨_, _, rfl, rfl, hQ.1, hQ.2.1, ?_⟩
  rw [hQ.2.2 (coeffDerivation_psi h1 W _) (coeffDerivation_psi h1 W _), coeffDerivation_const, coeffDerivation_const, map_mul, map_mul, map_mul, map_mul]
  rfl
end
end PadicSections.G.LocalCurveModels
