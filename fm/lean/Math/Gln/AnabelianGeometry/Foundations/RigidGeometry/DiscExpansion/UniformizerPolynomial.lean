import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.NoNegativeCoefficients
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
theorem poly_low {κ' L' : Type} [Field κ'] [Field L'] [Algebra κ' L'] (W : HPlace κ' L') {t : L'} (ht : IsUnif W t) :
    ∀ (m : ℕ) (a : ℕ → κ') (q : L'), q ∈ W.1 →
      (W.1.valuation (∑ k ∈ Finset.range m, algebraMap κ' L' (a k) * t ^ k + t ^ m * q) ≤ W.1.valuation t ^ m ↔ ∀ k < m, a k = 0) := by
  have ht0 : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
  have htp : 0 < W.1.valuation t := zero_lt_iff.2 ht0
  have htV : t ∈ W.1 := (ValuationSubring.valuation_le_one_iff _ _).1 ht.1.le
  intro m
  induction m with
  | zero =>
    intro a q hq
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, one_mul]
    exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => (ValuationSubring.valuation_le_one_iff _ _).2 hq⟩
  | succ m ih =>
    intro a q hq
    have hR : ∑ k ∈ Finset.range m, algebraMap κ' L' (a (k + 1)) * t ^ k + t ^ m * q ∈ W.1 :=
      W.1.add_mem _ _ (W.1.sum_mem (fun k _ => W.1.mul_mem _ _ (W.2.1 _) (W.1.pow_mem htV _))) (W.1.mul_mem _ _ (W.1.pow_mem htV _) hq)
    have e : ∑ k ∈ Finset.range (m + 1), algebraMap κ' L' (a k) * t ^ k + t ^ (m + 1) * q =
        algebraMap κ' L' (a 0) + t * (∑ k ∈ Finset.range m, algebraMap κ' L' (a (k + 1)) * t ^ k + t ^ m * q) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, mul_add, Finset.mul_sum]
      have e1 : ∀ k ∈ Finset.range m, algebraMap κ' L' (a (k + 1)) * t ^ (k + 1) = t * (algebraMap κ' L' (a (k + 1)) * t ^ k) :=
        fun k _ => by ring
      rw [Finset.sum_congr rfl e1]
      ring
    rw [e]
    constructor
    · intro h
      have h0 : a 0 = 0 := by
        by_contra h0
        have h1 : W.1.valuation (algebraMap κ' L' (a 0)) = 1 := Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ W h0
        have h2 : W.1.valuation (t * (∑ k ∈ Finset.range m, algebraMap κ' L' (a (k + 1)) * t ^ k + t ^ m * q)) <
            W.1.valuation (algebraMap κ' L' (a 0)) := by
          rw [h1, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 hR)) ht.1
        rw [Valuation.map_add_eq_of_lt_left _ h2, h1] at h
        exact absurd (lt_of_le_of_lt h (pow_lt_one₀ zero_le ht.1 (Nat.succ_ne_zero m))) (lt_irrefl 1)
      rw [h0, map_zero, zero_add, map_mul, pow_succ', mul_le_mul_iff_right₀ htp] at h
      have h3 := (ih (fun k => a (k + 1)) q hq).1 h
      intro k hk
      rcases k with _ | k
      · exact h0
      · exact h3 k (by omega)
    · intro h
      have h0 : a 0 = 0 := h 0 (by omega)
      rw [h0, map_zero, zero_add, map_mul, pow_succ', mul_le_mul_iff_right₀ htp]
      exact (ih (fun k => a (k + 1)) q hq).2 (fun k hk => h (k + 1) (by omega))
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
theorem r_zero_iff (u : b.O) : b.r u = 0 ↔ ‖b.j u‖ < 1 := by
  refine ⟨fun h => ?_, fun h => r_small h⟩
  by_contra hge
  have h1 : ‖b.j (u : Ω)‖ = 1 := le_antisymm ((bO _).1 u.2) (not_lt.1 hge)
  have hu0 : (u : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
  have hi : (u : Ω)⁻¹ ∈ b.O := (bO _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
  have hU : IsUnit u := ⟨⟨u, ⟨(u : Ω)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hu0), Subtype.ext (inv_mul_cancel₀ hu0)⟩, rfl⟩
  exact (hU.map b.r).ne_zero h
theorem red_mul {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) : M.red i (x * y) = M.red i x * M.red i y := by
  simp only [GaussModel.red, dif_pos (mul_mem hx hy), dif_pos hx, dif_pos hy, ← map_mul]
  rfl
theorem red_add {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) : M.red i (x + y) = M.red i x + M.red i y := by
  simp only [GaussModel.red, dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy, ← map_add]
  rfl
theorem red_sub {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) : M.red i (x - y) = M.red i x - M.red i y := by
  simp only [GaussModel.red, dif_pos (sub_mem hx hy), dif_pos hx, dif_pos hy, ← map_sub]
  rfl
theorem red_pow {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (n : ℕ) : M.red i (x ^ n) = M.red i x ^ n := by
  simp only [GaussModel.red, dif_pos (pow_mem hx n), dif_pos hx, ← map_pow]
  rfl
theorem red_alg {i : Fin M.n} {z : Ω} (hz : z ∈ b.O) (h : algebraMap Ω F z ∈ M.V i) :
    M.red i (algebraMap Ω F z) = algebraMap κ (M.Fb i) (b.r ⟨z, hz⟩) := by
  rw [GaussModel.red, dif_pos h]
  exact (M.rd i).2.2.2 ⟨z, hz⟩ h
section H
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c)
include hH hc
theorem red_lin {z : Ω} (hz : ‖b.j z‖ < 1) : M.red wj.1 (tj - algebraMap Ω F z) = M.red wj.1 tj := by
  have hzO : z ∈ b.O := (bO z).2 hz.le
  rw [red_sub (tV hc) (algebraMap_mem_gaussValuationRing hc hzO), red_alg hzO (algebraMap_mem_gaussValuationRing hc hzO), r_small (z := ⟨z, hzO⟩) hz, map_zero, sub_zero]
theorem red_d : ∀ (m : ℕ) (z : Fin m → Ω), (∀ s, ‖b.j (z s)‖ < 1) →
    M.red wj.1 (∏ s, (tj - algebraMap Ω F (z s))) = M.red wj.1 tj ^ m
  | 0, z, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    rw [← map_one (algebraMap Ω F), red_alg b.O.one_mem (algebraMap_mem_gaussValuationRing hc b.O.one_mem)]
    have : (⟨1, b.O.one_mem⟩ : b.O) = 1 := rfl
    rw [this, map_one, map_one]
  | m + 1, z, hz => by
    rw [Fin.prod_univ_succ, red_mul (linearFactor_mem_and_inv_mem hH hc (hz 0)).1 (dV hH hc _ (fun s => hz s.succ)).1, red_lin hH hc (hz 0),
      red_d m (fun s => z s.succ) (fun s => hz s.succ), pow_succ']
end H
section T
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c)
include hH hc
theorem t_ne : tj ≠ 0 := by
  intro h0
  have h1 := Voc_unif_ne_zero wj.2 hH.un
  have h2 : M.red wj.1 tj = 0 := by
    rw [h0]
    unfold GaussModel.red
    split_ifs with h
    · have e : (⟨0, h⟩ : M.V wj.1) = 0 := rfl
      rw [e, map_zero]
    · rfl
  rw [h2, map_zero] at h1
  exact h1 rfl
theorem tail {x : F} (hx : IsRegularOverDisc M wj x) (hxV : x ∈ M.V wj.1) (N : ℕ) :
    ∃ x', IsRegularOverDisc M wj x' ∧ x' ∈ M.V wj.1 ∧ (∀ n, c x' n = c x (n + N)) ∧
      x - ∑ n ∈ Finset.range N, algebraMap Ω F (c x n) * tj ^ n = tj ^ N * x' := by
  obtain ⟨x', hx', he⟩ := hc.it x hx N
  have hsh : (fun n => c x (n + N)) = c x' := by
    refine hc.un x' _ hx' (fun N' => ?_)
    obtain ⟨a'', ha'', he''⟩ := hc.it x hx (N + N')
    refine ⟨a'', ha'', ?_⟩
    have htN : tj ^ N ≠ 0 := pow_ne_zero _ (t_ne hH hc)
    apply mul_left_cancel₀ htN
    rw [Finset.sum_range_add] at he''
    have e1 : ∀ n ∈ Finset.range N', algebraMap Ω F (c x (N + n)) * tj ^ (N + n) =
        tj ^ N * (algebraMap Ω F (c x (n + N)) * tj ^ n) := fun n _ => by rw [add_comm n N, pow_add]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum] at he''
    rw [mul_sub, ← he]
    rw [pow_add] at he''
    linear_combination he''
  have hcO := (hc.ob x hx).1 hxV
  refine ⟨x', hx', (hc.ob x' hx').2 (fun n => ?_), fun n => by rw [← hsh], he⟩
  rw [← hsh]
  exact hcO _
end T
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels
