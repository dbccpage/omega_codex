import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.UniformizerPolynomial
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
  {K : Type} [NormedCommRing K] (L : Lr 0 ℂ_[l] K)
theorem red_zero (i : Fin M.n) : M.red i (0 : F) = 0 := by
  unfold GaussModel.red
  split_ifs with h
  · have e : (⟨0, h⟩ : M.V i) = 0 := rfl
    rw [e, map_zero]
  · rfl
theorem ut {p q w : ℂ_[l]} (h : ‖p - q‖ < 1) : ‖p - w‖ < 1 ↔ ‖q - w‖ < 1 :=
  ⟨fun h1 => lt_of_le_of_lt tri (max_lt (by rw [norm_sub_rev]; exact h) h1), fun h1 => lt_of_le_of_lt tri (max_lt h h1)⟩
theorem r_eq_iff (u v : b.O) : b.r u = b.r v ↔ ‖b.j (u : Ω) - b.j (v : Ω)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, r_zero_iff]
  simp
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c) {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hH hc hex
theorem nm3 (a : F) (ha : a ∈ M.V wj.1) (c0 : b.O) :
    Val wj.2 (M.red _ a) (b.r c0) ↔ ‖L.co (ex a) 0 0 - b.j c0‖ < 1 ∧ ∀ n < (0 : ℤ), ‖L.co (ex a) 0 n‖ < 1 := by
  obtain ⟨m, z, hz, hL, he⟩ := hex.2 a
  obtain ⟨hdV, -⟩ := dV hH hc z hz
  have hxV : (∏ s, (tj - algebraMap Ω F (z s))) * a ∈ M.V wj.1 := mul_mem hdV ha
  obtain ⟨x', hx'L, hx'V, -, hexp⟩ := tail hH hc hL hxV (m + 1)
  have hcO : ∀ n, c ((∏ s, (tj - algebraMap Ω F (z s))) * a) n ∈ b.O := (hc.ob _ hL).1 hxV
  have hun : IsUnif wj.2 (M.red wj.1 tj) := hH.un
  have htp : 0 < wj.2.1.valuation (M.red wj.1 tj) := zero_lt_iff.2 (Voc_unif_ne_zero wj.2 hun)
  have hx'W : M.red wj.1 x' ∈ wj.2.1 :=
    APEv.mem_of_val (hc.rs x' hx'L hx'V ⟨c x' 0, (hc.ob x' hx'L).1 hx'V 0⟩ rfl)
  have hsumV : ∀ N, (∑ n ∈ Finset.range N, algebraMap Ω F (c ((∏ s, (tj - algebraMap Ω F (z s))) * a) n) * tj ^ n) ∈ M.V wj.1 :=
    fun N => sum_mem (fun n _ => mul_mem (algebraMap_mem_gaussValuationRing hc (hcO n)) (pow_mem (tV hc) n))
  have homologyReduction_sum : ∀ N, M.red wj.1 (∑ n ∈ Finset.range N, algebraMap Ω F (c ((∏ s, (tj - algebraMap Ω F (z s))) * a) n) * tj ^ n) =
      ∑ n ∈ Finset.range N, algebraMap κ _ (b.r ⟨_, hcO n⟩) * M.red wj.1 tj ^ n := by
    intro N
    induction N with
    | zero => simp [red_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, red_add (hsumV N) (mul_mem (algebraMap_mem_gaussValuationRing hc (hcO N)) (pow_mem (tV hc) N)), ih,
        red_mul (algebraMap_mem_gaussValuationRing hc (hcO N)) (pow_mem (tV hc) N), red_alg (hcO N) (algebraMap_mem_gaussValuationRing hc (hcO N)), red_pow (tV hc), Finset.sum_range_succ]
  have hx_eq : (∏ s, (tj - algebraMap Ω F (z s))) * a =
      (∑ n ∈ Finset.range (m + 1), algebraMap Ω F (c ((∏ s, (tj - algebraMap Ω F (z s))) * a) n) * tj ^ n) + tj ^ (m + 1) * x' := by
    rw [← hexp]; ring
  have hredx : M.red wj.1 ((∏ s, (tj - algebraMap Ω F (z s))) * a) =
      (∑ n ∈ Finset.range (m + 1), algebraMap κ _ (b.r ⟨_, hcO n⟩) * M.red wj.1 tj ^ n) + M.red wj.1 tj ^ (m + 1) * M.red wj.1 x' := by
    conv_lhs => rw [hx_eq]
    rw [red_add (hsumV _) (mul_mem (pow_mem (tV hc) _) hx'V), homologyReduction_sum, red_mul (pow_mem (tV hc) _) hx'V, red_pow (tV hc)]
  have hreda : M.red wj.1 ((∏ s, (tj - algebraMap Ω F (z s))) * a) = M.red wj.1 tj ^ m * M.red wj.1 a := by
    rw [red_mul hdV ha, red_d hH hc m z hz]
  let a' : ℕ → κ := fun n => b.r ⟨_, hcO n⟩ - if n = m then b.r c0 else 0
  have hpoly : M.red wj.1 tj ^ m * (M.red wj.1 a - algebraMap κ _ (b.r c0)) =
      ∑ n ∈ Finset.range (m + 1), algebraMap κ _ (a' n) * M.red wj.1 tj ^ n + M.red wj.1 tj ^ (m + 1) * M.red wj.1 x' := by
    rw [mul_sub, ← hreda, hredx]
    simp only [a', map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (algebraMap κ _), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]
    ring
  have hres : Val wj.2 (M.red _ a) (b.r c0) ↔ ∀ n < m + 1, a' n = 0 := by
    rw [← poly_low wj.2 hun (m + 1) a' _ hx'W, ← hpoly, map_mul, map_pow, pow_succ, mul_le_mul_iff_right₀ (pow_pos htp m)]
    exact ⟨fun h => hun.2 _ h, fun h => lt_of_le_of_lt h hun.1⟩
  have hphx : ‖ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a)‖ ≤ 1 := (phV L hc hL).1 hxV
  have hsh := mul_prod_gz_shift L m (fun s => b.j (z s)) hz hphx
  rw [← he] at hsh
  have hcox : ∀ n : ℕ, L.co (ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a)) 0 (n : ℤ) =
      b.j (c ((∏ s, (tj - algebraMap Ω F (z s))) * a) n) := by
    intro n; rw [co_ph_eq_ps_cf L hc hL]; simp [ps, cf]
  have hconeg : ∀ n : ℤ, n < 0 → L.co (ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a)) 0 n = 0 := fun n hn => by
    rw [co_ph_eq_ps_cf L hc hL]; simp [ps, not_le.2 hn]
  rw [hres]
  constructor
  · intro h
    refine ⟨?_, fun n hn => ?_⟩
    · rw [ut (hsh 0), show (0 : ℤ) + (m : ℤ) = (m : ℤ) from by ring, hcox m]
      have h1 := h m (Nat.lt_succ_self m)
      simp only [a', if_pos rfl, sub_eq_zero] at h1
      exact (r_eq_iff _ _).1 h1
    · have h1 := (ut (w := 0) (hsh n)).2
      simp only [sub_zero] at h1
      apply h1
      by_cases h2 : 0 ≤ n + (m : ℤ)
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + (m : ℤ) = k := ⟨(n + m).toNat, by omega⟩
        have hkm : k < m := by omega
        rw [hk, hcox k]
        have h3 := h k (by omega)
        simp only [a', if_neg (Nat.ne_of_lt hkm), sub_zero] at h3
        have h4 := (r_zero_iff _).1 h3
        simpa using h4
      · rw [hconeg _ (by omega)]
        simp
  · rintro ⟨h0, hneg⟩ n hn
    by_cases hnm : n = m
    · rw [hnm]
      simp only [a', if_pos rfl, sub_eq_zero]
      apply (r_eq_iff _ _).2
      have h1 := (ut (hsh 0)).1 h0
      rwa [show (0 : ℤ) + (m : ℤ) = (m : ℤ) from by ring, hcox] at h1
    · have hlt : n < m := by omega
      simp only [a', if_neg hnm, sub_zero]
      apply (r_zero_iff _).2
      have h1 := (ut (w := 0) (hsh ((n : ℤ) - m))).1 (by simpa using hneg _ (by omega))
      have e : (n : ℤ) - m + m = n := by ring
      rw [e, hcox] at h1
      simpa using h1
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels
