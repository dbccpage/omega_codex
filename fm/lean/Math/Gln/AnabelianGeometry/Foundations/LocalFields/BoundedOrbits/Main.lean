import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.BoundedOrbits.FiniteNet
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FiniteGaloisOrbit
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.NearRootFiniteExtension PadicSections.G.MonicOrbitProduct

theorem norm_l (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (l : ℚ_[l]) := by simp
  rw [this]
  exact (PadicComplex.norm_extends' l (l : ℚ_[l])).trans Padic.norm_p

theorem orb_fin (hAx : AxLemma₄) (hU : U0) (l : ℕ) [Fact l.Prime] (R : ℕ) : ∀ k : FinitePadicSubfield l, ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧
    ∀ (z : ℂ_[l]) (F : Finset ℂ_[l]), F.card ≤ R → (∀ σ, IsIsometryFixingField k σ → σ z ∈ F) → z ∈ k'.1 := by
  induction R with
  | zero =>
    intro k
    refine ⟨k, le_rfl, fun z F hF hz => ?_⟩
    have := hz 1 (fixingBase_one k)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)] at this
    simp at this
  | succ R ih =>
    intro k
    obtain ⟨c, hc⟩ := hAx l
    have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (Fact.out : l.Prime).one_lt
    set L : ℝ := (l : ℝ) with hLdef
    have hL0 : (0 : ℝ) < L := by linarith
    set c' : ℝ := max c 1 with hc'
    have hc'1 : (1 : ℝ) ≤ c' := le_max_right _ _
    set δ : ℝ := L ^ (-2 : ℤ) / (2 * c') with hδdef
    have hL2 : (0 : ℝ) < L ^ (-2 : ℤ) := zpow_pos hL0 _
    have hδ0 : 0 < δ := by positivity
    have hL21 : L ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hl1.le (by norm_num)
    have hδ1 : δ ≤ 1 := by
      rw [hδdef, div_le_iff₀ (by positivity)]
      nlinarith
    have hcδ : c * δ < L ^ (-2 : ℤ) := by
      calc c * δ ≤ c' * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le
        _ = L ^ (-2 : ℤ) / 2 := by rw [hδdef]; field_simp
        _ < L ^ (-2 : ℤ) := half_lt_self hL2
    obtain ⟨S, hSint, hSnet⟩ := net hAx hU k (R + 1) (δ ^ (R + 1) / 2) (by positivity)
    obtain ⟨k₁, hkk₁, hS₁⟩ := fin_ext k S hSint
    obtain ⟨k', hk₁k', hk'⟩ := ih k₁
    have hkk' : k.1 ≤ k'.1 := hkk₁.trans hk₁k'
    refine ⟨k', hkk', fun z F hF hz => ?_⟩
    by_cases hzk : z ∈ k.1
    · exact hkk' hzk
    have hcl : IsClosed (k.1 : Set ℂ_[l]) := (hU l k).1
    have hne : (k.1 : Set ℂ_[l]).Nonempty := ⟨0, k.1.zero_mem⟩
    set D := Metric.infDist z (k.1 : Set ℂ_[l]) with hDdef
    have hD : 0 < D := (hcl.notMem_iff_infDist_pos hne).1 hzk
    obtain ⟨y, hyk, hy⟩ : ∃ y ∈ k.1, ‖z - y‖ < L * D := by
      obtain ⟨y, hy, hyd⟩ := (Metric.infDist_lt_iff hne).1 (show D < L * D by nlinarith)
      exact ⟨y, hy, by rwa [dist_eq_norm] at hyd⟩
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hD hl1
    set j : ℤ := n + 2 with hj
    set u : ℂ_[l] := (l : ℂ_[l]) ^ j with hudef
    have hu0 : u ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    have hnu : ‖u‖ = L ^ (-j) := by rw [hudef, norm_zpow, norm_l, inv_zpow']
    have huk : u ∈ k.1 := zpow_mem (k.1.natCast_mem l) j
    set x : ℂ_[l] := u * (z - y) with hxdef
    have hLj : L ^ (-j) * L ^ (n + 2) = 1 := by
      rw [hj, ← zpow_add₀ hL0.ne']; simp
    have hxn : ‖x‖ ≤ 1 := by
      rw [hxdef, norm_mul, hnu]
      have h1 : L * D ≤ L ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by ring, zpow_add_one₀ hL0.ne', mul_comm]
        exact mul_le_mul_of_nonneg_right hn2 hL0.le
      calc L ^ (-j) * ‖z - y‖ ≤ L ^ (-j) * L ^ (n + 2) :=
            mul_le_mul_of_nonneg_left (hy.le.trans h1) (zpow_pos hL0 _).le
        _ = 1 := hLj
    have hfar : ∀ y' ∈ k.1, L ^ (-2 : ℤ) < ‖x - y'‖ := by
      intro y' hy'
      have hw : y + u⁻¹ * y' ∈ k.1 := add_mem hyk (mul_mem (inv_mem huk) hy')
      have he : x - y' = u * (z - (y + u⁻¹ * y')) := by
        rw [hxdef, mul_sub, mul_sub, mul_add, mul_inv_cancel_left₀ hu0]; ring
      rw [he, norm_mul, hnu]
      have hDle : D ≤ ‖z - (y + u⁻¹ * y')‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw
      have h2 : L ^ (-j) * L ^ n = L ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hL0.ne', hj]; congr 1; ring
      calc L ^ (-2 : ℤ) = L ^ (-j) * L ^ n := h2.symm
        _ < L ^ (-j) * D := mul_lt_mul_of_pos_left hn1 (zpow_pos hL0 _)
        _ ≤ L ^ (-j) * ‖z - (y + u⁻¹ * y')‖ := mul_le_mul_of_nonneg_left hDle (zpow_pos hL0 _).le
    have hσx : ∀ σ, IsIsometryFixingField k σ → σ x = u * (σ z - y) := by
      intro σ hσ
      rw [hxdef, map_mul, map_sub, hσ.2 u huk, hσ.2 y hyk]
    set Fx : Finset ℂ_[l] := F.image (fun w => u * (w - y)) with hFx
    have hmemFx : ∀ σ, IsIsometryFixingField k σ → σ x ∈ Fx := fun σ hσ =>
      Finset.mem_image.2 ⟨σ z, hz σ hσ, (hσx σ hσ).symm⟩
    have hFxc : Fx.card ≤ R + 1 := Finset.card_image_le.trans hF
    obtain ⟨s0, hs0, hs0x⟩ : ∃ s0, IsIsometryFixingField k s0 ∧ δ < ‖s0 x - x‖ := by
      by_contra hall
      push Not at hall
      have := k.2
      have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
      obtain ⟨y', hy', hxy'⟩ := hc k.1 halg x δ hδ0 (fun σ hσ hfix => hall σ ⟨hσ, hfix⟩)
      have := hfar y' hy'
      linarith
    set O : Finset ℂ_[l] := Fx.filter (fun w => ∃ σ, IsIsometryFixingField k σ ∧ σ x = w) with hOdef
    have hO : ∀ w, w ∈ O ↔ ∃ σ, IsIsometryFixingField k σ ∧ σ x = w := fun w =>
      ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
        ⟨by obtain ⟨σ, hσ, rfl⟩ := h; exact hmemFx σ hσ, h⟩⟩
    have hOc : O.card ≤ R + 1 := (Finset.card_filter_le _ _).trans hFxc
    obtain ⟨O', hO'S, hO'c, hO'e⟩ := hSnet x hxn O hO hOc
    obtain ⟨t, ht, hxt⟩ := near_root O' x δ (R + 1) hδ0 hδ1 hO'c
      (lt_of_le_of_lt hO'e (half_lt_self (by positivity)))
    have htk : t ∈ k₁.1 := hS₁ t (hO'S ht)
    have hnear : ∀ σ, IsIsometryFixingField k₁ σ → ‖σ x - x‖ < δ := by
      intro σ hσ
      have he : σ x - x = σ (x - t) + (t - x) := by rw [map_sub, hσ.2 t htk]; ring
      rw [he]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [hσ.1]; exact hxt
      · rw [norm_sub_rev]; exact hxt
    have hF1c : (Fx.erase (s0 x)).card ≤ R := by
      rw [Finset.card_erase_of_mem (hmemFx s0 hs0)]; omega
    have hx' : x ∈ k'.1 := hk' x (Fx.erase (s0 x)) hF1c (fun σ hσ => Finset.mem_erase.2
      ⟨fun heq => by have := hnear σ hσ; rw [heq] at this; linarith, hmemFx σ (fixingBase_of_le hkk₁ hσ)⟩)
    have hzx : z = u⁻¹ * x + y := by
      rw [hxdef, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul, sub_add_cancel]
    rw [hzx]
    exact add_mem (mul_mem (inv_mem (hkk' huk)) hx') (hkk' hyk)

theorem Kf_of (hAx : AxLemma₄) (hU : U0) : Kf := by
  intro l _ k R
  obtain ⟨k', hk, h⟩ := orb_fin hAx hU l R k
  refine ⟨k', hk, fun P z hP hdeg hcoef hz => h z P.roots.toFinset
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)) ?_⟩
  intro σ hσ
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  have : σ (P.eval z) = P.eval (σ z) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hσ.2 _ (hcoef i)]
  rw [← this, hz, map_zero]

end PadicSections.G.FiniteGaloisOrbit
