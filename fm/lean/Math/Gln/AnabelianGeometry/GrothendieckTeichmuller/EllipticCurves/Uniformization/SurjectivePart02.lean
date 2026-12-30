import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem o1 (m : ℤ) : (1 : ℝ) ≠ 2 * m := fun h => by
  have : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

private theorem o2 (m : ℤ) : (-1 : ℝ) ≠ 2 * m := fun h =>
  o1 (-m) (by push_cast; linarith)

private theorem np (i : Fin 3) : ¬ Pole (ep i) := by
  intro h
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  fin_cases i <;> simp [ep, o1, o2] at hm hn

private theorem inj {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (τ : ℍ) :
    Function.Injective fun i => W τ (ep i) := by
  intro i j h
  rcases (hA.eq_iff τ _ _ (np i) (np j)).1 h with h | h <;>
  · obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [ep, o1, o2] at hm hn)

private def lp (W : ℍ → V → ℂ) (p : Equiv.Perm (Fin 3)) (τ : ℍ) : ℂ :=
  (W τ (ep (p 2)) - W τ (ep (p 0))) / (W τ (ep (p 1)) - W τ (ep (p 0)))

private theorem lp_cont {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (p : Equiv.Perm (Fin 3)) :
    Continuous (lp W p) := by
  have hc : ∀ i, Continuous fun τ => W τ (ep i) := fun i =>
    hA.cont.comp_continuous (f := fun τ : ℍ => (τ, ep i)) (by fun_prop) (fun _ => np i)
  refine ((hc _).sub (hc _)).div ((hc _).sub (hc _)) fun τ h => ?_
  exact absurd (p.injective (inj hA τ (sub_eq_zero.1 h))) (by decide)

private theorem jInvariant_crossRatio_relation (e : Fin 3 → ℂ) (he : Function.Injective e) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x y : ℂ) (hx : x = (e k - e i) / (e j - e i))
    (hy : y = (e 2 - e 0) / (e 1 - e 0)) :
    (x ^ 2 - x + 1) ^ 3 * (y * (y - 1)) ^ 2 = (y ^ 2 - y + 1) ^ 3 * (x * (x - 1)) ^ 2 := by
  have h1 : e 1 - e 0 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h2 : e j - e i ≠ 0 := sub_ne_zero.2 (he.ne hij.symm)
  subst hx hy
  field_simp
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)

theorem exists_lambda_eq_of_tendsto {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (hopen : IsOpenMap (lam W))
    (hperm : ∀ g : SL(2, ℤ), ∃ σ : Equiv.Perm (Fin 3), ∀ τ : ℍ, ∃ μ : ℂ, μ ≠ 0 ∧
      ∀ i, W (g • τ) (ep i) = μ * W τ (ep (σ i)))
    (hcusp : ∀ s : ℕ → ℍ, (∀ n, |(s n).re| ≤ 1) → Tendsto (fun n => (s n).im) atTop atTop →
      Tendsto (fun n => lam W (s n)) atTop (𝓝 1))
    (c : ℂ) (h0 : c ≠ 0) (h1 : c ≠ 1) : ∃ τ, lam W τ = c := by
  choose P hP using hperm
  have hl : ∀ (g : SL(2, ℤ)) τ, lam W (g • τ) = lp W (P g) τ := by
    intro g τ
    obtain ⟨μ, hμ, h⟩ := hP g τ
    simp only [lam, lp, h, ← mul_sub]
    exact mul_div_mul_left _ _ hμ
  have hU : IsPreconnected (({0, 1} : Set ℂ)ᶜ) :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.toFinite _).countable).isPreconnected
  have key : ({0, 1} : Set ℂ)ᶜ ⊆ Set.range (lam W) := by
    refine hU.subset_of_closure_inter_subset hopen.isOpen_range ⟨lam W I, ?_, I, rfl⟩ ?_
    · have a : W I (ep 1) - W I (ep 0) ≠ 0 := sub_ne_zero.2 ((inj hA I).ne (by decide))
      have b : W I (ep 2) - W I (ep 0) ≠ 0 := sub_ne_zero.2 ((inj hA I).ne (by decide))
      have d : W I (ep 2) ≠ W I (ep 1) := (inj hA I).ne (by decide)
      rintro (h | h)
      · exact div_ne_zero b a h
      · exact d (sub_left_injective ((div_eq_one_iff_eq a).1 h))
    · rintro z ⟨hz, hz'⟩
      obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hz
      choose t ht using hx
      choose g hg using fun n => ModularGroup.exists_smul_mem_fd (t n)
      have hxs : ∀ n, x n = lp W (P (g n)⁻¹) (g n • t n) := fun n => by
        rw [← hl, inv_smul_smul, ht]
      by_cases him : Tendsto (fun n => (g n • t n).im) atTop atTop
      · exfalso
        have hy := hcusp (fun n => g n • t n) (fun n => (hg n).2.trans (by norm_num)) him
        have hr := fun n => jInvariant_crossRatio_relation _ (inj hA (g n • t n)) _ _ _
          ((P (g n)⁻¹).injective.ne (by decide : (0 : Fin 3) ≠ 1))
          ((P (g n)⁻¹).injective.ne (by decide : (0 : Fin 3) ≠ 2))
          ((P (g n)⁻¹).injective.ne (by decide : (1 : Fin 3) ≠ 2))
          (x n) (lam W (g n • t n)) (hxs n) rfl
        have l1 := ((((hlim.pow 2).sub hlim).add_const 1).pow 3).mul
          ((hy.mul (hy.sub_const 1)).pow 2)
        have l2 := ((((hy.pow 2).sub hy).add_const 1).pow 3).mul
          ((hlim.mul (hlim.sub_const 1)).pow 2)
        have := tendsto_nhds_unique (l1.congr hr) l2
        apply hz'
        simpa [sub_eq_zero] using this.symm
      · rw [tendsto_atTop] at him
        obtain ⟨M, hM⟩ := not_forall.1 him
        rw [not_eventually] at hM
        have hK : IsClosed (⋃ p ∈ Set.range P,
            lp W p '' ModularGroup.truncatedFundamentalDomain M) :=
          (Set.toFinite _).isClosed_biUnion fun p _ =>
            ((ModularGroup.isCompact_truncatedFundamentalDomain M).image (lp_cont hA p)).isClosed
        have := hK.mem_of_frequently_of_tendsto (hM.mono fun n hn =>
          Set.mem_biUnion (Set.mem_range_self (g n)⁻¹)
            ⟨g n • t n, ⟨hg n, (not_le.1 hn).le⟩, (hxs n).symm⟩) hlim
        obtain ⟨_, ⟨γ, rfl⟩, s, -, hs⟩ := Set.mem_iUnion₂.1 this
        exact ⟨γ • s, (hl γ s).trans hs⟩
  exact key (by simp [h0, h1])

end PadicSections.GrothendieckTeichmullerTheory.R
