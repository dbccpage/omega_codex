import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.WeakConvergence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section dens
variable {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]

theorem tendsto_sqrt_nq_of_qLim {T : ℕ → Dat G → Dat F} {u : Dat G} (h : InnerTendsto T u u) :
    Tendsto (fun i => √(nq (T i u))) atTop (𝓝 (√(nq u))) :=
  (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h)

theorem density {S : Set (Dat G)} (hL : Lin S) (hSf : ∀ x ∈ S, HasFiniteNorm x) {T : ℕ → Dat G → Dat F} {d : ℝ}
    (hT : ∀ i, IsBoundedDataMap (T i) d) (hQ : ∀ x ∈ S, ∀ y ∈ S, InnerTendsto T x y) {b : Dat G} (hb : HasFiniteNorm b) (hb1 : nq b = 1)
    {N : ℝ} (hN : 0 < N)
    (hp : ∀ i, ∃ (p : Dat F) (w : Dat G), HasFiniteNorm p ∧ nq p ≤ 1 ∧ w ∈ S ∧ nq w ≤ N ∧ 1 ≤ ‖ip (T i b) p‖ ∧
      ∀ u ∈ S, ip (T i (b - u)) p = ip (b - u) w) : MemDataClosure S b := by
  have hD0 := infDistSq_nonneg hSf hb hL.1
  have hD : infDistSq S b ≤ 0 := by
    by_contra hD
    simp only [not_le] at hD
    set D := infDistSq S b
    set C := 2 * √N + 8 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨ε, hε0, hε1, hεC⟩ := small_choice (show 0 < D / 2 by linarith) hC0
    obtain ⟨u, hu, hbu⟩ := exists_normSq_lt_infDistSq_add b hL.1 hε0
    have huf := hSf u hu
    have hyf := fin_sub hb huf
    have hD1 : D ≤ 1 := by have := infDistSq_le hSf hb hL.1; rwa [sub_zero, hb1] at this
    set s := √ε
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsN0 : 0 ≤ s * √N := mul_nonneg hs0 (Real.sqrt_nonneg _)
    have hsN : s * √N ≤ 1 / 4 := by nlinarith [Real.sqrt_nonneg N]
    have hlow : 1 ≤ √(nq u) + s * √N := by
      have hi : ∀ i, 1 ≤ √(nq (T i u)) + s * √N := by
        intro i
        obtain ⟨p, w, hpf, hp1, hw, hwN, hge, hrel⟩ := hp i
        have e : T i b = T i u + T i (b - u) := by rw [(hT i).sub, add_sub_cancel]
        rw [e, datumInner_add_left ((hT i).fin _ huf) ((hT i).fin _ hyf) hpf, hrel u hu] at hge
        have h1 := cs' ((hT i).fin _ huf) hpf
        have h2 := near_orth hL hSf hb hu hw hN hwN hbu.le
        have h3 : ‖ip (b - u) w‖ ≤ s * √N := by
          rw [← Real.sqrt_mul hε0.le]; exact Real.le_sqrt_of_sq_le h2
        have h4 : √(nq p) ≤ 1 := Real.sqrt_le_one.mpr hp1
        have h5 : √(nq (T i u)) * √(nq p) ≤ √(nq (T i u)) := mul_le_of_le_one_right (Real.sqrt_nonneg _) h4
        linarith [norm_add_le (ip (T i u) p) (ip (b - u) w)]
      exact ge_of_tendsto' ((tendsto_sqrt_nq_of_qLim (hQ u hu u hu)).add_const _) hi
    have hsu : √(nq u) ≤ 3 := by
      have := sqrt_near hb huf
      rw [hb1, Real.sqrt_one] at this
      have : √(nq (b - u)) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      linarith
    have hnu : nq u ≤ 9 := by
      have := Real.sq_sqrt (nq_nonneg₂ huf); nlinarith [Real.sqrt_nonneg (nq u)]
    have hN' : (0 : ℝ) < nq u + 1 := by have := nq_nonneg₂ huf; linarith
    have h6 := near_orth hL hSf hb hu hu hN' (by linarith) hbu.le
    have h7 : ‖ip (b - u) u‖ ≤ 4 * s := by
      have : ‖ip (b - u) u‖ ^ 2 ≤ (4 * s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε0.le]; nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 this
    have hre : |(ip u (b - u)).re| ≤ 4 * s := by
      rw [datumInner_conj_symm hyf huf, Complex.star_def, Complex.conj_re]
      exact (Complex.abs_re_le_norm _).trans h7
    have hsum := nq_add_expand huf hyf
    rw [add_sub_cancel, hb1] at hsum
    have hlow2 : 1 - 2 * (s * √N) ≤ nq u := by
      have ht : 1 - s * √N ≤ √(nq u) := by linarith
      have := Real.sq_sqrt (nq_nonneg₂ huf)
      nlinarith
    have hy : nq (b - u) ≤ s * C := by
      rw [abs_le] at hre; rw [hC]; nlinarith
    have := infDistSq_le hSf hb hu
    linarith
  intro ε hε
  obtain ⟨u, hu, h⟩ := exists_normSq_lt_infDistSq_add b hL.1 hε
  exact ⟨u, hu, by linarith⟩

end dens
end ArtinGaloisProofs.e_core
