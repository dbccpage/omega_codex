import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.TateCyclotomicTower.AxLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Finset Filter Topology UniformSpace

namespace Tate
variable {p : ℕ} [Fact p.Prime] {G : OpenSubgroup (LocalGroup p)} {j : ℤ} {g h γ : LocalGroup p}
  {x : PadicAlgCl p} {c : LocalGroup p → ℂ_[p]} {ε : ℝ}

theorem conj_smul (g : LocalGroup p) (u : ℚ_[p]) (x : PadicAlgCl p) : g (u • x) = u • g x :=
  g.toLinearMap.map_smul u x

theorem commutator_mem (hg : g ∈ G) (hh : h ∈ G) : (h * g)⁻¹ * (g * h) ∈ G.1 ⊓ towerGroup p :=
  ⟨G.1.mul_mem (inv_mem (mul_mem hh hg)) (mul_mem hg hh),
    (cyclotomicHom p).eq_iff.1 (by rw [map_mul, map_mul, mul_comm])⟩

theorem conj_fixed (hx : ∀ g ∈ G.1 ⊓ towerGroup p, g x = x) (hγ : γ ∈ G)
    (hg : g ∈ G.1 ⊓ towerGroup p) : g (γ x) = γ x := by
  have := congrArg (γ * g) (hx _ (commutator_mem (G := G) hg.1 hγ))
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply γ, hx g hg] at this

theorem norm_le_norm_twist_sub (hx : ∀ g ∈ G.1 ⊓ towerGroup p, g x = x) (hγ : γ ∈ G) {u : ℚ_[p]}
    (hu : G.1.index * p * (p ^ 2 * ‖u - 1‖) < 1) :
    ‖u - 1‖ * ‖x‖ ≤ G.1.index * p * ‖u • γ x - x‖ := by
  have hA : (1 : ℝ) ≤ G.1.index * p :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (index_pos G)) (one_lt_prime p).le
  rcases le_or_gt (‖u - 1‖ * ‖x‖) ‖u • γ x - x‖ with hlt | hlt
  · exact hlt.trans (le_mul_of_one_le_left (norm_nonneg _) hA)
  have hx0 : 0 < ‖x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hlt) (norm_nonneg _)
  obtain ⟨y, hxy, hfix⟩ := exists_fixed_near x (ε := ‖u - 1‖ * ‖x‖) (by positivity)
  have hy (g) (hg : g ∈ G.1 ⊓ towerGroup p) : g y = y :=
    hfix g (by rw [hx g hg, sub_self, norm_zero]; positivity)
  have hγy : γ y = y := hfix γ <| by
    simpa [sub_smul] using
      norm_sub_le_of_le (y := (u - 1) • γ x) hlt.le (by rw [norm_smul, norm_conj])
  rw [← mul_assoc] at hxy
  have hnorm : ‖x‖ = ‖y‖ := by
    rw [← norm_neg y]
    refine IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left ?_)
    rw [← sub_eq_add_neg]
    exact hxy.trans_lt (mul_lt_of_lt_one_left hx0 ((le_mul_of_one_le_left (by positivity) hA).trans_lt hu))
  rw [hnorm] at hxy hx0 ⊢
  have hunit : ‖meanTrace p (x / y)‖ = ‖(1 : ℚ_[p])‖ := by
    refine Padic.norm_eq_of_norm_sub_lt_right ?_
    rw [norm_one, ← meanTrace_one, ← map_sub, div_sub_one (norm_pos_iff.1 hx0)]
    refine (norm_meanTrace_le (G := G) fun g hg => by simp [hx g hg, hy g hg]).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu)
    rwa [norm_div, div_le_iff₀ hx0]
  have key := norm_meanTrace_le (G := G) (x := (u • γ x - x) / y) fun g hg => by
    simp [hx g hg, hy g hg, conj_smul, conj_fixed hx hγ hg]
  rw [norm_div, ← mul_div_assoc, le_div_iff₀ hx0,
    show (u • γ x - x) / y = u • γ (x / y) - x / y by simp [hγy, sub_div, smul_div_assoc]] at key
  rwa [map_sub, map_smul, meanTrace_conj, smul_eq_mul, ← sub_one_mul, norm_mul, hunit, norm_one,
    mul_one] at key

theorem exists_twist_sub_eq (hx : ∀ g ∈ G.1 ⊓ towerGroup p, g x = x) (hγ : γ ∈ G) {u : ℚ_[p]}
    (hu : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) :
    ∃ y, (∀ g ∈ G.1 ⊓ towerGroup p, g y = y) ∧ u • γ y - y = x := by
  obtain ⟨m, hm, -, hfix⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_pos (openStabilizer x)).ne' γ
  refine ⟨(u ^ m - 1)⁻¹ • ∑ k ∈ range m, u ^ k • (γ ^ k) x, fun g hg => ?_, ?_⟩
  · simp only [conj_smul, map_sum, fun k => conj_fixed hx (pow_mem hγ k) hg]
  rw [conj_smul, smul_comm, ← smul_sub, inv_smul_eq_iff₀ (sub_ne_zero.2 (hu m hm)), map_sum, smul_sum,
    ← sum_sub_distrib]
  simp only [conj_smul, smul_smul, ← AlgEquiv.mul_apply, ← pow_succ']
  rw [sum_range_sub fun k => u ^ k • (γ ^ k) x, show (γ ^ m) x = x from hfix]
  simp [sub_smul]

def coboundary (j : ℤ) (g : LocalGroup p) (z : ℂ_[p]) : ℂ_[p] := cyclotomic g ^ j • act g z - z

theorem norm_twist (j : ℤ) (g : LocalGroup p) (z : ℂ_[p]) : ‖cyclotomic g ^ j • act g z‖ = ‖z‖ := by
  simp [norm_smul]

theorem coboundary_add (z w : ℂ_[p]) :
    coboundary j g (z + w) = coboundary j g z + coboundary j g w := by
  simp only [coboundary, map_add, smul_add, add_sub_add_comm]

theorem coboundary_sub (z w : ℂ_[p]) :
    coboundary j g (z - w) = coboundary j g z - coboundary j g w :=
  eq_sub_of_add_eq (by rw [← coboundary_add, sub_add_cancel])

theorem coboundary_coe (x : PadicAlgCl p) :
    coboundary j g x = (cyclotomic g ^ j • g x - x : PadicAlgCl p) := by
  rw [coboundary, act_coe, Completion.coe_sub, Completion.coe_smul]

theorem coboundary_of_mem (hg : g ∈ towerGroup p) (z : ℂ_[p]) : coboundary j g z = act g z - z := by
  rw [coboundary, show cyclotomic g = 1 from hg, one_zpow, one_smul]

theorem exists_bound (G : OpenSubgroup (LocalGroup p)) (hj : j ≠ 0) :
    ∃ γ ∈ G, (∀ m : ℕ, 0 < m → (cyclotomic γ ^ j) ^ m ≠ 1) ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ε, 0 < ε →
      (∀ g ∈ G.1 ⊓ towerGroup p, ‖coboundary j g z‖ ≤ ε) → ‖coboundary j γ z‖ ≤ ε → ‖z‖ ≤ C * ε := by
  have hp1 := one_lt_prime p
  have hcont := (continuous_cyclotomic (p := p)).zpow₀ j fun g => .inl (cyclotomic_ne_zero g)
  obtain ⟨U, hU⟩ := eventually_nhds_one_iff.1 <| (ContinuousAt.eventually_lt
    (f := fun g : LocalGroup p => G.1.index * p * (p ^ 2 * ‖cyclotomic g ^ j - 1‖)) (g := fun _ => 1)
    (continuous_const.mul (continuous_const.mul (hcont.sub continuous_const).norm)).continuousAt
    continuousAt_const (by simp))
  obtain ⟨γ, ⟨hγ, hγU⟩, hne⟩ := exists_cyclotomic_zpow_ne_one (G ⊓ U)
  have hδ := norm_sub_pos_iff.2 (hne j hj)
  refine ⟨γ, hγ, fun m hm => ?_, (G.1.index * p / ‖cyclotomic γ ^ j - 1‖ + 1) * p ^ 2, by positivity,
    fun z ε hε hH hz => ?_⟩
  · rw [← zpow_natCast, ← zpow_mul]
    exact hne _ (by positivity)
  obtain ⟨x, hx, hfix⟩ := exists_algebraic_fixed_near z hε
  have hsmall : ‖coboundary j γ z - coboundary j γ (z - x)‖ ≤ p ^ 2 * ε := norm_sub_le_of_le
    (hz.trans (le_prime_sq_mul hε.le)) (norm_sub_le_of_le ((norm_twist j γ _).trans_le hx) hx)
  rw [← coboundary_sub, sub_sub_cancel, coboundary_coe, PadicComplex.norm_extends] at hsmall
  have key := norm_le_norm_twist_sub (G := G) (fun g hg => hfix g (coboundary_of_mem hg.2 z ▸ hH g hg))
    hγ (hU γ hγU)
  grw [hsmall, ← le_div_iff₀' hδ] at key
  grw [norm_le_insert' z x, PadicComplex.norm_extends, key, hx]
  exact le_of_eq (by ring)

theorem exists_norm_le (G : OpenSubgroup (LocalGroup p)) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ε, (∀ g ∈ G, ‖coboundary j g z‖ ≤ ε) → ‖z‖ ≤ C * ε := by
  obtain ⟨γ, hγ, -, C, hC, h⟩ := exists_bound G hj
  refine ⟨C, hC, fun z ε hz => (div_le_iff₀' hC).1 (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_)⟩
  exact (div_le_iff₀' hC).2 (h z δ (((norm_nonneg _).trans (hz γ hγ)).trans_lt hδ)
    (fun g hg => (hz g hg.1).trans hδ.le) ((hz γ hγ).trans hδ.le))

def IsCocycle (G : OpenSubgroup (LocalGroup p)) (j : ℤ) (c : LocalGroup p → ℂ_[p]) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, c (g * h) = c g + cyclotomic g ^ j • act g (c h)

namespace IsCocycle
variable (hc : IsCocycle G j c)
include hc

theorem sub_coboundary (z : ℂ_[p]) : IsCocycle G j fun g => c g - coboundary j g z := fun g hg h hh => by
  simp only [hc g hg h hh, coboundary, cyclotomic_mul, mul_zpow, act_mul, map_sub, act_smul]
  module

theorem norm_sub (hg : g ∈ G) (hh : h ∈ G) : ‖c h - c g‖ = ‖c (g⁻¹ * h)‖ := by
  have := hc g hg _ (mul_mem (inv_mem hg) hh)
  rw [mul_inv_cancel_left] at this
  rw [this, add_sub_cancel_left, norm_twist]

theorem norm_coboundary_le (hH : ∀ g ∈ G.1 ⊓ towerGroup p, ‖c g‖ ≤ ε) (hg : g ∈ G) (hh : h ∈ G)
    (hε : ‖c h‖ ≤ ε) : ‖coboundary j h (c g)‖ ≤ ε := by
  refine (congrArg (‖·‖) ?_).trans_le <| norm_sub_le_of_le
    (norm_sub_le_of_le ((norm_twist j g _).trans_le hε) hε)
    ((hc.norm_sub (mul_mem hh hg) (mul_mem hg hh)).trans_le (hH _ (commutator_mem hg hh)))
  rw [hc g hg h hh, hc h hh g hg, coboundary]
  ring

variable (hcont : ContinuousOn c G)
include hcont

theorem exists_approx_tower (hε : 0 < ε) :
    ∃ z, ∀ g ∈ G.1 ⊓ towerGroup p, ‖c g - coboundary j g z‖ ≤ ε := by
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε p
  have h1 : c 1 = 0 := by simpa using hc 1 (one_mem G) 1 (one_mem G)
  obtain ⟨U, hU⟩ := eventually_nhds_one_iff.1 <|
    (hcont.continuousAt G.mem_nhds_one).norm.eventually_le_const (show ‖c 1‖ < δ by simpa [h1])
  set H := G.1 ⊓ towerGroup p
  obtain ⟨x, hxU, hx⟩ := exists_norm_euler_le (H := H) inf_le_right U
  choose! r hr hrx using fun s => (mem_conjugates (H := H) (x := x) (y := s)).1
  let w (s) : ℂ_[p] := euler H x s
  have hw : ∑ s ∈ conjugates H x, w s = 1 := by
    simp only [w, PadicComplex.coe_eq, ← map_sum, sum_euler, map_one]
  refine ⟨-∑ s ∈ conjugates H x, w s * c (r s), fun g hg => ?_⟩
  have : c g - coboundary j g (-∑ s ∈ conjugates H x, w s * c (r s)) =
      ∑ s ∈ conjugates H x, w (g s) * (c (g * r s) - c (r (g s))) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [sum_conjugates hg fun s => w s * c (r s), coboundary_of_mem hg.2, map_neg, neg_sub_neg,
      sub_sub_eq_add_sub, sub_left_inj, ← one_mul (c g), ← hw, ← sum_conjugates hg w, sum_mul, map_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    simp [hc g hg.1 _ (hr s hs).1, show cyclotomic g = 1 from hg.2, w, conj_euler hg, mul_add]
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun s hs => ?_
  have hgs := conj_mem_conjugates hg hs
  rw [norm_mul, hc.norm_sub (hr _ hgs).1 (mul_mem hg (hr s hs)).1]
  refine (mul_le_mul ?_ (hU _ (hxU _ ?_)) (norm_nonneg _) p.cast_nonneg).trans hlt.le
  · rwa [PadicComplex.norm_extends, ← hrx _ hgs, ← conj_euler (hr _ hgs), norm_conj]
  · exact (AlgEquiv.symm_apply_eq _).2 ((congrArg g (hrx s hs)).trans (hrx _ hgs).symm)

theorem exists_approx (hj : j ≠ 0) (hε : 0 < ε) : ∃ z, ∀ g ∈ G, ‖c g - coboundary j g z‖ ≤ ε := by
  obtain ⟨γ, hγ, hne, C, -, hC⟩ := exists_bound G hj
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε (C * p ^ 2)
  have hle := le_prime_sq_mul (p := p) hδ.le
  obtain ⟨z, hz⟩ := hc.exists_approx_tower hcont hδ
  obtain ⟨x, hx, hfix⟩ := exists_algebraic_fixed_near (c γ - coboundary j γ z) hδ
  obtain ⟨y, hy, rfl⟩ := exists_twist_sub_eq (G := G) (fun g hg => hfix g <| by
    rw [← coboundary_of_mem (j := j) hg.2]
    exact (hc.sub_coboundary z).norm_coboundary_le hz hγ hg.1 (hz g hg)) hγ hne
  rw [← coboundary_coe, sub_sub, ← coboundary_add] at hx
  have hH (g) (hg : g ∈ G.1 ⊓ towerGroup p) : ‖c g - coboundary j g (z + y)‖ ≤ p ^ 2 * δ := by
    rw [coboundary_add, coboundary_of_mem hg.2 y, act_coe, hy g hg, sub_self, add_zero]
    exact (hz g hg).trans hle
  have hc' := hc.sub_coboundary (z + y)
  rw [mul_assoc] at hlt
  exact ⟨z + y, fun g hg => (hC _ _ (hδ.trans_le hle)
    (fun h hh => hc'.norm_coboundary_le hH hg hh.1 (hH h hh))
    (hc'.norm_coboundary_le hH hg hγ hx)).trans hlt.le⟩

theorem exists_eq_coboundary (hj : j ≠ 0) : ∃ z, ∀ g ∈ G, c g = coboundary j g z := by
  obtain ⟨C, -, hC⟩ := exists_norm_le G hj
  obtain ⟨ε, hanti, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose z hz using fun n => hc.exists_approx hcont hj (hε n)
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0' (C * ε ·) (fun n m h => ?_) (by simpa using hlim.const_mul C)
    refine (dist_eq_norm _ _).trans_le (hC _ _ fun g hg => ?_)
    simpa [coboundary_sub] using norm_sub_le_of_le ((hz m g hg).trans (hanti.antitone h)) (hz n g hg)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, fun g hg => sub_eq_zero.1 (tendsto_nhds_unique ?_ (squeeze_zero_norm (hz · g hg) hlim))⟩
  exact (((((continuous_act g).tendsto w).comp hw).const_smul (cyclotomic g ^ j)).sub hw).const_sub _

end IsCocycle
end Tate

open Tate in
theorem axSenTate (p : ℕ) [Fact p.Prime] : AxSenTate p where
  invariants := exists_eq_coe
  twisted G j z hj hz := by
    obtain ⟨C, -, hC⟩ := exists_norm_le G hj
    simpa using hC z 0 fun g hg => by simp [coboundary, hz g hg]
  cocycle _ _ _ hj hcont hc := IsCocycle.exists_eq_coboundary hc hcont hj
  closedRange G j := by
    rcases ne_or_eq j 0 with hj | rfl
    · obtain ⟨C, hC, h⟩ := exists_norm_le G hj
      exact ⟨C, hC, fun z ε hz => ⟨0, by simp, by simpa using h z ε hz⟩⟩
    simp only [zpow_zero, one_smul]
    refine ⟨p ^ 2, pow_pos (zero_lt_one.trans (one_lt_prime p)) 2, fun z ε hz => ?_⟩
    rcases ((norm_nonneg _).trans (hz 1 (one_mem G))).eq_or_lt with rfl | hε
    · exact ⟨z, by simpa [sub_eq_zero] using hz, by simp⟩
    obtain ⟨y, hy, hfix⟩ := exists_algebraic_fixed_near z hε
    exact ⟨y, fun g hg => by rw [act_coe, hfix g (hz g hg)], hy⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
