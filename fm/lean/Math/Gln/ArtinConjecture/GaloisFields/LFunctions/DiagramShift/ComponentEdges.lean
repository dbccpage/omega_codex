import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.PairFactorBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma X_rpow (h : W.Ax c) (s : ℝ) : W.X i ^ s = W.T i ^ ((W.N : ℝ) * s) := by
  rw [TowerWithFamilies.X, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [h.T1 i])]

lemma X_iota (h : W.Ax c) (k : ℝ) (he : Env W c i) : W.X i ^ (k * W.ι i) = Real.exp ((W.N : ℝ) * k) := by
  rw [X_rpow h, Real.rpow_def_of_pos (by linarith [h.T1 i])]
  congr 1
  have : Real.log (W.T i) ≠ 0 := by have := he.hL; simp only [TowerWithFamilies.𝓛] at this; linarith
  simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; field_simp

lemma part_eq (h : W.Ax c) {a : B.P → ℂ} {hi : ℝ} (hs : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ hi) : part 0 hi a = a := by
  funext p
  unfold part
  split_ifs with e
  · rfl
  · by_contra h'; exact e ⟨cast_nm_pos_of_ax h.pl p, hs p (Ne.symm h')⟩

lemma leg_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (he : Env W c i) {a : B.P → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) (hσA : σ ≤ c.A)
    (hs : ∀ p, a p ≠ 0 → (nm p : ℝ) ≤ W.X i ^ σ) (hn : nsq (part 0 (W.X i ^ (c.A : ℝ)) a) ≤ W.𝓛 i)
    {M : Set B.Form} {κ : Kind B} (hk : IsAdmissibleKind W c i M κ) {t : ℝ} (ht : t ∈ rng W c i κ) {x : ℝ} (hx : 0 ≤ x) (hxy : x ≤ c.y)
    {β : ℂ} {x' : ℝ} (hβ : (β = 0 ∧ x ≤ x') ∨ (β.re = 3 * c.y ∧ 0 ≤ x')) :
    ‖pr a (sh (chG W (mv W i M κ t x)) β)‖ ≤ 4 * Real.exp (3 * σ * W.N) * W.X i ^ (σ * x') * W.𝓛 i := by
  have hX := X_one (i := i) h
  have hX0 : 0 < W.X i := by linarith
  have hn' : nsq a ≤ W.𝓛 i := by
    rwa [part_eq h fun p hp => (hs p hp).trans (Real.rpow_le_rpow_of_exponent_le hX hσA)] at hn
  have hx' : 0 ≤ x' := by rcases hβ with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
  have hi := he.hi; have hy := he.hy; have hy0 := y_pos (c := c)
  have := norm_pr_sh_chG_le h hm he (Real.one_le_rpow hX hσ) hs hn' (ξ := mv W i M κ t x) (β := β)
    (v := x' + 3 * W.ι i) (by linarith) (fun b hb => by
      have hb' := near_of_mem_mems_pt_add h he hk ht x b hb
      obtain ⟨b0, -, b2, -, b4, -⟩ := near_re he hx hxy hb'
      refine ⟨hb'.1, ?_⟩
      rw [abs_of_nonneg b0]
      rcases hβ with ⟨rfl, h'⟩ | ⟨h', -⟩
      · rw [Complex.zero_re]; linarith
      · rw [h']; linarith)
  refine this.trans_eq ?_
  rw [← Real.rpow_mul hX0.le, mul_add, Real.rpow_add hX0, show σ * (3 * W.ι i) = 3 * σ * W.ι i by ring, X_iota h _ he,
    show (W.N : ℝ) * (3 * σ) = 3 * σ * W.N by ring]
  ring

lemma mean_le (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (h61 : A6.TameDataBound) (nB : ℕ) : ∃ K, ∀ i, Env W c i → ∀ M a₀, Tame W c i nB a₀ →
    ∀ m ≤ c.R, ∀ (κ : Fin m → Kind B) (t x : Fin m → ℝ) (α : Fin m → ℂ),
    (∀ a, IsAdmissibleKind W c i M (κ a) ∧ t a ∈ rng W c i (κ a) ∧ 0 ≤ x a ∧ x a ≤ c.y ∧ 0 ≤ (α a).re ∧ (α a).re ≤ 3 * c.y) →
    ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (mv W i M (κ a) (t a) (x a))) (α a))‖ ≤ K := by
  obtain ⟨K₁, hK₁⟩ := (h61 B c W h nB).1
  obtain ⟨K₂, hK₂, -⟩ := h.a4.b41
  obtain ⟨K, hK⟩ := h.a3.l32 (|K₁| + c.R * (4 * |K₂|))
  refine ⟨K, fun i he M a₀ ha₀ m hm' κ t x α hd => (hK i).1 _ fun p => ?_⟩
  have hy := y_pos (c := c); have hty := y_eq (c := c)
  have hnm : 1 ≤ (nm p : ℝ) := by
    exact_mod_cast (by have := ((hm B.toPlaces h.pl).1 p).2.2.2; omega : 1 ≤ nm p)
  set P := (nm p : ℝ) ^ (-c.ϑ / 2)
  have hP : 0 ≤ P := by positivity
  have h0 : ‖a₀ p‖ ≤ |K₁| * P := (hK₁ i a₀ ha₀ p).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnm (by linarith)) (abs_nonneg _)))
  have h1 : ∀ a : Fin m, ‖sh (chG W (mv W i M (κ a) (t a) (x a))) (α a) p‖ ≤ 4 * |K₂| * P := by
    intro a
    obtain ⟨hk, ht, hx, hxy, hα, hα'⟩ := hd a
    have near := near_of_mem_mems_pt_add h he hk ht (x a)
    have dat : ∀ π, B.rank π ≤ c.R → ∀ w : ℂ, |w.re| ≤ 10 * c.y → ‖sh (W.dat π) w p‖ ≤ |K₂| * P := by
      intro π hπ w hw
      rw [sh_norm h.pl]
      have e : ‖W.dat π p‖ ≤ |K₂| * (nm p : ℝ) ^ (-c.ϑ) := by
        refine le_trans ?_ ((hK₂ π hπ p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        unfold TowerWithFamilies.dat off; split_ifs <;> simp
      refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
      rw [mul_assoc, ← Real.rpow_add (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnm (by linarith [neg_abs_le w.re])) (abs_nonneg _)
    have one : ∀ b ∈ kindPointMembers (mv W i M (κ a) (t a) (x a)), ‖sh (W.chg b) (α a) p‖ ≤ 2 * (|K₂| * P) := by
      intro b hb
      obtain ⟨b0, -, b2, -⟩ := near_re he hx hxy (near b hb)
      have hp := (near b hb).1
      have e : sh (W.chg b) (α a) p = sh (W.dat (B.star b.1)) (-b.2 + α a) p - sh (W.dat b.1) (b.2 + α a) p := by
        rw [← sh_sh h.pl, ← sh_sh h.pl]; simp [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := dat _ (pool_star h hp).1 (-b.2 + α a) (by rw [abs_le]; simp; constructor <;> linarith)
      have := dat _ hp.1 (b.2 + α a) (by rw [abs_le]; simp; constructor <;> linarith)
      linarith
    rcases hl : kindPointMembers (mv W i M (κ a) (t a) (x a)) with _ | ⟨b, _ | ⟨b', _ | ⟨b'', l⟩⟩⟩
    · simp [chG, TowerWithFamilies.J, hl, sh]; positivity
    · have := one b (by simp [hl])
      simp only [chG, TowerWithFamilies.J, hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith [mul_nonneg (abs_nonneg K₂) hP]
    · have e : sh (chG W (mv W i M (κ a) (t a) (x a))) (α a) p = sh (W.chg b) (α a) p + sh (W.chg b') (α a) p := by
        simp [chG, TowerWithFamilies.J, hl, sh]; ring
      rw [e]
      linarith [norm_add_le (sh (W.chg b) (α a) p) (sh (W.chg b') (α a) p), one b (by simp [hl]), one b' (by simp [hl])]
    · have := length_mems_le_two (mv W i M (κ a) (t a) (x a)); simp [hl] at this
  simp only [Pi.add_apply, Finset.sum_apply]
  refine (norm_add_le _ _).trans ((add_le_add h0 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h1 a))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≤ c.R := by exact_mod_cast hm'
  nlinarith [mul_nonneg (abs_nonneg K₂) hP]

lemma piece_edge {m r n : ℕ} (d : Dg m r n) (hv : d.Valid) (a : Fin m) {u v : Fin m} (he : (u, v) ∈ d.Edges₂)
    (hg : d.g u = d.g v) : u ∈ d.piece a ↔ v ∈ d.piece a := by
  have hne : u ≠ v := (hv.2.2 _ he).ne
  have adj : (SimpleGraph.fromRel fun x y => (x, y) ∈ d.Edges₂).Adj u v :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl he⟩
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans adj.reachable, hg ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans adj.symm.reachable, hg ▸ h2⟩

lemma log_le_eps {T : ℝ} (hT : 1 ≤ T) (n : ℕ) : Real.log T ≤ (n + 1 : ℝ) * T ^ ((n + 1 : ℝ)⁻¹) := by
  have := Real.log_le_rpow_div (show 0 ≤ T by linarith) (show 0 < (n + 1 : ℝ)⁻¹ by positivity)
  rwa [div_inv_eq_mul, mul_comm] at this

end ArtinGaloisProofs.IdlePieceBound
