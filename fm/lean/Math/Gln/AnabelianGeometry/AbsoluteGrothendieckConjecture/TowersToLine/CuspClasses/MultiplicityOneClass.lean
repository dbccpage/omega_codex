import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_theta_eq_one₂ {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : ‖G.θ j‖ = 1 := by
  have h := G.gauss (MvPolynomial.X j)
  rw [MvPolynomial.eval₂_X] at h
  rw [h, mvPolynomialGaussNorm, MvPolynomial.support_X]
  simp [MvPolynomial.coeff_X]

theorem algebraicIndependent_theta_over_constants {g : ℕ} (G : GaussField₂ p g) {k : Type} [Field k] [Algebra k G.CC]
    (hk : ∀ c : k, algebraMap k G.CC c ∈ G.C') : AlgebraicIndependent k G.θ := by
  classical
  let f : k →+* G.C' := (algebraMap k G.CC).codRestrict G.C' hk
  rw [algebraicIndependent_iff]
  intro P hP
  have h := G.gauss (MvPolynomial.map f P)
  rw [MvPolynomial.eval₂_map] at h
  have h2 : G.C'.subtype.comp f = algebraMap k G.CC := RingHom.ext fun _ => rfl
  rw [h2, ← MvPolynomial.aeval_def, hP, norm_zero, mvPolynomialGaussNorm] at h
  have h3 : MvPolynomial.map f P = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have h4 := Finset.le_sup (f := fun m => ‖(((MvPolynomial.map f P).coeff m : G.C') : G.CC)‖₊) hm
    have h5 : ((MvPolynomial.map f P).support.sup
      fun m => ‖(((MvPolynomial.map f P).coeff m : G.C') : G.CC)‖₊) = 0 := by exact_mod_cast h.symm
    rw [h5] at h4
    have h6 : (((MvPolynomial.map f P).coeff m : G.C') : G.CC) = 0 := by simpa using h4
    exact MvPolynomial.mem_support_iff.mp hm (by exact_mod_cast h6)
  exact MvPolynomial.map_injective f f.injective (by rw [h3, map_zero])

theorem norm_zc_le_one₂ (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ ≤ 1 := by
  have : ‖GaussFieldAbelConverse.zc p a‖ = ‖a‖ := by
    simp only [GaussFieldAbelConverse.zc, RingHom.comp_apply]
    rw [norm_algebraMap']
    rfl
  rw [this]
  exact a.norm_le_one

theorem form_apply_add {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a + b) = form c a + form c b := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem form_apply_neg {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form c (-a) = - form c a := by
  simp only [form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

theorem continuous_form₂ {h : ℕ} (c : Fin h → ℂ_[p]) : Continuous fun a : Fin h → ℤ_[p] => form c a := by
  unfold form
  refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
  have : Continuous (GaussFieldAbelConverse.zc p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  exact this.comp (continuous_apply i)

theorem norm_form_le₂ {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) {μ : ℝ} (h0 : 0 ≤ μ) (hc : ∀ i, ‖c i‖ ≤ μ) :
    ‖form c a‖ ≤ μ := by
  unfold form
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * μ := mul_le_mul (norm_zc_le_one₂ _) (hc i) (norm_nonneg _) zero_le_one
    _ = μ := one_mul μ

variable {X : Ctx p} {M M' : Mod X}

theorem beta_add₂ (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form_apply_add, map_add, mul_add, Finset.sum_add_distrib]

theorem beta_neg₂ (z : Pt M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [Pt.β, form_apply_neg, map_neg, mul_neg, Finset.sum_neg_distrib]

theorem continuous_gaussField_io {g : ℕ} (G : GaussField₂ p g) : Continuous G.io :=
  (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).continuous

theorem continuous_beta₂ (z : Pt M) : Continuous z.β := by
  unfold Pt.β
  exact continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_gaussField_io z.G).comp (continuous_form₂ _))

theorem eqv_beta_symm₂ (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [beta_neg₂]; ring⟩

theorem eqv_beta_trans₂ (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [beta_add₂]; ring⟩

theorem step_beta {z : Pt M} {z' : Pt M'} (s : Step z z') {μ : ℝ} (h0 : 0 ≤ μ)
    (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, norm_theta_eq_one₂, one_mul, z'.G.io_norm]
  refine norm_form_le₂ _ _ h0 (hc l ?_)
  rintro ⟨j, rfl⟩
  simp at hl

open Classical in
theorem eta_eq_of_over_multiplicity_one_class (hcl : ClassesOfPoint p) {z : Pt M} {z' : Pt M'} (s : Step z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) (XX : Finset z'.G.CC) (hX : z'.Reps XX) (x1 : z.G.CC) (h1 : z.m x1 = 1) (x' : z'.G.CC)
    (hx' : z'.Cl x') (κ : z.G.CC) (hκ : Eqv z.β x1 κ) (hd : ‖x' - s.φ κ‖ ≤ μ) :
    z'.eta x' = z'.eta (Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) := by
  obtain ⟨hμ, hsep, hc, hnear, hsum, -⟩ := hf
  have hm : ∀ x y, Eqv z.β x y → z.m y = z.m x := fun x y h => ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1 y h |>.1
  obtain ⟨x0, hx0, a, ha⟩ := hX.2.2 x' hx'
  have limitVector_eventually : s.Clu x0 x1 := by
    obtain ⟨κ0, hn, hd0⟩ := hnear x0 (hX.1 x0 hx0)
    have hκ' : Eqv z.β x1 (κ + z.β (-s.π a)) := eqv_beta_trans₂ z hκ ⟨_, rfl⟩
    have hcl' : z.Cl (κ + z.β (-s.π a)) := by
      unfold Pt.Cl
      rw [hm _ _ hκ', h1]
      exact one_pos
    have e1 : ‖x0 - s.φ (κ + z.β (-s.π a))‖ ≤ μ := by
      have : x0 - s.φ (κ + z.β (-s.π a)) = (x' - s.φ κ) + -(z'.β a - s.φ (z.β (s.π a))) := by
        rw [ha, beta_neg₂, map_add, map_neg]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ?_)
      rw [norm_neg]
      exact step_beta s hμ.le hc a
    have e2 : ‖κ0 - (κ + z.β (-s.π a))‖ ≤ μ := by
      rw [← s.φ_norm]
      have : s.φ (κ0 - (κ + z.β (-s.π a))) = (x0 - s.φ (κ + z.β (-s.π a))) + -(x0 - s.φ κ0) := by
        rw [map_sub]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ?_)
      rw [norm_neg]
      exact hd0
    obtain ⟨b, hb⟩ := hsep κ0 _ hn.1 hcl' e2
    obtain ⟨b', hb'⟩ := eqv_beta_trans₂ z ⟨_, hb⟩ (eqv_beta_symm₂ z hκ')
    exact ⟨κ0, b', hn, by rw [hk, pow_zero, one_smul]; exact hb'⟩
  have hs := (hsum XX hX x1 (by unfold Pt.Cl; rw [h1]; exact one_pos)).1
  rw [h1] at hs
  have he := Classical.epsilon_spec (p := fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) ⟨x0, hx0, limitVector_eventually⟩
  have heq : x0 = Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1 := by
    by_contra hne
    have hsub : ({x0, Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1} : Finset z'.G.CC) ⊆
        XX.filter fun x' => s.Clu x' x1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨hx0, limitVector_eventually⟩
      · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_filter.mpr he
    have h2 := Finset.sum_le_sum_of_subset (f := fun w => z'.m w) hsub
    rw [Finset.sum_pair hne, hs] at h2
    have h3 : 0 < z'.m x0 := hX.1 x0 hx0
    have h4 : 0 < z'.m (Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) := hX.1 _ he.1
    omega
  rw [← heq]
  exact (((hcl X M' z').2.2.2.2.2.2.1 x0).2.2.2.1 x' ⟨a, ha⟩).2

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
