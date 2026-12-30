import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.LogarithmLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.QuotientStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.GenericVariables
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.De MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

theorem r2_dual (k : Fin g) (hk : B.c k ≠ 0) : ∃ la : Fin B.h → ℂ_[p],
    (∀ k', ∑ l, la l * B.c k' l = if k' = k then 1 else 0) ∧ ∀ i, ∑ l, la l * B.b i l = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Finsupp.lapply (Sum.inl ⟨k, hk⟩)).comp B.ind.repr)
  have h1 : ∀ x : Fin B.h → ℂ_[p], ∑ l, φ (Pi.single l 1) * x l = φ x := fun x => by
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show Pi.single l (x l) = x l • (Pi.single l 1 : Fin B.h → ℂ_[p]) by rw [← Pi.single_smul]; simp,
      map_smul, smul_eq_mul, mul_comm]
  have h2 : ∀ z, φ (Sum.elim (fun k : {k : Fin g // B.c k ≠ 0} => B.c k) B.b z) =
      if z = Sum.inl ⟨k, hk⟩ then 1 else 0 := fun z => by
    have := LinearMap.congr_fun hφ ⟨_, Submodule.subset_span ⟨z, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at this
    rw [this, B.ind.repr_eq_single z _ rfl, Finsupp.single_apply]
  refine ⟨fun l => φ (Pi.single l 1), fun k' => ?_, fun i => ?_⟩
  · rw [h1]
    by_cases h0 : B.c k' = 0
    · rw [h0, map_zero, if_neg]; rintro rfl; exact hk h0
    · have := h2 (Sum.inl ⟨k', h0⟩)
      simpa using this
  · rw [h1]; simpa using h2 (Sum.inr i)

theorem beta_eq_sum_basis_values (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i a = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * B.β i (Pi.single l 1) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change ∑ k, G.θ k * G.io (form (B.c k) a) = ∑ l, _ * ∑ k, G.θ k * G.io (form (B.c k) (Pi.single l 1))
    simp only [form_pi_single_one₂]
    simp only [form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  · change G.io (form (B.b i) a) = ∑ l, _ * G.io (form (B.b i) (Pi.single l 1))
    simp only [form_pi_single_one₂]
    simp only [form, map_sum, map_mul]

theorem exists_groupRing_approx_theta_mul_X (k : Fin g) (hk : B.c k ≠ 0) (F : Set G.CC) (hF : Set.range G.io ⊆ F) {r : Fin (m + 1) → ℝ}
    (hr : ∀ i, 0 ≤ r i) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Z ∈ GroupRingImage₂ B.β F (pA p B.h n), HasGaussNormLe r (Z - C (G.θ k) * X 0) η := by
  obtain ⟨la, h1, h2⟩ := r2_dual B k hk
  have hη' : ∀ l, 0 < η / (‖la l‖ + 1) := fun l => by positivity
  choose N hN using fun l => r2_log (W71.Fn.fn_padic G.io G.io_norm) G.norm_p hr
    (fun i => B.β i (Pi.single l 1)) (hη' l)
  set M := n + ∑ l, N l with hM
  have hsum : ∑ l, C (G.io (la l)) * r2_lin (fun i => B.β i (Pi.single l 1)) = (C (G.θ k) * X 0 : PS m G.CC) := by
    simp only [r2_lin, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, Fin.sum_univ_succ]
    simp only [← Finset.sum_mul, ← map_sum]
    have e0 : ∑ l, G.io (la l) * B.β 0 (Pi.single l 1) = G.θ k := by
      change ∑ l, G.io (la l) * ∑ k', G.θ k' * G.io (form (B.c k') (Pi.single l 1)) = _
      simp only [form_pi_single_one₂, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k', ∑ l, G.io (la l) * (G.θ k' * G.io (B.c k' l)) = G.θ k' * G.io (∑ l, la l * B.c k' l) := fun k' => by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      simp only [this, h1]
      rw [Finset.sum_eq_single k] <;> simp +contextual
    have e1 : ∀ i : Fin m, ∑ l, G.io (la l) * B.β i.succ (Pi.single l 1) = 0 := fun i => by
      change ∑ l, G.io (la l) * G.io (form (B.b i) (Pi.single l 1)) = _
      simp only [form_pi_single_one₂, ← map_mul, ← map_sum, h2, map_zero]
    simp [e0, e1]
  have hbr : ∀ l, br B.β ((p : ℤ_[p]) ^ M • Pi.single l 1) =
      ex ((p : G.CC) ^ M • fun i => B.β i (Pi.single l 1)) := fun l => by
    unfold br
    congr 1
    funext i
    rw [beta_eq_sum_basis_values, Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨∑ l, C (G.io (la l)) * (C ((p : G.CC) ^ M)⁻¹ * (br B.β ((p : ℤ_[p]) ^ M • Pi.single l 1) - 1)),
    Subring.sum_mem _ fun l _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨_, hF ⟨_, rfl⟩, rfl⟩))
      (Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨_, hF ⟨((p : ℂ_[p]) ^ M)⁻¹, by simp⟩, rfl⟩))
        (Subring.sub_mem _ (Subring.subset_closure (Or.inr ⟨_, fun j => ?_, rfl⟩)) (Subring.one_mem _))), ?_⟩
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [← hsum, ← Finset.sum_sub_distrib]
    refine gaussLe_sum hr _ _ hη.le fun l _ => ?_
    rw [← mul_sub, hbr]
    refine gaussLe_mono (gaussLe_mul hr (gaussLe_C _) (hN l M ?_)) ?_
    · exact le_add_left (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    · rw [G.io_norm, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (la l)]

theorem thetaApproxByQuotient_holds : ThetaApproxByQuotient p := by
  intro g m G B k0 hk0 r ν hG hN k j ε hε
  have hr0 : ∀ i, 0 < r i := fun i => (hG i).1
  have hr : ∀ i, 0 ≤ r i := fun i => (hr0 i).le
  have hβ := beta_add_of_lin G.io (beta_eq_sum_basis_values B)
  have hβ0 := additiveForm_apply_zero hβ
  have hLe : ∀ f K, HasGaussNormLe r f K → f ∈ CharacterSumFunctions B.β Set.univ r ∧ ν f ≤ K := fun f K h =>
    ⟨⟨K, DLe_of_Le_of_zero_mem hβ0 (Set.mem_univ _) h⟩, hN.2.1 f K (Le_nonneg hr h) (DLe_of_Le_of_zero_mem hβ0 (Set.mem_univ _) h)⟩
  have hpos : ∀ f ∈ CharacterSumFunctions B.β Set.univ r, f ≠ 0 → 0 < ν f := fun f hf h0 => by
    refine lt_of_le_of_ne (hN.1 f hf).1 fun h => h0 ?_
    obtain ⟨C0, hC⟩ := hN.2.2
    have := hC f hf
    rw [← h, mul_zero] at this
    exact eq_zero_of_HLe hr0 le_rfl (HLe_of_DLe_same_forms this)
  have hθ : ∀ k', (k' = k0 ∨ B.c k' = 0) → (C (G.θ k') : PS m G.CC) ∈ GroupRingImage₂ B.β (quotientCoefficientGenerators p B k0) (pA p B.h k) :=
    fun k' h => Subring.subset_closure (Or.inl ⟨_, Or.inr ⟨k', h, rfl⟩, rfl⟩)
  by_cases hj : B.c j = 0
  · have h1 := hpos 1 (hLe _ _ (gaussLe_one₂ r)).1 one_ne_zero
    refine ⟨1, Subring.one_mem _, _, hθ j (Or.inr hj), h1, ?_⟩
    rw [mul_one, sub_self]
    exact (hLe _ _ (gaussLe_zero r le_rfl)).2.trans (by positivity)
  have hX : HasGaussNormLe r (C (G.θ k0) * X 0 : PS m G.CC) (‖G.θ k0‖ * r 0) := gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr 0)
  have hθ1 : ∀ k', ‖G.θ k'‖ = 1 := fun k' => Tr.tr_norm_θ G k'
  have ha : 0 < ν (C (G.θ k0) * X 0) := hpos _ (hLe _ _ hX).1 (mul_ne_zero (fun h => by
    have := congrArg constantCoeff h
    simp only [constantCoeff_C, map_zero] at this
    have h2 := hθ1 k0
    rw [this, norm_zero] at h2
    exact zero_ne_one h2) (mvPowerSeries_X_ne_zero₂ 0))
  set a := ν (C (G.θ k0) * X 0) with hadef
  have hη : 0 < min (a / 2) (ε * a) := lt_min (half_pos ha) (mul_pos hε ha)
  obtain ⟨v, hv, hv2⟩ := exists_groupRing_approx_theta_mul_X B k0 hk0 (quotientCoefficientGenerators p B k0) Set.subset_union_left hr k hη
  obtain ⟨z, hz, hz2⟩ := exists_groupRing_approx_theta_mul_X B j hj (quotientCoefficientGenerators p B k0) Set.subset_union_left hr k hη
  have hvH : v ∈ CharacterSumFunctions B.β Set.univ r := by
    have := (hLe _ _ (gaussLe_add hr hv2 hX)).1
    rwa [sub_add_cancel] at this
  have hva : a ≤ ν v := by
    have h1 := ((hN.1 v hvH).2 _ (hLe _ _ (gaussLe_neg hv2)).1).2
    rw [show v + -(v - C (G.θ k0) * X 0) = C (G.θ k0) * X 0 by ring] at h1
    rcases le_max_iff.1 h1 with h | h
    · exact h
    · have := (hLe _ _ (gaussLe_neg hv2)).2
      have := min_le_left (a / 2) (ε * a)
      linarith
  refine ⟨v, hv, C (G.θ k0) * z, Subring.mul_mem _ (hθ k0 (Or.inl rfl)) hz, ha.trans_le hva, ?_⟩
  have e : C (G.θ j) * v - C (G.θ k0) * z =
      C (G.θ j) * (v - C (G.θ k0) * X 0) - C (G.θ k0) * (z - C (G.θ j) * X 0) := by ring
  have h3 := (hLe _ _ (gaussLe_sub hr (gaussLe_mul hr (gaussLe_C (G.θ j)) hv2) (gaussLe_mul hr (gaussLe_C (G.θ k0)) hz2))).2
  rw [e]
  refine h3.trans ?_
  rw [hθ1, hθ1, one_mul, max_self]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hva hε.le)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
