import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.TwistsAndScalings

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r r' : Fin (m + 1) → ℝ}
  {ν ν' : PS m CC → ℝ}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem nu_bound (hν : IsMultiplicativeSpectralNorm β r ν) :
    ∃ C : ℝ, ∀ f ∈ CharacterSumFunctions β Set.univ r, 0 ≤ C * ν f ∧ DLe β Set.univ r f (C * ν f) := by
  obtain ⟨C, hC⟩ := hν.2.2
  exact ⟨|C|, fun f hf => ⟨mul_nonneg (abs_nonneg C) (hν.1 f hf).1,
    DLe_mono_bound₂ (hC f hf) (mul_le_mul_of_nonneg_right (le_abs_self C) (hν.1 f hf).1)⟩⟩

theorem mul_mem_characterSumFunctions_univ (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) :
    ∀ f ∈ CharacterSumFunctions β Set.univ r, ∀ g ∈ CharacterSumFunctions β Set.univ r, f * g ∈ CharacterSumFunctions β Set.univ r :=
  fun _ hf _ hg => (characterSumSubring₂ hr hβ ⊤).mul_mem hf hg

theorem multiplicativeSpectralNorm_le (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hν : IsMultiplicativeSpectralNorm β r ν)
    (hν' : IsMultiplicativeSpectralNorm β r ν') : ∀ f ∈ CharacterSumFunctions β Set.univ r, ν' f ≤ ν f := by
  obtain ⟨C, hC⟩ := nu_bound hν
  exact nu_cmp _ (mul_mem_characterSumFunctions_univ hr hβ) (fun f hf => (hν.1 f hf).1) (fun f hf g hg => ((hν.1 f hf).2 g hg).1)
    (fun f hf g hg => ((hν'.1 f hf).2 g hg).1) (C := C) fun f hf => hν'.2.1 f _ (hC f hf).1 (hC f hf).2

theorem multiplicativeSpectralNorm_unique (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hν : IsMultiplicativeSpectralNorm β r ν)
    (hν' : IsMultiplicativeSpectralNorm β r ν') : ∀ f ∈ CharacterSumFunctions β Set.univ r, ν' f = ν f :=
  fun f hf => le_antisymm (multiplicativeSpectralNorm_le hr hβ hν hν' f hf) (multiplicativeSpectralNorm_le hr hβ hν' hν f hf)

theorem multiplicativeSpectralNorm_eq_gaussNorm (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hG : Gen β r) (hν : IsMultiplicativeSpectralNorm β r ν)
    (f : PS m CC) (hf : IsRestricted r f) : ν f = polyradiusGaussNorm r f := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hD : ∀ f : PS m CC, IsRestricted r f → DLe β Set.univ r f (polyradiusGaussNorm r f) := fun f hf =>
    DLe_of_Le_of_zero_mem (additiveForm_apply_zero (beta_add_of_lin io lin)) (Set.mem_univ _) (nu_Le_gauss hf)
  refine le_antisymm (hν.2.1 f _ (polyradiusGaussNorm_nonneg r f) (hD f hf)) ?_
  obtain ⟨C, hC⟩ := nu_bound hν
  exact nu_cmp {f : PS m CC | IsRestricted r f} (fun f hf g hg => isRestricted.mul r hf hg)
    (fun f hf => (hν.1 f ⟨_, hD f hf⟩).1) (fun f hf g hg => ((hν.1 f ⟨_, hD f hf⟩).2 g ⟨_, hD g hg⟩).1)
    (fun f hf g hg => polyradiusGaussNorm_mul (fun i => (hG i).1) hf hg) (C := C)
    (fun f hf => nu_gauss_le hr (Le_of_HLe_of_isRestricted hio lin hG hf (hC f ⟨_, hD f hf⟩).1
      (HLe_of_DLe_same_forms (hC f ⟨_, hD f hf⟩).2))) f hf

theorem eq_zero_of_multiplicativeSpectralNorm_eq_zero (hr : ∀ i, 0 < r i) (hν : IsMultiplicativeSpectralNorm β r ν) (f : PS m CC) (hf : f ∈ CharacterSumFunctions β Set.univ r)
    (h0 : ν f = 0) : f = 0 := by
  obtain ⟨C, hC⟩ := hν.2.2
  exact eq_zero_of_HLe hr (by rw [h0, mul_zero]) (HLe_of_DLe_same_forms (hC f hf))

theorem multiplicativeSpectralNorm_bracket (hr : ∀ i, 0 < r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hν : IsMultiplicativeSpectralNorm β r ν)
    (a : Fin h → ℤ_[p]) : ν (br β a) = 1 := by
  have hm : ∀ a, br β a ∈ CharacterSumFunctions β Set.univ r := fun a => bracket_mem_characterSumFunctions (Set.mem_univ a)
  have hle : ∀ a, ν (br β a) ≤ 1 := fun a => hν.2.1 _ 1 zero_le_one (by
    have := DLe_bracket_mul (β := β) (Set.mem_univ a) (gaussLe_one₂ r)
    rwa [mul_one] at this)
  have h0 : ν (br β 0) = 1 := by
    have e := ((hν.1 _ (hm 0)).2 _ (hm 0)).1
    rw [bracket_mul_bracket hβ, add_zero] at e
    have hne : ν (br β 0) ≠ 0 := fun h0 => by
      have := eq_zero_of_multiplicativeSpectralNorm_eq_zero hr hν _ (hm 0) h0
      rw [bracket_zero_eq_one (additiveForm_apply_zero hβ)] at this
      exact one_ne_zero this
    exact (mul_left_cancel₀ hne (by rw [mul_one]; exact e)).symm
  have e := ((hν.1 _ (hm a)).2 _ (hm (-a))).1
  rw [bracket_mul_bracket hβ, add_neg_cancel, h0] at e
  have := hle a
  have := hle (-a)
  have := (hν.1 _ (hm a)).1
  nlinarith

omit [IsUltrametricDist CC] [CharZero CC] in
theorem multiplicativeSpectralNorm_comp_ringHom (hν : IsMultiplicativeSpectralNorm β r ν) (φ : PS m CC →+* PS m CC)
    (h1 : ∀ f K, 0 ≤ K → DLe β Set.univ r' f K → DLe β Set.univ r (φ f) K)
    (h2 : ∀ f ∈ CharacterSumFunctions β Set.univ r', ∀ K, 0 ≤ K → DLe β Set.univ r (φ f) K → DLe β Set.univ r' f K) :
    (∀ f ∈ CharacterSumFunctions β Set.univ r', φ f ∈ CharacterSumFunctions β Set.univ r) ∧ IsMultiplicativeSpectralNorm β r' fun f => ν (φ f) := by
  have hm : ∀ f ∈ CharacterSumFunctions β Set.univ r', φ f ∈ CharacterSumFunctions β Set.univ r := fun f ⟨K, hK⟩ =>
    ⟨_, h1 f _ (le_max_right K 0) (DLe_max_zero hK)⟩
  obtain ⟨C, hC⟩ := nu_bound hν
  refine ⟨hm, fun f hf => ⟨(hν.1 _ (hm f hf)).1, fun g hg => ?_⟩,
    fun f K hK hf => hν.2.1 _ K hK (h1 f K hK hf),
    C, fun f hf => h2 f hf _ (hC _ (hm f hf)).1 (hC _ (hm f hf)).2⟩
  simp only [map_mul, map_add]
  exact (hν.1 _ (hm f hf)).2 _ (hm g hg)

theorem multiplicativeSpectralNorm_twist (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hν : IsMultiplicativeSpectralNorm β r ν)
    (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (q : (Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p])) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (hu : ∀ i, ‖u i‖ = 1) (hq : ∀ i a, β i (q a) = u i * γ (β i a)) :
    ∀ f ∈ CharacterSumFunctions β Set.univ r, tw (γ : CC →+* CC) u f ∈ CharacterSumFunctions β Set.univ r ∧ ν (tw (γ : CC →+* CC) u f) = ν f := by
  have hγ' : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by rw [← hγ, γ.apply_symm_apply]
  have hne : ∀ i, γ.symm (u i) ≠ 0 := fun i => by rw [← norm_pos_iff, hγ', hu]; exact one_pos
  obtain ⟨a1, a2⟩ := multiplicativeSpectralNorm_comp_ringHom (r' := r) hν (seriesTwistRingHom (γ : CC →+* CC) u)
    (fun f K hK hf => DLe_twist (γ := (γ : CC →+* CC)) hr hγ (fun i => by rw [hu, mul_one]) q hq hK hf)
    (fun f _ K hK hf => by
      have := DLe_twist (γ := (γ.symm : CC →+* CC)) (u := fun i => (γ.symm (u i))⁻¹) hr hγ'
        (fun i => by rw [norm_inv, hγ', hu, inv_one, mul_one]) q.symm (fun i a => by
          have := hq i (q.symm a)
          rw [q.apply_symm_apply] at this
          show _ = (γ.symm (u i))⁻¹ * γ.symm (β i a)
          rw [this, map_mul, γ.symm_apply_apply, inv_mul_cancel_left₀ (hne i)]) hK hf
      rwa [seriesTwistRingHom_apply, nu_tw_tw (γ := (γ : CC →+* CC)) (γ' := (γ.symm : CC →+* CC))
        (u := u) (u' := fun i => (γ.symm (u i))⁻¹)
        γ.symm_apply_apply fun i => inv_mul_cancel₀ (hne i)] at this)
  exact fun f hf => ⟨a1 f hf, multiplicativeSpectralNorm_unique hr hβ hν a2 f hf⟩

theorem multiplicativeSpectralNorm_comp_scale (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (k : ℕ) (hG : Gen β (pr p k r'))
    (hG' : Gen β r') (hν : IsMultiplicativeSpectralNorm β (pr p k r') ν) : IsMultiplicativeSpectralNorm β r' fun f => ν (sc p k f) :=
  (multiplicativeSpectralNorm_comp_ringHom hν (seriesTwistRingHom (RingHom.id CC) fun _ => (p : CC) ^ k)
    (fun _ _ hK hf => DLe_scale hio lin k (fun i => (hG i).1.le) hK hf)
    (fun _ hf _ hK hD => DLe_of_HLe_sublattice hio lin hG' (fun _ x => ⟨x, rfl⟩) hf hK
      (HLe_of_HLe_scale hio lin k (fun i => (hG' i).1.le) hG (mem_Hl_of_mem_characterSumFunctions hf) (HLe_of_DLe_same_forms hD)))).2

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
