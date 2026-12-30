import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.SeparationOnLines

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem holomorphicValues_of_discFunctionProperties (hF : FunAuxiliaryStatement p) : HolomorphicTorsionValues p := by
  intro g h N G β x ρ aa gg φ w hβ hinj hN ⟨m, hm⟩ _ hφ haa hval hg0 ⟨A, w0, m0, mm, hA0, hm0, hmm, e1, e2, hA⟩
  have hFF := hF G.CC G.io h β G.io_norm hβ
  have hb0 : β 0 = 0 := by rw [hβ]; simp
  choose j x' hx hA using hA
  let π : Fin N → (Fin h → ℤ_[p]) →+ (Fin h → ℤ_[p]) := fun i =>
    ⟨⟨fun a => a (j i) • x' i, by simp⟩, fun a b => by simp [add_smul]⟩
  have hβ' : ∀ i a, β (π i a) = ∑ k, G.io (GaussFieldAbelConverse.zc p (a k)) * β (π i (Pi.single k 1)) := fun i a => by
    change β (a (j i) • x' i) = ∑ k, G.io (GaussFieldAbelConverse.zc p (a k)) * β ((Pi.single k 1 : Fin h → ℤ_[p]) (j i) • x' i)
    rw [Finset.sum_eq_single (j i) (fun k _ hk => by simp [Pi.single_eq_of_ne' hk, hb0]) (by simp),
      linear_beta_map_smul hβ]
    simp
  have hA' : ∀ i, Hol (fun a => β (π i a)) (A i) := fun i =>
    hv_int hF G.io G.io_norm G.norm_p (hβ' i) (hv_int hF G.io G.io_norm G.norm_p (hβ' i) (hA i))
  have hAH : ∀ i, Hol β (A i) := fun i => hol_of_hol_comp (π i) (hA' i)
  have tors : ∀ ψ : AddChar (Fin h → ℤ_[p]) G.CC, (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) → Tors β ψ := fun ψ hψ =>
    ⟨hψ, fun a ha => by rw [hinj a ha, AddChar.map_zero_eq_one]⟩
  have vA : ∀ i ψ, Tors β ψ → val β ψ (A i) = val (fun a => β (π i a)) (ψ.compAddMonoidHom (π i)) (A i) :=
    fun i ψ hψ => valAt_eq_valAt_comp (π i) (hA' i) (fun _ => rfl) ((hFF.2.1 ψ hψ).2.1 _ (hAH i))
      (((hF G.CC G.io h _ G.io_norm (hβ' i)).2.1 (ψ.compAddMonoidHom (π i))
        ⟨hψ.1.imp fun n hn a => hn _, fun a ha => hψ.2 _ ha⟩).2.1 _ (hA' i))
  have hC : ∀ c : G.CC, Hol β (C c) := fun c r _ => holR_conv hb0 (conv_powerSeries_C r c)
  have hX : Hol β (X : PowerSeries G.CC) := fun r _ => holR_conv hb0 (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [coeff_X, if_neg (by omega), norm_zero, zero_mul]))
  have hadd : ∀ f f', Hol β f → Hol β f' → Hol β (f + f') := fun f f' a b r hr => (hFF.1 r hr _ _ (a r hr) (b r hr)).1
  have hmul : ∀ f f', Hol β f → Hol β f' → Hol β (f * f') := fun f f' a b r hr => (hFF.1 r hr _ _ (a r hr) (b r hr)).2.1
  have hsum : ∀ (f : Fin N → PowerSeries G.CC), (∀ i, Hol β (f i)) → ∀ s : Finset (Fin N), Hol β (∑ i ∈ s, f i) ∧
      ∀ ψ, Tors β ψ → val β ψ (∑ i ∈ s, f i) = ∑ i ∈ s, val β ψ (f i) := fun f hf s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using hC 0, fun ψ hψ => by simpa using (hFF.2.1 ψ hψ).2.2.2.1 0⟩
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨hadd _ _ (hf a) ih.1, fun ψ hψ => by rw [((hFF.2.1 ψ hψ).2.2.1 _ _ (hf a) ih.1).1, ih.2 ψ hψ]⟩
  have vX : ∀ f, Hol β f → ∀ ψ, Tors β ψ → val β ψ (X * f) = 0 := fun f hf ψ hψ => by
    rw [((hFF.2.1 ψ hψ).2.2.1 _ _ hX hf).2, (hFF.2.1 ψ hψ).2.2.2.2.1, zero_mul]
  have v1 : ∀ f, Hol β f → val β 1 f = constantCoeff f := hFF.2.2.2.2.1
  have s1 : ∀ ψ, Tors β ψ → w + ∑ i, φ i (ψ (x i)) - (p : G.CC)⁻¹ * (w + ∑ i, φ i ((ψ ^ p) (x i))) =
      w0 + ∑ i, val β ψ (A i) := fun ψ hψ => by
    rw [← hval ψ hψ, ← hval _ (tors_pow_prime hψ), ← (hol_omf_and_val_omf hF G.io G.io_norm G.norm_p hβ haa hψ).2, e1,
      ((hFF.2.1 ψ hψ).2.2.1 _ _ (hadd _ _ (hC _) (hmul _ _ hX hm0)) (hsum A hAH _).1).1,
      ((hFF.2.1 ψ hψ).2.2.1 _ _ (hC _) (hmul _ _ hX hm0)).1, vX _ hm0 ψ hψ, (hFF.2.1 ψ hψ).2.2.2.1,
      (hsum A hAH _).2 ψ hψ, add_zero]
  have s0 := s1 1 (tors 1 ⟨0, fun a => by simp⟩)
  simp only [one_pow, AddChar.one_apply, hφ, v1 _ (hAH _), hA0, Finset.sum_const_zero, add_zero] at s0
  have vA' : ∀ (i : Fin N) (ψ : AddChar (Fin h → ℤ_[p]) G.CC), (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) →
      val β ψ (A i) - φ i (ψ (x i)) + (p : G.CC)⁻¹ * φ i ((ψ ^ p) (x i)) = 0 := by
    refine line_functions_eq_zero_of_sum_eq_zero hN x x' (fun i => x i (j i)) hx m hm
      (fun i ψ => val β ψ (A i) - φ i (ψ (x i)) + (p : G.CC)⁻¹ * φ i ((ψ ^ p) (x i))) (fun i => ?_)
      (fun i ψ ψ' h1 h2 h3 => ?_) fun ψ hψ => ?_
    · simp [hφ, v1 _ (hAH _), hA0]
    · have h4 : ψ (x i) = ψ' (x i) := by rw [hx i]; exact h3 _
      have h5 : ψ.compAddMonoidHom (π i) = ψ'.compAddMonoidHom (π i) := AddChar.ext _ _ fun a => h3 _
      simp only [AddChar.pow_apply, vA i ψ (tors ψ h1), vA i ψ' (tors ψ' h2), h4, h5]
    · have := s1 ψ (tors ψ hψ)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination s0 - this
  intro k
  have hS := hsum (fun i => C (ρ i k) * A i) (fun i => hmul _ _ (hC _) (hAH i)) Finset.univ
  have hgg : Hol β (gg k) := hol_of_hol_frobenius_difference hF G.io G.io_norm G.norm_p hβ (e2 k ▸ hadd _ _ (hmul _ _ hX (hmm k)) hS.1)
  refine ⟨hgg, fun ψ hψ => ?_⟩
  obtain ⟨n, hn⟩ := hψ.1
  induction n generalizing ψ with
  | zero =>
    obtain rfl : ψ = 1 := AddChar.ext _ _ fun a => by simpa using hn a
    simp [v1 _ hgg, hg0, hφ]
  | succ n ih =>
    have h1 := ih (ψ ^ p) (tors_pow_prime hψ) fun a => by rw [AddChar.pow_apply, ← pow_mul, ← pow_succ', hn]
    have h2 := (hol_omf_and_val_omf hF G.io G.io_norm G.norm_p hβ hgg hψ).2
    rw [e2, ((hFF.2.1 ψ hψ).2.2.1 _ _ (hmul _ _ hX (hmm k)) hS.1).1, vX _ (hmm k) ψ hψ, hS.2 ψ hψ, h1,
      Finset.mul_sum, zero_add, eq_sub_iff_add_eq, ← Finset.sum_add_distrib] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [((hFF.2.1 ψ hψ).2.2.1 _ _ (hC _) (hAH i)).2, (hFF.2.1 ψ hψ).2.2.2.1]
    linear_combination ρ i k * vA' i ψ hψ.1
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
