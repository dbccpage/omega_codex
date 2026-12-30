import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LocalizedRing

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
  {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}

theorem mn_smul₂ (c : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : mn L (c • ψ) i j = c * mn L ψ i j := by
  simp only [mn, Pi.smul_apply, smul_eq_mul]; ring

theorem smul_eq_C_smul_fractionVector (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) : c • ψ = (ik (C c) : LeafSeriesFractionField m CC) • ψ := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply CC (PS m CC) (LeafSeriesFractionField m CC)]
  rfl

theorem exists_end_eq_nabla_and_aeval_eq (L : LeafModule₂ p CC m h R f) : ∃ A : Module.End CC (Fin R → LeafSeriesFractionField m CC), (∀ ψ, A ψ = L.na ψ) ∧
    (∀ P ψ, Polynomial.aeval A P ψ = L.pol P ψ) := by
  let A : Module.End CC (Fin R → LeafSeriesFractionField m CC) :=
    { toFun := L.na
      map_add' := nabla_row_add L
      map_smul' := fun c ψ => by simp only [smul_eq_C_smul_fractionVector, nabla_const_smul, RingHom.id_apply] }
  refine ⟨A, fun _ => rfl, fun P ψ => ?_⟩
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, hP, hQ, connectionPolynomial_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, connectionPolynomial_monomial, ← Algebra.smul_def, LinearMap.smul_apply, smul_eq_C_smul_fractionVector,
      Module.End.pow_apply]
    rfl

variable [IsUltrametricDist CC] [CharZero CC]

theorem exists_leaf_bound_constant (H : StD L r hh U) : ∃ C : ℝ, 0 ≤ C ∧ (∀ x K, NLe L.β r x K → NLe L.β r (EulerDerivationFractionField L.w x) (C * K)) ∧
      ∀ ψ K, (L.Bd r ψ K → L.Bd r (L.na ψ) (C * K) ∧ ∀ j, NLe L.β r (nr L hh ψ j) (C * K)) ∧
        ((∀ j, NLe L.β r (ψ j) K) → L.Bd r ψ (C * K) ∧ ∀ j, NLe L.β r (pj L U ψ j) (C * K)) := by
  have G := H.rg
  obtain ⟨C0, hC1, hC⟩ := exists_NLe_EK G L.w H.w0
  obtain ⟨K1, k1, h1⟩ := exists_uniform_localizedNormLe G (fun x : Fin R × Fin R => ik (L.T x.1 x.2)) fun _ => OS_ik_of_mem_Hl (H.holT _ _)
  obtain ⟨K2, k2, h2⟩ := exists_uniform_localizedNormLe G (fun x => ik (L.d x)) fun _ => OS_ik_of_mem_Hl (H.hold _)
  obtain ⟨K3, k3, h3⟩ := exists_uniform_localizedNormLe G (fun x : Fin f × Fin R => ik (L.ρ x.1 x.2)) fun _ => OS_ik_of_mem_Hl (H.holρ _ _)
  obtain ⟨K4, k4, h4⟩ := exists_uniform_localizedNormLe G (fun x => ik (hh x)) fun _ => OS_ik_of_mem_Hl (H.coeffHolomorphic _)
  obtain ⟨K5, k5, h5⟩ := exists_uniform_localizedNormLe G (fun x : Fin f × Fin R => ik (U x.1 x.2)) fun _ => OS_ik_of_mem_Hl (H.holU _ _)
  have k6 : 0 < (r 0)⁻¹ := inv_pos.2 (G.gen 0).1
  obtain ⟨D, hD⟩ : ∃ D, D = C0 + K1 + K2 + K3 + K4 + K5 + (r 0)⁻¹ := ⟨_, rfl⟩
  have hu : ∀ {x K}, NLe L.β r x K → NLe L.β r x (D * K) := fun hx =>
    NLe_up G one_pos (by linarith) (by rwa [one_mul])
  have hE : ∀ {x K}, NLe L.β r x K → NLe L.β r (EulerDerivationFractionField L.w x) (D * K) := fun hx =>
    NLe_up G (C := C0) (by linarith) (by linarith) (hC _ _ hx)
  have hs : ∀ {x K}, NLe L.β r x K → NLe L.β r ((sK m CC)⁻¹ * x) (D * K) := fun {_ K} hx =>
    NLe_up G k6 (by linarith) (by rw [← div_eq_inv_mul K]; exact NLe_sK_inv_mul (G.gen 0).1 hx)
  have hl : ∀ {x y K K'}, NLe L.β r y K' → K' ≤ D → NLe L.β r x K → NLe L.β r (y * x) (D * K) :=
    fun hy hK hx => NLe_mul (radius_nonneg_of_Rg G) G.add (NLe_mono (radius_nonneg_of_Rg G 0) hy hK) hx
  have hr : ∀ {x y K K'}, NLe L.β r y K' → K' ≤ D → NLe L.β r x K → NLe L.β r (x * y) (D * K) :=
    fun hy hK hx => by rw [mul_comm]; exact hl hy hK hx
  have e : ∀ K, D * D * D * K = D * (D * (D * K)) := fun K => by ring
  have hD0 : 0 ≤ D := by linarith
  refine ⟨D * D * D, by positivity, fun x K hx => e K ▸ hu (hu (hE hx)), fun ψ K => ⟨fun hψ => ⟨fun i j => ?_,
    fun j => ?_⟩, fun hψ => ⟨fun i j => ?_, fun j => ?_⟩⟩⟩ <;> rw [e]
  · change NLe L.β r (mn L ((sK m CC)⁻¹ • L.LeafThetaConnection ψ) i j) _
    rw [mn_smul₂, mn_Th_eq H]
    exact hu (hs (localizedNormLe_sub G (hE (hψ i j)) (localizedNormLe_sum G _ _ _ fun l _ => localizedNormLe_add G
      (hl (h1 (l, i)) (by linarith) (hψ l j)) (hl (h1 (l, j)) (by linarith) (hψ i l)))))
  · exact hu (hs (localizedNormLe_sum G _ _ _ fun l _ => hl (h4 l) (by linarith) (hψ j l)))
  · exact hu (hu (localizedNormLe_sub G (hr (h2 j) (by linarith) (hψ i)) (hr (h2 i) (by linarith) (hψ j))))
  · exact localizedNormLe_sub G (hu (hu (hu (hψ j)))) (hs (localizedNormLe_sum G _ _ _ fun k _ => hr (h5 (k, j)) (by linarith)
      (localizedNormLe_sum G _ _ _ fun i _ => hr (h3 (k, i)) (by linarith) (hψ i))))

theorem exists_leafBound_iff_minors_memLocalizationAwayS (G : Rg L.β r) (ψ : Fin R → LeafSeriesFractionField m CC) : (∃ K, L.Bd r ψ K) ↔ ∀ i j, MemLocalizationAwayS L.β r (mn L ψ i j) := by
  refine ⟨fun ⟨K, hK⟩ i j => ⟨K, hK i j⟩, fun hψ => ?_⟩
  obtain ⟨K, _, hK⟩ := exists_uniform_localizedNormLe G (fun x : Fin R × Fin R => mn L ψ x.1 x.2) fun _ => hψ _ _
  exact ⟨K, fun i j => hK (i, j)⟩

theorem exists_Bd_iff_exists_MO (G : Rg L.β r) (ψ : Fin R → LeafSeriesFractionField m CC) : (∃ K, L.Bd r ψ K) ↔ ∃ a, MinorsMemPowerMulHolomorphic L r ψ a := by
  rw [exists_leafBound_iff_minors_memLocalizationAwayS G]
  refine ⟨fun hψ => ?_, fun ⟨a, ha⟩ i j => memLocalization_of_HO G (ha i j)⟩
  choose n hn using fun x : Fin R × Fin R => eventually_memPowerMulHolomorphic G (hψ x.1 x.2)
  exact ⟨-((∑ x, n x : ℕ) : ℤ), fun i j => hn (i, j) _
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))⟩
end

theorem leafBasicFactsOfNorm_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.LeafBasicFactsOfNorm p := by
  intro hN CC _ _ _ _ _ m h R f L r hh U H
  obtain ⟨A, a1, a2⟩ := exists_end_eq_nabla_and_aeval_eq L
  exact ⟨⟨A, a1, a2, smul_eq_C_smul_fractionVector⟩, mem_W1 L, mem_coboundaries_iff_minors_eq_zero H, dK_ne_zero₂ H, leaf_coboundaries_le_cocycles H, finrank_leaf_cocycles_add H, Th_dK_eq_zero H,
    growthVectors_mem_cocycles H, growthVectors_mem_coboundaries H, mn_Th_eq H,
    fun ψ hψ => (mem_coboundaries_iff_minors_eq_zero H ψ).2 fun i j => (hN CC m h L.β r H.rg).2.1 _ fun ε hε => hψ ε hε i j,
    exists_leaf_bound_constant H, fun ψ => ⟨nr_W0 H ψ, pj_mem_W1 H ψ, pj_eq_self_of_mem_W1 ψ, pj_eq_sum_smul_single ψ⟩, exists_Bd_iff_exists_MO H.rg, MO_zero_of_mem_HH H,
    mem_HH_of_MO_one H⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
