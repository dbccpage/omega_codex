import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.ProductOfTubes
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  (F : Model 𝔈 K)

theorem exists_tri {δ : ℝ} {κ} (hκ : IsClass (blocks fun _ : Fin F.a => genericDet p N) δ κ) : ∃ c₀ : ℂ_[p], ∀ s, ∃ c ≠ 0,
    ∀ Φ : GL (Fin N) K → ℂ_[p], IsCc Φ → ∀ g, IsTube (spec (MatrixDisc F N)) (zY N F s) (cpt (MatrixDisc F N) ∘ F.pt s) (ext0 Φ) g →
    ∀ᶠ t in Bornology.cobounded ℂ_[p], ∀ Ψ : Fin N → Kˣ → ℂ_[p], (∀ k, IsCc (Ψ k)) →
    (∀ b : GL (Fin N) K, b.1.BlockTriangular id →
      Φ b = Set.indicator {b : GL (Fin N) K | ∀ i j, i < j → ‖b i j‖ ≤ 1} (fun b => ∏ k, ext0 (Ψ k) (b k k)) b) →
    ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) (dimY F N) (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map (chart N F s t) κ -
      (c * c₀) • (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (Ψ k) r)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)) := by
  obtain ⟨c₀, h⟩ := Tr.exists_mix hκ
  refine ⟨c₀, fun s => ?_⟩
  obtain ⟨c₁, n₁, A, hA, cA, H⟩ := h _ (Tr.det_jac F s)
  obtain ⟨u, hu, c₂, n₂, hc⟩ := Tr.exists_lattice 𝔈 s (Tr.isOpen_lat (N := N) F) (Tr.isCompact_lat F)
  refine ⟨c₁ * c₂, mul_ne_zero n₁ n₂, fun Φ _ g hg => ?_⟩
  replace hg : IsTube (spec (MatrixDisc F N)) (Tr.tubeCoordinate F s) (cpt (MatrixDisc F N) ∘ F.pt s) (ext0 Φ) g := { hg with const := fun x hx z => hg.const x hx (Tr.apply_zY_eq_zero z) }
  obtain ⟨ρ, ρ0, key⟩ := Tr.tube_exact hg
  choose B hB using fun i : F.Idx N => cA.bddAbove_image (Pt.continuous_val (.X i)).continuousOn
  filter_upwards [Bornology.eventually_ne_cobounded 0,
    eventually_all.2 fun i => (tendsto_norm_cobounded_atTop.atTop_mul_const ρ0).eventually_ge_atTop (B i),
    tendsto_norm_cobounded_atTop.inv_tendsto_atTop.eventually (ge_mem_nhds ρ0)] with t t0 tB tρ Ψ hΨ hΦ
  have e₁ := key (H.map (Tr.mapsTo_box (s := s) t0)) (cA.isClosed.preimage (Pt.continuous_comap _)) fun x hx i hi =>
    ⟨by simpa [t0] using (hB i ⟨_, hx, rfl⟩).trans (tB i), fun d => by simpa [t0] using ((hA hx).2 i hi d).ne'⟩
  rw [AlexanderSpanierDeRhamCochain.map_map, ← Tr.chart_eq, map_smul, Tr.map_omega₂ _ _ fun i _ => MvPolynomial.aeval_X _ i, mul_smul_comm] at e₁
  filter_upwards [Tr.exact_omega_sub_prod hg hΨ hΦ hu hc, Ioc_mem_nhdsGT (inv_pos.2 (norm_pos_iff.2 t0))] with r e₃ hr
  have e₂ := key ((Tr.omega_smul_cohomologous Tr.Dg _ (Tr.tubeCoordinate F s) hr.1 hr.2).cast Tr.topClassDegree_upperIndexList)
    (by simp only [Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Icc.preimage (Pt.continuous_val _))
    fun x hx i hi => ⟨(hx i hi).2.trans tρ, fun _ => (hr.1.trans_le (hx i hi).1).ne'⟩
  refine Tr.exact_trans e₁ ?_
  rw [mul_right_comm c₁ c₂, mul_smul _ c₂, ← smul_sub]
  exact (Tr.exact_trans e₂ e₃).smul _

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
