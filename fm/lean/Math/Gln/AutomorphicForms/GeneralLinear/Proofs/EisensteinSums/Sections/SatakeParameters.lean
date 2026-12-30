import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.SphericalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_mul₄ blockDiag_one₃ exists_blockDiag_mul_unipotent_eq)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem heckeD (hq : NumberFieldPlaces.St_q1) (hcos : SymmetricFunctions.St_cos) (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hsat : GodementJacquet.St_sat) (hF : BigCellSectionWellDefined) (hI : BigCellSectionInvariance)
    (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (u : Pl k) (α β : Multiset ℂ) (hS : SecD S M b Φ Φ') (hu : u ∉ S)
    (hα : Sat u Φ α) (hβ : Sat u Φ' β) ϖ (hϖ : Unif u ϖ) (j : ℕ) (hj : j ≤ i + l) (D : BigCellDecomposition₂ k i l) (hD : D.IsAdaptedToPlaces S) :
    hecke u (blockScalarDiagonal j ϖ) (sec S M b Φ Φ' z) D.el =
      √(q u) ^ (j * (i + l - j)) * (α + β.map (· * (q u : ℂ) ^ z)).esymm j * sec S M b Φ Φ' z D.el := by
  obtain ⟨f, hf⟩ : ∃ f, f = sec S M b Φ Φ' z := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = wb i l * gv u D.κ := ⟨_, rfl⟩
  have hcK : c ∈ KO u (i + l) := hcd ▸ mul_mem (wb_mem_KO hc u) (hD.2.2.2 u)
  have fK : ∀ x ∈ KO u (i + l), ∀ g, f (g * finitePlaceEmbedding u x) = f g := fun x hx g => by rw [hf]; exact section_mul_maximalCompact hc hF S M b Φ Φ' z hS u hu x hx g
  have fN : ∀ (y : Blk (i + l) i → Ad k) g, f (uni y * g) = f g := by rw [hf]; exact (hI k i l S M b Φ Φ' z hS).1
  have cj : ∀ p, D.el * finitePlaceEmbedding u (c⁻¹ * p * c) = uni D.u * bl D.a D.d * finitePlaceEmbedding u p * wb i l * uni D.x * D.κ := by
    intro p; rw [hcd]; exact decomposition_mul_localEmbedding_conj hc u D (hD.1 u hu) p
  obtain ⟨θ, hθ⟩ : ∃ θ : GL (Fin (i + l)) (u.adicCompletion k) → ℂ, ∀ x, θ x = f (D.el * finitePlaceEmbedding u (c⁻¹ * x)) := ⟨_, fun _ => rfl⟩
  have θK : ∀ x ∈ KO u (i + l), ∀ g, θ (g * x) = θ g := by
    intro x hx g
    rw [hθ, hθ, ← mul_assoc, map_mul, ← mul_assoc]; exact fK x hx _
  have θN : ∀ (y : Blk (i + l) i → u.adicCompletion k) g, θ (uni y * g) = θ g := by
    intro y g
    have e1 : c⁻¹ * (uni y * g) = (c⁻¹ * uni y * c) * (c⁻¹ * g) := by group
    obtain ⟨y'', e2⟩ := exists_blockDiag_mul_unipotent_eq D.a D.d (fun p => ev u (y p))
    rw [hθ, hθ, e1, map_mul, ← mul_assoc, cj, localEmbedding_unipotentBlock hb hc]
    have e3 : uni D.u * bl D.a D.d * uni (fun p => ev u (y p)) * wb i l * uni D.x * D.κ * finitePlaceEmbedding u (c⁻¹ * g) =
        uni D.u * (uni y'' * (bl D.a D.d * wb i l * uni D.x * D.κ * finitePlaceEmbedding u (c⁻¹ * g))) := by
      rw [mul_assoc (uni D.u), e2]; simp only [mul_assoc]
    have e4 : D.el * finitePlaceEmbedding u (c⁻¹ * g) = uni D.u * (bl D.a D.d * wb i l * uni D.x * D.κ * finitePlaceEmbedding u (c⁻¹ * g)) := by
      simp only [BigCellDecomposition₂.el, mul_assoc]
    rw [e3, e4, fN, fN, fN]
  have θB : ∀ a' d', θ (bl a' d') = exp (((l : ℂ) * lnd (D.a * finitePlaceEmbedding u a') - i * lnd (D.d * finitePlaceEmbedding u d')) / 2 - z * lnd (D.d * finitePlaceEmbedding u d')) *
      Φ (D.a * finitePlaceEmbedding u a') * Φ' (D.d * finitePlaceEmbedding u d') * rho S M b D.x := by
    intro a' d'
    have e1 : c⁻¹ * bl a' d' = (c⁻¹ * (uni (0 : Blk (i + l) i → u.adicCompletion k) * bl a' d') * c) * c⁻¹ := by rw [unipotentBlock_zero]; group
    obtain ⟨u₁, e2⟩ := okP hb hc u D 0 a' d'
    rw [hθ, e1, map_mul, ← mul_assoc, fK _ (inv_mem hcK), cj, e2, hf,
      hF k i l S M b Φ Φ' z hS _ (show BigCellDecomposition₂.IsAdaptedToPlaces S (⟨u₁, _, _, D.x, D.κ⟩ : BigCellDecomposition₂ k i l) from hD)]
    rfl
  have H1 : hecke u (blockScalarDiagonal j ϖ) f D.el = ∑ᶠ h ∈ MulAction.orbit (KO u (i + l)) ((blockScalarDiagonal j ϖ : GL (Fin (i + l)) _) : _ ⧸ KO u (i + l)), θ h.out := by
    unfold hecke
    rw [← orb_perm (KO u (i + l)) (blockScalarDiagonal j ϖ) c hcK (fun h => θ h.out)]
    refine finsum_mem_congr rfl fun h _ => ?_
    obtain ⟨κ, hκ, e⟩ := out_smul (KO u (i + l)) c h
    show _ = θ (c • h).out
    rw [e, θK κ hκ, hθ, inv_mul_cancel_left]
  obtain ⟨q1, q2, q3⟩ := q_exp hq u z
  rw [← hf, H1, hsat k u i l ϖ θ hϖ θN θK j hj, esymm_ad α _ i l j hα.1 (by rw [Multiset.card_map]; exact hβ.1), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ : p.1 ≤ i ∧ p.2 ≤ l ∧ p.1 + p.2 = j := by
    simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    omega
  subst h3
  rw [finsum_finsum_eq_mul_of_separable _ _ (GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hcos k u i p.1 ϖ hϖ h1) (GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hcos k u l p.2 ϖ hϖ h2)
    (fun h => Φ (D.a * finitePlaceEmbedding u h.out)) (fun h' => Φ' (D.d * finitePlaceEmbedding u h'.out))
    (exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * exp (((-(l : ℂ) * p.1 + i * p.2) / 2 + z * p.2) * (Real.log (q u) : ℝ)) * rho S M b D.x)]
  · have A1 := hα.2.2 ϖ hϖ p.1 h1 D.a
    have A2 := hβ.2.2 ϖ hϖ p.2 h2 D.d
    unfold hecke at A1 A2
    rw [A1, A2, hf, hF k i l S M b Φ Φ' z hS D hD, esymm_sc, q3]
    unfold BigCellDecomposition₂.vl
    have ar := arith (Real.log (q u)) _ _ z q1 q2 i l p.1 p.2 h1 h2
    linear_combination (exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * α.esymm p.1 * β.esymm p.2 * Φ D.a * Φ' D.d * rho S M b D.x) * ar
  · intro h hh h' hh'
    rw [θB, logNormDet_mul₄ hl, logNormDet_mul₄ hl, logNormDet_heckeOrbit_out (hc k i) (hl k) (hb k) h1 hϖ h hh, logNormDet_heckeOrbit_out (hc k l) (hl k) (hb k) h2 hϖ h' hh', ← Complex.exp_add]
    have : ((l : ℂ) * ((lnd D.a + -(p.1 : ℝ) * Real.log (q u) : ℝ) : ℂ) - i * ((lnd D.d + -(p.2 : ℝ) * Real.log (q u) : ℝ) : ℂ)) / 2 - z * ((lnd D.d + -(p.2 : ℝ) * Real.log (q u) : ℝ) : ℂ) =
        ((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d + ((-(l : ℂ) * p.1 + i * p.2) / 2 + z * p.2) * (Real.log (q u) : ℝ) := by
      push_cast; ring
    rw [this]; ring

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GodementJacquet.St_sat → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionInvariance → BigCellSectionSatake := by
  intro hq hcos hi hb hc hl _ hsat _ hF hI k _ _ i l S M b Φ Φ' z u α β hS hu hα hβ
  refine ⟨by rw [Multiset.card_add, Multiset.card_map, hα.1, hβ.1], fun x hx g => section_mul_maximalCompact hc hF S M b Φ Φ' z hS u hu x hx g, fun ϖ hϖ j hj g => ?_⟩
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
  · obtain ⟨D, hD, rfl⟩ := hg
    exact heckeD hq hcos hb hc hl hsat hF hI S M b Φ Φ' z u α β hS hu hα hβ ϖ hϖ j hj D hD
  · rw [section_eq_zero_of_not_exists_decomposition S M b Φ Φ' z g hg, mul_zero]
    unfold hecke
    rw [finsum_mem_congr rfl (g := fun _ => (0 : ℂ)) fun h _ => ?_]
    · simp
    · apply section_eq_zero_of_not_exists_decomposition
      intro hg'
      apply hg
      have := elS hb hc hi S u hu ϖ hϖ _ h.out⁻¹ hg'
      rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this

end GeneralLinearForms.Proofs₂.SectionSatakeParameters
