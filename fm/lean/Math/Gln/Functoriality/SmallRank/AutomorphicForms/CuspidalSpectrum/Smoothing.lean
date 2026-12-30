import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.CuspFormSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem gen (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩)
    (emb : IsClosedEmbedding j)
    (sieg : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c r : ℝ),
      IsCompact ω ∧ IsCompact E ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : H, ∃ γ ∈ Γ, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ j (γ * g) = u * aT t * (dU d * k))
    (count : ∀ {Ω : Set H}, IsCompact Ω → ∀ {ω Y : Set (GL ι (R × B))}, IsCompact ω → IsCompact Y →
      ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
      (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p)
    (isQ : ∀ (c : ι) [LocallyCompactSpace (ComapUnipotentRadical j c)], ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E)
    (mk : ∀ (c : ι) (u : GL ι (R × B)), Rad (wc c) u.val → ∃ h, j h = u)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η)
    {a : H → ℂ} (ka : Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) a)
    (aw : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) :
    ∀ φ ∈ C2 Γ 𝒩 μ S, ∃ C, ∀ g, ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ C := by
  intro φ hφ
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨_, fun g => by rw [emb.injective (Subsingleton.elim (j g) (j 1))]⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := sieg
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  obtain ⟨C, ρ, hC⟩ := lintegral_local_le_height_pow_of_memL2 hS hφ.1 hφ.2.1 hφ.2.2.1 N1 hK2 Nc
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * (|ρ| + (0 : ℕ)))
  obtain ⟨b, b0, Hc⟩ := Hc J
  have Hg := fun g => Hc φ hφ.1 g _ (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
    ((hC g).trans (ofReal_mono (N1 _)))
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * N g ^ 0 ≤ B' := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
    obtain ⟨ν, E', q⟩ := isQ c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨_, fun g υ hυ k hk τ s eg s0 hH hs => arith (t := 1) (a := Real.exp s) (r := |ρ|) (C := |C|) (c3 := c3) (c := n * p)
      (J := J + 1) (B1 := B1 * Real.exp D' ^ p) one_pos (Real.one_le_exp s0) (N1 _) ?_ b0 (by positivity)
      (abs_nonneg _) (abs_nonneg _) (by push_cast at hJ ⊢; linarith) ((Hg g).2 Γ (ComapUnipotentRadical j c0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · refine (hB1 g υ hυ k hk τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
    · show pF (j (g⁻¹ * Y.1 * g)) = 1
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      have mkN : ∀ u, Rad (wc c0) u.val → ∃ y : ComapUnipotentRadical j c0, j y.1 = u := fun u hu =>
        let ⟨h, e⟩ := mk c0 u hu; ⟨⟨h, by rw [Subgroup.mem_comap, e]; exact mem_unipotentRadicalGL.2 hu⟩, e⟩
      obtain ⟨y1, y1Γ, e1⟩ := rat η
      obtain ⟨yY, eY⟩ := mkN Y (hTN Y h2).1
      obtain ⟨yw, ew⟩ := mkN w h4
      refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [mem_setOf_eq, eY], yw,
        fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, eY, ew]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (b * 1 ^ 0 * |C| * (B1 * Real.exp D' ^ p) ^ (|ρ| + (0 : ℕ)) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * (|ρ| + (0 : ℕ)) - (0 : ℕ))), fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g = LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [eφ, ← mul_one ‖_‖, ← pow_zero (N (γ * g))]
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (B1 := B1 * Real.exp D' ^ p)
      one_pos le_rfl (N1 _) (by rw [pow_zero, mul_one]; exact hB1 _ υ hυ _ kΩ τ _ (by positivity) h e1) b0 zero_le_one
      (abs_nonneg C) (abs_nonneg ρ) (by simp) (by simpa using (Hg (γ * g)).1))
  · exact le_max_of_le_left ((hB' c0 hc0 _ υ hυ _ kΩ τ s e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end SimpleTraceFormula.CuspFormSmoothing
