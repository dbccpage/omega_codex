import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.HeckePieriRule
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf emb Xs)
open LocalHarmonicAnalysis.Sph (ind dominantSchur es)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {ψ : AddChar (Fv F v) Circle}
def part (a : (Fin m → ℤ) → ℂ) (N : ℤ) (t : Fin m → ℂ) : ℂ := ∑ᶠ μ, if ∑ i, μ i = N then a μ * dominantSchur μ t else 0
theorem part_pieri {a b : (Fin m → ℤ) → ℂ} (ha : ∀ μ, a μ ≠ 0 → Antitone μ) {L : ℕ}
    (hL : ∀ μ, a μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) {r : ℕ}
    (hb : ∀ μ, Antitone μ → b μ = ∑ S ∈ Finset.powersetCard r Finset.univ, a (μ - ind S)) (N : ℤ) {t : Fin m → ℂ}
    (ht : Tor t) : part b N t = es r t * part a (N - r) t := by
  have fin : ∀ c : (Fin m → ℤ) → ℂ, (Function.support fun ν : Fin m → ℤ => if ∑ i, ν i = N - r then a ν * c ν else 0).Finite :=
    fun c => (BaseChangeAndInduction.S1.fin_deg L (N - r)).subset fun ν h => by
      have h' : (if ∑ i, ν i = N - r then a ν * c ν else 0) ≠ 0 := h
      by_cases e : ∑ i, ν i = N - r
      · rw [if_pos e] at h'
        exact ⟨hL ν (left_ne_zero_of_mul h'), e⟩
      · exact (h' (if_neg e)).elim
  have e1 : part b N t = ∑ᶠ μ : Fin m → ℤ, ∑ S ∈ Finset.powersetCard r Finset.univ,
      (fun ν : Fin m → ℤ => if ∑ i, ν i = N - r then a ν * dominantSchur (ν + ind S) t else 0) (Equiv.subRight (ind S) μ) :=
    finsum_congr fun μ => by
      have k : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
          (∑ i, (μ - ind S) i = N - r) ↔ ∑ i, μ i = N := fun S hS => by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, LocalHarmonicAnalysis.Sph.ind_sum, (Finset.mem_powersetCard.1 hS).2, sub_left_inj]
      simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [Finset.sum_congr rfl fun S hS => if_congr (k S hS) rfl rfl]
      split_ifs with e
      · by_cases x : Antitone μ
        · rw [hb μ x, Finset.sum_mul]
        · simp [dominantSchur, x]
      · simp
  rw [e1, finsum_sum_comm _ _ fun S _ => (fin fun ν => dominantSchur (ν + ind S) t).preimage (Equiv.subRight (ind S)).injective.injOn,
    Finset.sum_congr rfl fun S _ => finsum_comp_equiv (Equiv.subRight (ind S))
      (f := fun ν : Fin m → ℤ => if ∑ i, ν i = N - r then a ν * dominantSchur (ν + ind S) t else 0),
    ← finsum_sum_comm _ _ fun S _ => fin fun ν => dominantSchur (ν + ind S) t, part, mul_finsum]
  refine finsum_congr fun ν => ?_
  split_ifs with e
  · by_cases z : a ν = 0
    · simp [z]
    · rw [← Finset.mul_sum, ← LocalHarmonicAnalysis.Sph.pieri (ha ν z) ht]; ring
  · simp
theorem int_avg {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    {f : K → ℂ} (hf : Continuous f) {Q : Type} [Fintype Q] (q : Q → K) {A : ℂ} (e : ∀ k : K, A = ∑ c, f (k * q c)) :
    A = (Fintype.card Q : ℂ) * ∫ k : K, f k ∂normalizedHaar K Set.univ := by
  have : ∫ k : K, A ∂normalizedHaar K Set.univ = A := by simp
  rw [← this, integral_congr_ae (.of_forall e), integral_finsetSum (f := fun c (k : K) => f (k * q c)) _ fun c _ =>
    Continuous.integrable_of_hasCompactSupport (hf.comp (by fun_prop)) (HasCompactSupport.of_compactSpace _),
    Finset.sum_congr rfl fun c _ => integral_mul_right_eq_self f (q c)]
  simp
theorem δnh_const (c : ℤ) : δnh v (fun _ : Fin m => c) = 1 := by
  have h : δnh v (fun _ : Fin m => c) = (δnh v (fun _ : Fin m => c))⁻¹ := LocalHarmonicAnalysis.Sph.δnh_rev (v := v) fun _ : Fin m => c
  have p := LocalHarmonicAnalysis.Sph.δnh_pos (v := v) fun _ : Fin m => c
  have : δnh v (fun _ : Fin m => c) * δnh v (fun _ : Fin m => c) = 1 := by
    nth_rw 1 [h]; exact inv_mul_cancel₀ p.ne'
  nlinarith
theorem elementarySymmetric_top_eq_prod (t : Fin m → ℂ) : es m t = ∏ i, t i := by
  rw [es, show Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m)), Finset.sum_singleton]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG (m + 1) v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
theorem zetaSeriesCoeff_eq_mul_part (N t) : zetaSeriesCoeff π Λ y N t = Xs v (-(1 / 2)) ^ N * part (torusWhittakerCoeff π Λ y) N t := by
  rw [zetaSeriesCoeff, part, finsum_mem_def]
  congr 1
  refine finsum_congr fun μ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, dominantSchur]
  by_cases a : Antitone μ <;> by_cases b : ∑ i, μ i = N <;> simp [a, b]
theorem isIntegralGLFixed_smul (h : IsIntegralGLFixed π y) (c : ℂ) : IsIntegralGLFixed π (c • y) := fun κ hκ => by rw [map_smul, h κ hκ]
theorem torusWhittakerCoeff_smul (c : ℂ) (μ) : torusWhittakerCoeff π Λ (c • y) μ = c * torusWhittakerCoeff π Λ y μ := by
  simp only [torusWhittakerCoeff, Wf, map_smul, smul_eq_mul]; ring
theorem zetaSeriesCoeff_smul (c : ℂ) (N t) : zetaSeriesCoeff π Λ (c • y) N t = c * zetaSeriesCoeff π Λ y N t := by
  rw [zetaSeriesCoeff, zetaSeriesCoeff, mul_left_comm c, mul_finsum_mem _ c]
  simp only [torusWhittakerCoeff_smul, mul_assoc]
theorem cen_shift (h : IsIntegralGLFixed π y) (c : ℤ) : ∃ y₁, IsIntegralGLFixed π y₁ ∧ ∀ μ, torusWhittakerCoeff π Λ y₁ μ = torusWhittakerCoeff π Λ y (μ + fun _ => c) := by
  refine ⟨π (emb m.le_succ (tμ m v fun _ => c)) y, fun κ hκ => ?_, fun μ => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, ← map_mul, tμ_const_comm, map_mul, map_mul, Module.End.mul_apply, h κ hκ]
  · simp only [torusWhittakerCoeff, Wf, LocalHarmonicAnalysis.Sph.δnh_add, δnh_const, mul_one, tμ_add, map_mul, Module.End.mul_apply]
theorem int_K {f : GG m v → ℂ} (hf : Continuous f) {Q : Type} [Fintype Q] (q : Q → IntegralGLSubgroup v (Fin m)) {A : ℂ}
    (e : ∀ k : IntegralGLSubgroup v (Fin m), A = ∑ c, f (k * q c : IntegralGLSubgroup v (Fin m))) :
    A = (Fintype.card Q : ℂ) * ∫ k : IntegralGLSubgroup v (Fin m), f k ∂normalizedHaar _ Set.univ := by
  have : SecondCountableTopology (IntegralGLSubgroup v (Fin m)) := @secondCountable_subgroup _ _ _ glSecondCountable _
  exact int_avg (f := fun k : IntegralGLSubgroup v (Fin m) => f k) (hf.comp continuous_subtype_val) q e
theorem ex_avg (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) (y0 : V) : ∃ (c : ℂ) (y1 : V), c ≠ 0 ∧ IsIntegralGLFixed π y1 ∧ ∀ g,
    Wf π Λ y1 (emb m.le_succ g) = c * ∫ k : IntegralGLSubgroup v (Fin m), Wf π Λ y0 (emb m.le_succ (g * k)) ∂normalizedHaar _ Set.univ := by
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avg (π.comp ((emb m.le_succ).comp (IntegralGLSubgroup v (Fin m)).subtype)) {y0} fun w _ =>
    (S.s w).preimage ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont m.le_succ).comp continuous_subtype_val)
  replace hq := hq _ (Finset.mem_singleton_self _)
  have k1 : IsIntegralGLFixed π (∑ c, π (emb m.le_succ (q c)) y0) := fun κ hκ => hq ⟨κ, hκ⟩
  refine ⟨Fintype.card Q, _, Nat.cast_ne_zero.2 Fintype.card_ne_zero, k1, fun g => ?_⟩
  refine int_K (f := fun x => Wf π Λ y0 (emb m.le_succ (g * x)))
    ((S.cont y0).comp ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont m.le_succ).comp (continuous_const_mul _))) q fun k => ?_
  rw [Wf, ← k1 k k.2]
  simp only [Wf, map_sum, map_mul, Module.End.mul_apply, Subgroup.coe_mul]
theorem coset (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) (U : Unram v ψ) (h : IsIntegralGLFixed π y) (T : Finset (Fin m)) {μ} (hμ : Antitone μ) :
    ∫ k : IntegralGLSubgroup v (Fin m), Wf π Λ y (emb m.le_succ (tμ m v μ * (k * tμ m v (ind T)))) ∂normalizedHaar _ Set.univ =
      LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v T * ∑ T' ∈ Finset.powersetCard T.card Finset.univ,
        ((δnh v (ind T'))⁻¹ : ℝ) * Wf π Λ y (emb m.le_succ (tμ m v μ * tμ m v (ind T'))) := by
  refine LocalHarmonicAnalysis.Sph.integral_eq_CT_mul_sum_powersetCard T (fun g => Wf π Λ y (emb m.le_succ (tμ m v μ * g))) (fun k hk g => ?_) fun u hu T' => ?_
  · simp only [Wf, map_mul, Module.End.mul_apply, h k hk]
  · have c := LocalHarmonicAnalysis.Sph.conj_mem_sphericalWhittakerSubgroup hμ hu
    show Wf π Λ y _ = Wf π Λ y _
    rw [show tμ m v μ * (u * tμ m v (ind T')) = tμ m v μ * u * (tμ m v μ)⁻¹ * (tμ m v μ * tμ m v (ind T')) by group,
      map_mul, S.uni (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ c.1), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, LocalHarmonicAnalysis.Sph.addChar_supA_eq_one_of_unram U c]
    simp
theorem avg_shift (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) (U : Unram v ψ) (h : IsIntegralGLFixed π y) {r : ℕ} (hr : r ≤ m) : ∃ y₁, IsIntegralGLFixed π y₁ ∧
    ∀ μ, Antitone μ → torusWhittakerCoeff π Λ y₁ μ = ∑ T ∈ Finset.powersetCard r Finset.univ, torusWhittakerCoeff π Λ y (μ + ind T) := by
  obtain ⟨T, rfl⟩ := LocalHarmonicAnalysis.Sph.exT r hr
  obtain ⟨c, y1, c0, k1, e⟩ := ex_avg S (π (emb m.le_succ (tμ m v (ind T))) y)
  refine ⟨(c * LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v T)⁻¹ • y1, isIntegralGLFixed_smul k1 _, fun μ hμ => ?_⟩
  have n0 : c * LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v T ≠ 0 := mul_ne_zero c0 (by exact_mod_cast (LocalHarmonicAnalysis.Sph.zero_lt_CT T).ne')
  have w : ∀ k : IntegralGLSubgroup v (Fin m), Wf π Λ (π (emb m.le_succ (tμ m v (ind T))) y) (emb m.le_succ (tμ m v μ * k)) =
      Wf π Λ y (emb m.le_succ (tμ m v μ * (k * tμ m v (ind T)))) := fun k => by
    simp only [Wf, map_mul, Module.End.mul_apply]
  rw [torusWhittakerCoeff_smul, inv_mul_eq_iff_eq_mul₀ n0, torusWhittakerCoeff, e, integral_congr_ae (.of_forall w), coset S U h T hμ]
  simp only [torusWhittakerCoeff, LocalHarmonicAnalysis.Sph.δnh_add, tμ_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' _ => ?_
  push_cast; ring
theorem ind_compl (T : Finset (Fin m)) (μ : Fin m → ℤ) : (μ + ind Tᶜ + fun _ => -1) = μ - ind T := funext fun a => by
  simp only [Pi.add_apply, Pi.sub_apply, ind, Finset.mem_compl]; split_ifs <;> omega
end WeilDeligneDictionary.HeckePieriRule
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL WeilDeligneDictionary.HeckePieriRule
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf emb Xs)
open LocalHarmonicAnalysis.Sph (ind dominantSchur es)
theorem hecke : SphericalVectorExists → Ser → Vanish → Hecke := fun _ hS _ x m ρ ψ Λ P Pd c f D y hy => by
  have X0 : Xs x.v (-(1 / 2)) ≠ 0 := LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero _
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨y0, k0, e0⟩ := cen_shift (Λ := Λ) hy (-1)
    obtain ⟨y1, k1, e1⟩ := avg_shift D.ws D.unr k0 (Nat.sub_le m i)
    obtain ⟨ha, ⟨L, hL⟩, -⟩ := hS x m _ ρ.π ψ Λ y D.ws D.unr hy
    refine ⟨Xs x.v (-(1 / 2)) ^ (-(i : ℤ)) • y1, isIntegralGLFixed_smul k1 _, fun N t ht => ?_⟩
    rw [zetaSeriesCoeff_smul, zetaSeriesCoeff_eq_mul_part, zetaSeriesCoeff_eq_mul_part, part_pieri ha hL (r := i) (fun μ hμ => ?_) N ht,
      show esym i t = es i t from Finset.esymm_map_val _ _ _, sub_eq_neg_add N, zpow_add₀ X0]
    · ring
    rw [e1 μ hμ]
    refine Finset.sum_nbij' compl compl (fun T h => ?_) (fun T h => ?_) (by simp) (by simp) fun T _ => ?_
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_compl, Fintype.card_fin] at h ⊢
      omega
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_compl, Fintype.card_fin] at h ⊢
      omega
    · rw [e0, ← ind_compl, compl_compl]
  · obtain ⟨y0, k0, e0⟩ := cen_shift (Λ := Λ) hy 1
    obtain ⟨ha, ⟨L, hL⟩, -⟩ := hS x m _ ρ.π ψ Λ y0 D.ws D.unr k0
    refine ⟨Xs x.v (-(1 / 2)) ^ (m : ℤ) • y0, isIntegralGLFixed_smul k0 _, fun N t ht => ?_⟩
    rw [zetaSeriesCoeff_smul, zetaSeriesCoeff_eq_mul_part, zetaSeriesCoeff_eq_mul_part, part_pieri ha hL (b := torusWhittakerCoeff ρ.π Λ y) (r := m) (fun μ hμ => ?_) (N + m) ht,
      elementarySymmetric_top_eq_prod, add_sub_cancel_right, zpow_add₀ X0]
    · ring
    rw [show Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m)), Finset.sum_singleton, e0]
    congr 1; funext a; simp [ind]
end WeilDeligneDictionary.GenericNewVector
