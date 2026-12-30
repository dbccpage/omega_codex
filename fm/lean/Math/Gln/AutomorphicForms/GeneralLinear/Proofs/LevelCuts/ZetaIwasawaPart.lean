import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.DirichletPolynomial
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Weights.UnipotentParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Convolution
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelZetaEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.OpenFinitePart (fin gv_fin_eq ginf_fin_eq_one FinitePartPreimage isOpen_Ct D)
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (log_norm_det_eq_zero_of_near)
open GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def er {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (j : Fin N) : ℝ := if ∃ i < j, D M (z i) = D M (z j) then 0 else 1

theorem ee_eq_coe_er {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (j : Fin N) : ZetaIntegralClassDecomposition.ee M z j = (er M z j : ℂ) := by
  unfold ZetaIntegralClassDecomposition.ee er; split_ifs <;> simp

theorem iwasawaWeight_nonneg {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (j : Fin N) : 0 ≤ er M z j := by
  unfold er; split_ifs <;> simp

theorem exists_D_eq_and_er_eq_one {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (j : Fin N) : ∃ j₀, D M (z j₀) = D M (z j) ∧ er M z j₀ = 1 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h : ∃ i < j, D M (z i) = D M (z j)
    · obtain ⟨i, hi, e⟩ := h
      obtain ⟨j₀, e1, e2⟩ := ih i hi
      exact ⟨j₀, e1.trans e, e2⟩
    · exact ⟨j, rfl, if_neg h⟩

theorem unipotent_one₅ {R : Type} [CommRing R] : Uni (1 : GL (Fin m) R) := fun a b _ => by simp [Matrix.one_apply]

theorem unipotentCompact_one (u : Pl k) : NK u (1 : G k m) := ⟨1, unipotent_one₅, by rw [map_one, mul_one]; exact one_mem _⟩

theorem mem_iwasawaSet_of_supportedOn (S : Finset (Pl k)) {z : G k m} (hz : IsTrivialOffPlaces S z) : z ∈ UnipotentCompactSetOff S := fun u hu =>
  ⟨1, unipotent_one₅, by rw [hz.2 u (by simpa using hu), mul_one]; exact one_mem _⟩

theorem sh_on (hm : St_mat) {c : ℤ} {S : Finset (Pl k)} {a : Sys k} {sh : G k (m + 1) → ℂ} (hsh : IsSphericalWhittakerOff c S a sh) {z : G k m} (hz : IsTrivialOffPlaces S z) :
    sh (up m.le_succ z) = 1 := by
  rw [← hsh.one]
  refine hsh.dep _ _ fun v hv => ?_
  rw [GeneralLinearForms.Proofs₂.TestFunctionConstruction.localComponent_upperBlock hm, hz.2 v (by simpa using hv), map_one, map_one]

theorem a_zero (B : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) {S : Finset (Pl k)} {c : k} {a₁ : G k m → ℂ} (ha : IsWhittakerTypeWeight S c a₁) {M₁ M₂ : (Ad k)ˣ} (hl : Lev S M₁ a₁)
    (hM : ∀ y : G k m, Near (S : Set (Pl k)) 0 M₂ y → Near (S : Set (Pl k)) 0 M₁ y) {y g σ : G k m} (hy : Uni y) (hσ : Near Set.univ 0 M₂ σ)
    (h0 : a₁ g = 0) : a₁ (y * g * σ) = 0 := by
  have sp := fun h => GeneralLinearForms.Proofs₂.ConverseTestMeasure.cS_spec hc S h
  have d : ∀ x, a₁ x = a₁ (EisensteinSums.cS S x) := fun x => ha.dep _ _ fun v hv => by rw [(sp x).2 v, if_pos hv]
  have hσ' : Near (S : Set (Pl k)) 0 M₂ (EisensteinSums.cS S σ) := by
    refine ⟨by rw [(sp σ).1]; simp, fun v hv => by rw [(sp σ).2 v, if_neg (by simpa using hv)], fun v => ?_⟩
    rw [(sp σ).2 v]
    split_ifs
    · exact hσ.2.2 v
    · exact ⟨one_mem _, fun a b => by simp⟩
  rw [d, GeneralLinearForms.Proofs₂.FiniteWhittakerFunction.cS_mul hc, GeneralLinearForms.Proofs₂.FiniteWhittakerFunction.cS_mul hc, hl _ _ (hM _ hσ'),
    ha.eqv _ _ (GeneralLinearForms.Proofs₂.ConverseWeightClass.uni_cS B hc S hy) ⟨(sp y).1, fun v hv => by rw [(sp y).2 v, if_neg (by simpa using hv)]⟩, ← d, h0, mul_zero]

def Znk : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (c : ℤ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k)
    (κ' : G k m → ℂ) (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ), 0 < m → (c = 1 ∨ c = -1) → (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → IsWhittakerTypeWeight S (c : k) a₁ →
  ∃ z : ℂ → ℂ, LevelCuts.IsNonnegativeFiniteZetaSum S a₁ κ' z ∧ ∀ (v : G k m → ℂ) W' w (s : ℂ), Continuous v → (∃ C, ∀ g, ‖v g‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v → Lev Set.univ M v → (∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, v (g * finitePlaceEmbedding u x) = v g) → WhittakerFactorsAtInfinity A (-c) v κ' W' →
    (∀ τ, IsWhittakerTypeWithGauges ((-c : ℤ) : ℝ) (W' τ)) → (∀ τ, IsWhittakerModerateUnderCentre (c : ℝ) (w τ)) → IsGaugeDominated (rs (WhittakerProduct₂ w sh) a₁) → IsUnipotentEquivariant₃ (c : k) (rs (WhittakerProduct₂ w sh) a₁) → (∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s)) →
    ∫ h in {h | ∀ u ∉ S, NK u h}, rs (WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0 = z s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s

theorem zeta_iwasawa_part : ConverseTheoremPreliminaries.St_base → IntegralOverOneUnipotentClass → LevelCuts.St_znS → Znk := by
  intro hb hC hS k _ _ _ _ A m ν c S M a κ' sh a₁ _ _ hA hν _ hsh ha
  have hc := hb.cmp k m
  obtain ⟨M₁, -, hl1⟩ := ha.lev
  obtain ⟨M₂, hMd2, hM2⟩ := exM hc S M M₁
  obtain ⟨c₀, hc0, hCC⟩ := hC k ℝ (k →+* ℂ) A volume inferInstance m ν M₂ hν ⟨hMd2.1, hMd2.2.1, fun v hv => absurd trivial hv⟩
  obtain ⟨N, t, κ, ht, hκ', hcov⟩ := hS k m S (c : k) a₁ M₂ ha hMd2
  have hκ := fun j => (hκ' j).1
  have hz : ∀ j, glInfiniteComponent (dg (t j) * κ j) = 1 := fun j => by rw [map_mul, infComponent_diagonalGL_eq_one hb.mat _ (ht j), nr0 (hκ j), one_mul]
  let χ : G k m → ℂ := (UnipotentCompactSetOff S).indicator fun _ => 1
  let cc : Fin N → ℝ := fun j => er M₂ (fun j => dg (t j) * κ j) j * (c₀ * Real.exp (-∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t j i)))
  have hχ : ∀ j, χ (dg (t j) * κ j) = 1 := fun j => Set.indicator_of_mem (mem_iwasawaSet_of_supportedOn S (hκ' j).2) _
  have hs1 : ∀ j, sh (up m.le_succ (dg (t j) * κ j)) = 1 := fun j => sh_on hb.mat hsh (hκ' j).2
  refine ⟨fun s => ∑ j, cc j * a₁ (dg (t j) * κ j) * κ' (dg (t j) * κ j) * exp ((s - 1 / 2) * lnd (dg (t j) * κ j)),
    ⟨N, cc, fun j => dg (t j) * κ j, fun j => ⟨mul_nonneg (iwasawaWeight_nonneg _ _ _) (mul_nonneg hc0.le (Real.exp_pos _).le), (hκ' j).2⟩, fun s => rfl, fun h1 => ?_⟩, ?_⟩
  · obtain ⟨j, y, σ, hy, hy1, hσ, e⟩ := hcov 1 (map_one _) h1 (fun u _ => unipotentCompact_one u)
    obtain ⟨j₀, e1, e2⟩ := exists_D_eq_and_er_eq_one M₂ (fun j => dg (t j) * κ j) j
    refine ⟨j₀, mul_pos (by rw [e2]; exact one_pos) (mul_pos hc0 (Real.exp_pos _)), fun h0 => h1 ?_⟩
    have : (1 : G k m) ∈ D M₂ (dg (t j₀) * κ j₀) := by rw [e1]; exact ⟨y, σ, hy, hy1, hσ, e⟩
    obtain ⟨y', σ', hy', -, hσ', e'⟩ := this
    rw [e']
    exact a_zero (hb.bas k) hc ha hl1 (fun y h => (hM2 y h).2) hy' hσ' h0
  intro v W' w s hv ⟨C0, hC0⟩ hq hlv hK hF hW' hw hG hN hI
  obtain ⟨cco, nco⟩ := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.co_facts hb ((-c : ℤ) : k) v hv C0 hC0 hq
  set H : G k m → ℂ := fun h => rs (WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h) with hH
  have hHm : Measurable H := ((hG.1.mul cco).mul (GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.continuous_exp_mul_logNormDet hb _)).measurable
  have hHZ : IsInvariantUnipotentTrivialColumns 0 H := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.H_inv hb (c : k) _ _ _ hN (by rw [← Int.cast_neg]; exact nco)
  have hXm := measurableSet_XS hc S
  have l1 := level_univ_restrictedWhittaker hb A hA S c a sh a₁ (c : k) hsh ha w M M₁ M₂ hM2 hl1 hG.1
  have l2 := GeneralLinearForms.Proofs₂.WhittakerSupportGauge.co_lev (hb.co1 k m ((-c : ℤ) : k)) (level_univ_of_level_of_invariant hc S M M₁ M₂ hM2 v hv hlv hK)
  have key := integral_eq_sum_over_classes (hb.bas k) hc hb.mat A volume ν M₂ c₀ hCC t κ ht hκ hz ((UnipotentCompactSetOff S).indicator H)
    (fun z => χ z * (sh (up m.le_succ z) * a₁ z * κ' z * exp ((s - 1 / 2) * lnd z))) (fun τ => archZetaIntegrand m.le_succ (w τ) (W' τ) s)
    (hHm.indicator hXm)
    (fun y g hy => ind_congr _ _ _ _ (uni_mul_mem_XS_iff hb.mat S y g (((hb.mat _ m).z0 y).2.1.2 hy)) (hHZ y g hy))
    (fun x z hz1 => by
      have e : jE x * z ∈ UnipotentCompactSetOff S ↔ z ∈ UnipotentCompactSetOff S := mem_XS_iff_of_gv_eq S _ _ fun u => by rw [map_mul, (hc.jE x).2 u, one_mul]
      by_cases h : z ∈ UnipotentCompactSetOff S
      · rw [Set.indicator_of_mem (e.2 h)]
        show _ = (UnipotentCompactSetOff S).indicator (fun _ => (1 : ℂ)) z * _ * _
        rw [Set.indicator_of_mem h, one_mul]
        exact zetaIntegrand_arch_mul_finite hb A hA S c a sh a₁ (c : k) hsh ha w v κ' W' hF s x z hz1
      · rw [Set.indicator_of_notMem fun h' => h (e.1 h')]
        show _ = (UnipotentCompactSetOff S).indicator (fun _ => (1 : ℂ)) z * _ * _
        rw [Set.indicator_of_notMem h, zero_mul, zero_mul])
    (fun g σ hσ => ind_congr _ _ _ _ (mul_mem_XS_iff_of_near S M₂ g σ hσ) (by
      show rs (WhittakerProduct₂ w sh) a₁ (g * σ) * co ((-c : ℤ) : k) 0 v (g * σ) * exp ((s - 1 / 2) * lnd (g * σ)) = _
      rw [l1 σ g hσ, l2 σ g hσ, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hb.ln, log_norm_det_eq_zero_of_near (hb.bas k) (hb.ln k) M₂ σ hσ, add_zero]))
    (fun g hg => by
      have hgX : g ∈ UnipotentCompactSetOff S := Set.mem_of_indicator_ne_zero hg
      rw [Set.indicator_of_mem hgX] at hg
      have ha1 : a₁ g ≠ 0 := fun h0 => hg (by show WhittakerProduct₂ w sh (up m.le_succ g) * a₁ g * _ * _ = 0; rw [h0]; simp)
      obtain ⟨j, y, σ, hy, hy1, hσ, e⟩ := hcov (fin g) (ginf_fin_eq_one hc g)
        (by rw [ha.dep (fin g) g fun u _ => gv_fin_eq hc u g]; exact ha1)
        ((mem_XS_iff_of_gv_eq S _ _ fun u => gv_fin_eq hc u g).2 hgX)
      exact ⟨j, y, σ, hy, hy1, hσ, e⟩)
    (fun τ => ⟨measurable_archZetaIntegrand₂ _ _ _ (hw τ).1.1 (hW' τ).1, hI τ⟩)
  have e0 : ∫ h in {h | ∀ u ∉ S, NK u h}, H h ∂qm k m 0 = ∫ h, (UnipotentCompactSetOff S).indicator H h ∂qm k m 0 := (integral_indicator hXm).symm
  rw [e0, key]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = (cc j : ℂ) * _ * _ * _
  simp only [cc, hχ j, hs1 j, ee_eq_coe_er]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.LevelZetaEulerProduct
