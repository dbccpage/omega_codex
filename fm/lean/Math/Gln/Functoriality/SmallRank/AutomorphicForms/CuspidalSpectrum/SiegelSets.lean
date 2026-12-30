import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Smoothing
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicRepresentationsGL (GA G1 Γ1 rationalToAdelicGL₄ scA aI pj)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG IsNormOneEmbedding KD adK ArchimedeanCompletionProduct pF ComapUnipotentRadical aT)
open LocalHarmonicAnalysis.Red (dU)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CuspFormSmoothing
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rat_gam (c : ℝ) (η : GL (Fin n) K) : rationalToAdelicGL₄ K _ η ∈ Gam K n c := Subgroup.mem_sup_left ⟨η, rfl⟩
theorem a_gam (c : ℝ) (m : ℤ) : scA (aI c) ^ m ∈ Gam K n c :=
  Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ m)
theorem aT_c (s : ℝ) (u : GL (Fin n) (AdeleRingProduct K)) : (aT fun _ => s) * u = u * aT fun _ => s := by
  rw [← UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, ← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self u, ← map_mul, ← map_mul, AutomorphicRepresentationsGL.adelicScalar_comm]
theorem tGa_one : AutomorphicRepresentationsGL.tG (1 : GA K (Fin n)) = 0 := by
  have := AutomorphicRepresentationsGL.logNormDet_mul (1 : GA K (Fin n)) 1; rw [mul_one] at this; linarith
theorem tGa_zpow (x : GA K (Fin n)) (k : ℤ) : AutomorphicRepresentationsGL.tG (x ^ k) = k * AutomorphicRepresentationsGL.tG x := by
  induction k using Int.induction_on with
  | zero => simp [tGa_one]
  | succ k ih => rw [_root_.zpow_add_one, AutomorphicRepresentationsGL.logNormDet_mul, ih]; push_cast; ring
  | pred k ih =>
    have h := AutomorphicRepresentationsGL.logNormDet_mul (x ^ (-(k : ℤ))) x⁻¹
    have h' := AutomorphicRepresentationsGL.logNormDet_mul x x⁻¹
    rw [mul_inv_cancel, tGa_one] at h'
    rw [_root_.zpow_sub_one, h, ih]; push_cast; linarith
theorem central_mul_mul_mul_comm {G : Type} [Group G] {a : G} (h : ∀ x, a * x = x * a) (u t y : G) :
    a * (u * t * y) = u * (t * a) * y := by
  simp only [mul_assoc]; rw [← mul_assoc a u, h u, mul_assoc, ← mul_assoc a t, h t, mul_assoc]
theorem exists_siegel_decomposition_adelic (hn : 0 < n) (χ) (P : KD (adK χ) (Fin n)) {c0 : ℝ} (hc : 0 < c0) :
    ∃ (ω : Set (GL (Fin n) (AdeleRingProduct K))) (E : Set (Fin n → (AdeleRingProduct K)ˣ)) (c r : ℝ),
      IsCompact ω ∧ IsCompact E ∧ (∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) ∧ ∀ g : GA K (Fin n), ∃ γ ∈ Gam K n c0, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ jG (γ * g) = u * aT t * (dU d * k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := (UnitaryTraceComparison.ConstantTermAnalysis.hd χ n).sieg P
  refine ⟨ω, E, c, r + n * c0, h1, h2, h3, fun g => ?_⟩
  set m : ℤ := ⌊AutomorphicRepresentationsGL.tG g / c0⌋
  set g' := scA (aI c0) ^ (-m) * g with hg'
  have tg : AutomorphicRepresentationsGL.tG g' = AutomorphicRepresentationsGL.tG g - m * c0 := by
    rw [hg', AutomorphicRepresentationsGL.logNormDet_mul, tGa_zpow, AutomorphicRepresentationsGL.tG_scA_aI]; push_cast; ring
  have t0 : 0 ≤ AutomorphicRepresentationsGL.tG g' ∧ AutomorphicRepresentationsGL.tG g' < c0 := by
    rw [tg]
    have h1 := Int.floor_le (AutomorphicRepresentationsGL.tG g / c0)
    have h2 := Int.lt_floor_add_one (AutomorphicRepresentationsGL.tG g / c0)
    rw [le_div_iff₀ hc] at h1
    rw [div_lt_iff₀ hc] at h2
    constructor <;> nlinarith
  obtain ⟨γ1, hγ1, u, hu, t, d, hd, k, hk, ht, hr, e⟩ := h4 (pj g')
  obtain ⟨η, eη⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ1
  refine ⟨γ1.1 * scA (aI c0) ^ (-m), (Gam K n c0).mul_mem (eη ▸ rat_gam c0 η) (a_gam c0 _), u, hu,
    t + fun _ => AutomorphicRepresentationsGL.tG g', d, hd, k, hk, fun i j h => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply]; linarith [ht i j h]
  · simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, abs_of_nonneg t0.1]
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  · have e' : jG (γ1.1 * (pj g').1) = u * aT t * (dU d * k) := e
    have eg : γ1.1 * scA (aI c0) ^ (-m) * g = scA (aI (AutomorphicRepresentationsGL.tG g')) * (γ1.1 * (pj g').1) := by
      calc γ1.1 * scA (aI c0) ^ (-m) * g = γ1.1 * g' := by rw [hg', mul_assoc]
        _ = γ1.1 * (scA (aI (AutomorphicRepresentationsGL.tG g')) * (pj g').1) := by rw [AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
        _ = _ := by rw [← mul_assoc, ← AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc]
    rw [eg, map_mul, UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, e', LocalHarmonicAnalysis.FlathNumberField.aT_add]
    exact central_mul_mul_mul_comm (fun x => aT_c _ x) _ _ _
end SimpleTraceFormula.CuspFormSmoothing
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix Set
open AutomorphicRepresentationsGL (GA G1 Γ1 rationalToAdelicGL₄ scA aI pj)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG IsNormOneEmbedding KD adK ArchimedeanCompletionProduct pF ComapUnipotentRadical aT)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CuspFormSmoothing
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def pjH : GA K (Fin n) →* G1 K (Fin n) := MonoidHom.mk' pj AutomorphicRepresentationsGL.normOneProj_mul
theorem logModulus_ratG_eq_zero (η : GL (Fin n) K) : AutomorphicRepresentationsGL.tG (rationalToAdelicGL₄ K _ η) = 0 := AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1 ⟨_, AutomorphicRepresentationsGL.rat_mem η⟩
theorem pj_scA_zpow_eq_one (hn : 0 < n) (c : ℝ) (m : ℤ) : pj (scA (aI c) ^ m : GA K (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : pj (scA (aI c) : GA K (Fin n)) = 1 := Subtype.ext (by
    show scA (aI (-AutomorphicRepresentationsGL.tG (scA (aI c) : GA K (Fin n)))) * scA (aI c) = 1
    rw [AutomorphicRepresentationsGL.tG_scA_aI, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, neg_add_cancel, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one])
  exact (map_zpow (pjH (K := K) (n := n)) _ m).trans (by simp [pjH, this])
theorem ncard_T {c0 lo R : ℝ} (hc : 0 < c0) : {m : ℤ | |m * c0 - lo| ≤ R}.Finite ∧
    (({m : ℤ | |m * c0 - lo| ≤ R}.ncard : ℝ) ≤ 2 * |R| / c0 + 1) := by
  have sub : {m : ℤ | |m * c0 - lo| ≤ R} ⊆ (Finset.Icc ⌈(lo - R) / c0⌉ ⌊(lo + R) / c0⌋ : Set ℤ) := fun m hm => by
    have := abs_le.1 (show |(m : ℝ) * c0 - lo| ≤ R from hm)
    simp only [Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor
    · rw [div_le_iff₀ hc]; linarith
    · rw [le_div_iff₀ hc]; linarith
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  refine (Nat.cast_le.2 ((Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _))).trans ?_
  rw [Int.card_Icc]
  have h1 := Int.floor_le ((lo + R) / c0)
  have h2 := Int.le_ceil ((lo - R) / c0)
  have e3 : (lo + R) / c0 - (lo - R) / c0 = 2 * R / c0 := by ring
  have e4 : 2 * R / c0 ≤ 2 * |R| / c0 := by gcongr; exact le_abs_self R
  have e5 : (0 : ℝ) ≤ 2 * |R| / c0 := by positivity
  rcases le_or_gt 0 (⌊(lo + R) / c0⌋ + 1 - ⌈(lo - R) / c0⌉) with h | h
  · have e : ((⌊(lo + R) / c0⌋ + 1 - ⌈(lo - R) / c0⌉).toNat : ℝ) =
        ((⌊(lo + R) / c0⌋ + 1 - ⌈(lo - R) / c0⌉ : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [e]; push_cast; linarith
  · rw [Int.toNat_eq_zero.2 h.le]; simp only [Nat.cast_zero]; linarith
theorem countA (hn : 0 < n) (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) {c0 : ℝ} (hc : 0 < c0)
    (hmem : ∀ γ ∈ Gam K n c0, ∃ (η : GL (Fin n) K) (m : ℤ), γ = rationalToAdelicGL₄ K _ η * scA (aI c0) ^ m)
    {Ω : Set (GA K (Fin n))} (hΩ : IsCompact Ω) {ω Y : Set (GL (Fin n) (AdeleRingProduct K))} (hω : IsCompact ω)
    (hY : IsCompact Y) : ∃ (N : GA K (Fin n) → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
    (∀ g x, {γ : Gam K n c0 | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧
      ({γ : Gam K n c0 | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
    ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → jG g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hΩ1 : IsCompact (pj '' Ω) := hΩ.image AutomorphicRepresentationsGL.continuous_normOneProj
  obtain ⟨N1, b1, p1, b10, N11, cnt, bd⟩ := (UnitaryTraceComparison.ConstantTermAnalysis.hd χ n).count hΩ1 hω hY
  obtain ⟨R, hR⟩ := hΩ.exists_bound_of_continuousOn AutomorphicRepresentationsGL.continuous_logNormDet.continuousOn
  have tc : Continuous fun u : GL (Fin n) (AdeleRingProduct K) => AutomorphicRepresentationsGL.tG (UnitaryTraceComparison.ConstantTermAnalysis.adelicPointsHom u) := AutomorphicRepresentationsGL.continuous_logNormDet.comp UnitaryTraceComparison.ConstantTermAnalysis.adelicPointsHom_continuous
  obtain ⟨L1, hL1⟩ := hω.exists_bound_of_continuousOn tc.continuousOn
  obtain ⟨L2, hL2⟩ := hY.exists_bound_of_continuousOn tc.continuousOn
  set M : ℝ := 2 * |R| / c0 + 1
  have M1 : 1 ≤ M := by have : 0 ≤ 2 * |R| / c0 := by positivity
                        linarith
  choose η m hηm using hmem
  have tγ : ∀ γ (h : γ ∈ Gam K n c0), AutomorphicRepresentationsGL.tG γ = m γ h * c0 := fun γ h => by
    conv_lhs => rw [hηm γ h]
    rw [AutomorphicRepresentationsGL.logNormDet_mul, logModulus_ratG_eq_zero, tGa_zpow, AutomorphicRepresentationsGL.tG_scA_aI]; ring
  have pγ : ∀ γ (h : γ ∈ Gam K n c0), (pj γ).1 = rationalToAdelicGL₄ K _ (η γ h) := fun γ h => by
    conv_lhs => rw [hηm γ h]
    rw [AutomorphicRepresentationsGL.normOneProj_mul, pj_scA_zpow_eq_one hn, mul_one, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem _⟩]
  refine ⟨fun g => M * N1 (pj g), M * b1 * Real.exp (|L1| + |L2|) ^ p1, 2 * p1, by positivity,
    fun g => one_le_mul_of_one_le_of_one_le M1 (N11 _), fun g x => ?_, fun g υ hυ k hk τ h h0 hτ e => ?_⟩
  · let F : Gam K n c0 → G1 K (Fin n) × ℤ := fun γ => (pj γ.1, m γ.1 γ.2)
    have Fi : Function.Injective F := fun γ γ' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [F] at e1 e2
      refine Subtype.ext ?_
      rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj γ.1, ← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj γ'.1, tγ _ γ.2, tγ _ γ'.2, e1, e2]
    obtain ⟨Tf, Tc⟩ := ncard_T (lo := AutomorphicRepresentationsGL.tG g - AutomorphicRepresentationsGL.tG x) (R := R) hc
    obtain ⟨Af, Ac⟩ := cnt (pj g) (pj x)
    have ginv : AutomorphicRepresentationsGL.tG g⁻¹ = - AutomorphicRepresentationsGL.tG g := by
      have := AutomorphicRepresentationsGL.logNormDet_mul g g⁻¹; rw [mul_inv_cancel, tGa_one] at this; linarith
    have mp : MapsTo F {γ : Gam K n c0 | g⁻¹ * γ.1 * x ∈ Ω}
        ((Subtype.val '' {γ : Γ1 K (Fin n) | (pj g)⁻¹ * γ.1 * pj x ∈ pj '' Ω}) ×ˢ
          {z : ℤ | |z * c0 - (AutomorphicRepresentationsGL.tG g - AutomorphicRepresentationsGL.tG x)| ≤ R}) := fun γ hγ => by
      refine ⟨⟨⟨pj γ.1, AutomorphicRepresentationsGL.mem_Γ1.2 ⟨η γ.1 γ.2, (pγ _ γ.2).symm⟩⟩, ⟨_, hγ, ?_⟩, rfl⟩, ?_⟩
      · simp only [AutomorphicRepresentationsGL.normOneProj_mul]; rw [show pj g⁻¹ = (pj g)⁻¹ from map_inv (pjH (K := K) (n := n)) g]
      · have := hR _ hγ
        rw [Real.norm_eq_abs, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul, ginv, tγ _ γ.2] at this
        show |(m γ.1 γ.2 : ℝ) * c0 - _| ≤ R
        convert this using 2; ring
    have fin := (Af.image Subtype.val).prod Tf
    refine ⟨Finite.of_injOn mp Fi.injOn fin, ?_⟩
    rw [one_mul, Real.rpow_one]
    refine (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp Fi.injOn fin)).trans ?_
    rw [ncard_prod, Nat.cast_mul, ncard_image_of_injective _ Subtype.val_injective, mul_comm]
    exact mul_le_mul Tc (by simpa using Ac) (Nat.cast_nonneg _) (by positivity)
  · have eg : g = UnitaryTraceComparison.ConstantTermAnalysis.adelicPointsHom υ * UnitaryTraceComparison.ConstantTermAnalysis.aA τ * UnitaryTraceComparison.ConstantTermAnalysis.adelicPointsHom k := by
      rw [UnitaryTraceComparison.ConstantTermAnalysis.aA, ← map_mul, ← map_mul, ← e]; rfl
    have tg : |AutomorphicRepresentationsGL.tG g| ≤ |L1| + |L2| + h := by
      have a1 := (hL1 υ hυ).trans (le_abs_self _)
      have a2 := (hL2 k hk).trans (le_abs_self _)
      have a3 := UnitaryTraceComparison.ConstantTermAnalysis.C.abs_tG_aA_le (K := K) hn hτ
      rw [Real.norm_eq_abs] at a1 a2
      rw [eg, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul]
      refine (abs_add_three _ _ _).trans ?_
      linarith
    have e1 : (UnitaryTraceComparison.ConstantTermAnalysis.j1 K n) (pj g) = υ * aT (τ + fun _ => -AutomorphicRepresentationsGL.tG g) * k := by
      show jG (scA (aI (-AutomorphicRepresentationsGL.tG g)) * g) = _
      rw [map_mul, UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, e, LocalHarmonicAnalysis.FlathNumberField.aT_add]
      exact central_mul_mul_mul_comm (fun x => aT_c _ x) _ _ _
    have := bd (pj g) υ hυ k hk _ (h + |AutomorphicRepresentationsGL.tG g|) (by positivity) (fun i => by
      simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]; linarith [hτ i]) e1
    have h2 : Real.exp (h + |AutomorphicRepresentationsGL.tG g|) ^ p1 ≤ Real.exp (|L1| + |L2|) ^ p1 * Real.exp h ^ (2 * p1) := by
      rw [pow_mul, ← mul_pow]
      gcongr
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc M * N1 (pj g) ≤ M * (b1 * Real.exp (h + |AutomorphicRepresentationsGL.tG g|) ^ p1) := by gcongr
      _ ≤ M * (b1 * (Real.exp (|L1| + |L2|) ^ p1 * Real.exp h ^ (2 * p1))) := by gcongr
      _ = _ := by ring
end SimpleTraceFormula.CuspFormSmoothing
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.CuspFormSmoothing
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL adelicUnipotent_rational₂ adelicUnipotent_add₂ uA continuous_adelicUnipotent₂ adelicUnipotent_mem_radical₂
section abs
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem exists_quotientMeasure_unipotent [Countable Γ] (emb : IsClosedEmbedding j) (fin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η) (c : ι) [LocallyCompactSpace (ComapUnipotentRadical j c)] : ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E := by
  have : DiscreteTopology Γ := disc_of_inter fin
  obtain ⟨C, c1, c3⟩ := D.cocpt
  choose q hq using c3
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact (((isClosed_unipotentRadicalGL _).preimage emb.continuous).isClosedEmbedding_subtypeVal.isCompact_preimage
    (emb.isCompact_preimage ((isCompact_univ_pi fun _ : ι × ι => c1).image (continuous_radicalElement (c := c))))) fun u => ?_
  obtain ⟨y, yΓ, ey⟩ := rat (uX c (of fun a b => q (ent (j u.1) (a, b))))
  have ey' : j y = uA c (fun p => D.φ (q (ent (j u.1) p))) := ey.trans (FlathNumberField.radicalElement_rational (c := c) (D := D) (fun p => q (ent (j u.1) p))).symm
  refine ⟨⟨y, by rw [Subgroup.mem_comap, ey']; exact mem_unipotentRadicalGL.2 (radicalElement_mem_radical _)⟩, yΓ,
    (fun p => D.φ (q (ent (j u.1) p))) + ent (j u.1), fun p _ => ?_, ?_⟩
  · rw [Pi.add_apply, add_comm]; exact hq _
  · rw [FlathNumberField.radicalElement_add, radicalElement_entries (mem_unipotentRadicalGL.1 u.2), Subgroup.coe_mul, map_mul, ey']
end abs
section GA
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem nh_jG_of_exists_lt (c : Fin n) (hc : ∃ b, c < b) : ComapUnipotentRadical (jG (K := K) (ι := Fin n)) c ∈ AdelicUnipotentRadicals K n := by
  refine ⟨c, hc, Subgroup.ext fun u => ?_⟩
  rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem exists_mem_lattice_eq_rational (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) (c : ℝ) (η : GL (Fin n) K) : ∃ h ∈ Gam K n c, jG h = (adK χ).rat η :=
  ⟨_, rat_gam c η, rfl⟩
theorem mkA (c : Fin n) (u : GL (Fin n) (AdeleRingProduct K)) (h : Rad (wc c) u.val) : ∃ g, jG g = u := ⟨_, jG_tG_eq_self u⟩
end GA
end SimpleTraceFormula.CuspFormSmoothing
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.CuspFormSmoothing
section abs
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL adelicUnipotent_rational₂ adelicUnipotent_add₂ uA continuous_adelicUnipotent₂ adelicUnipotent_mem_radical₂
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)}
theorem ker_of (emb : IsClosedEmbedding j) {α : H → ℂ} (ac : Continuous α) (as : HasCompactSupport α)
    {a : (ι → ι → R) → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) {b : H → ℂ} {C : ℝ} (hb : ∀ g, ‖b g‖ ≤ C)
    (e : ∀ y ∈ (pF.comp j).ker, ∀ g, α (y * g) = a (matL (j (y * g))) * b g) :
    Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) α := by
  have ind : ∀ V ∈ 𝓝 (1 : H), ∃ V' ∈ 𝓝 (1 : GL ι (R × B)), j ⁻¹' V' ⊆ V := fun V hV => by
    rw [emb.isInducing.nhds_eq_comap, map_one] at hV; exact mem_comap.1 hV
  refine ⟨ac, as, fun V hV => ?_, fun g => matL (j g), fun g => FlathNumberField.lL (matL (j g) - matL (1 : GL ι (R × B))),
    Fintype.card ι, C, a, b, continuous_archimedeanMatrix₂.comp emb.continuous, by positivity, fun g x => by simp only [FlathNumberField.step_leftMul_archimedeanMatrix, map_mul],
    fun g => (FlathNumberField.norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)), ha, hb, e⟩
  obtain ⟨V', hV', hVV⟩ := ind V hV
  obtain ⟨δ, d0, hδ⟩ := near_L hV'
  exact ⟨δ, d0, fun y hy hd => hVV (hδ _ hy (le_trans (by simp [dL]) hd))⟩
end abs
section GA
open AutomorphicRepresentationsGL (GA)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG adK ArchimedeanCompletionProduct pF pI dL)
open LocalHarmonicAnalysis.CuspFormDecay (Ker)
open AutomorphicRepresentationsGL (CP)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem kernel_smooth_testFunction_adelic {A : ArchimedeanGL₄ K n → ℂ} {f : GF K n → ℂ} (Ac : Continuous A) (hA : SmI A) (hf : IsLocallyConstantCompactSupport₂ f) :
    Ker (Fin n → Fin n → ArchimedeanCompletionProduct K) (pF.comp (jG (K := K) (ι := Fin n))).ker (fun g : GA K (Fin n) => dL (jG (K := K) (ι := Fin n) g))
      (fun x : GA K (Fin n) => A x.1 * f x.2) := by
  obtain ⟨As, Φ, hΦ, eΦ⟩ := hA
  obtain ⟨C, hC⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin n → Fin n → ArchimedeanCompletionProduct K =>
      ((fun w i j => (M i j).1 w, fun w i j => (M i j).2 w) :
        (AutomorphicRepresentationsGL.RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ))) := by fun_prop
  refine ker_of (j := jG (K := K) (ι := Fin n)) isClosedEmbedding_jG ((Ac.comp continuous_fst).mul (hf.1.continuous.comp continuous_snd)) ?_
    (hΦ.comp hL) (b := fun g => f g.2) (C := C) (fun g => hC _) fun y hy g => ?_
  · refine HasCompactSupport.intro (As.isCompact.prod hf.2.isCompact) fun x hx => ?_
    by_cases h1 : x.1 ∈ tsupport A
    · have h2 : x.2 ∉ tsupport f := fun h2 => hx ⟨h1, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  · have y2 : y.2 = 1 := hy
    simp only [Prod.snd_mul, y2, one_mul, Function.comp_apply]
    rw [eΦ]; rfl
theorem awA [LG (GF K n)] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GF K n)) {A : ArchimedeanGL₄ K n → ℂ} {f : GF K n → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    ∀ᶠ w in 𝓝 (1 : GL (Fin n) (AdeleRingProduct K)), pI w = 1 → ∀ y z : GA K (Fin n), jG y = w →
      (fun x : GA K (Fin n) => A x.1 * f x.2) (y⁻¹ * z) = (fun x : GA K (Fin n) => A x.1 * f x.2) z := by
  obtain ⟨J, Jo, -, hJ⟩ := SimpleTraceFormula.SmoothConvolutionOperator.ex_bi lg hf
  have pc : Continuous (pF : GL (Fin n) (AdeleRingProduct K) → _) := SymplecticTransfer.glMap_cont continuous_snd
  filter_upwards [(pc.tendsto' 1 1 (map_one _)).eventually (Jo.mem_nhds J.one_mem)] with w hw h1 y z e
  subst e
  have hI : ∀ a b, ((jG y).val a b).1 = (1 : Matrix (Fin n) (Fin n) (ArchimedeanCompletionProduct K)) a b := fun a b => by
    have := congrArg (fun g : GL (Fin n) (ArchimedeanCompletionProduct K) => g.val a b) h1; simpa using this
  have y1 : y.1 = 1 := by
    refine Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => ?_))
      (funext fun w => Units.ext (Matrix.ext fun a b => ?_))
    · show ((jG y).val a b).1.1 w = (1 : Matrix (Fin n) (Fin n) ℝ) a b
      rw [hI]; simp only [Matrix.one_apply]; split_ifs <;> rfl
    · show ((jG y).val a b).1.2 w = (1 : Matrix (Fin n) (Fin n) ℂ) a b
      rw [hI]; simp only [Matrix.one_apply]; split_ifs <;> rfl
  have y2 : y.2 ∈ J := hw
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, y1, inv_one, one_mul]
  rw [(hJ _ (inv_mem y2) z.2).1]
end GA
end SimpleTraceFormula.CuspFormSmoothing
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem smoothedCuspFormsBounded_of_adelicGroupProperties : AdelicGroupProperties → SmoothedCuspFormsBounded₂ := by
  intro sf K _ _ n c _ _ μ _ D hD hn hc a f ha hf φ hφ
  have s := sf K n
  haveI := s.lgF
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hmem : ∀ γ ∈ Gam K n c, ∃ (η : GL (Fin n) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  have g1 := CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) c0)) =>
    CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K n c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g4 := CuspFormSmoothing.kernel_smooth_testFunction_adelic (s.smoothInverse a ha).1 ha hf
  have g5 := CuspFormSmoothing.awA (A := a) s.tdF hf
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  obtain ⟨C, hC⟩ := CuspFormSmoothing.gen (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) P μ hD
    (fun c0 hc0 => CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG g1 g2 (fun c0 _ => g3 c0 inferInstance) CuspFormSmoothing.mkA (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) g4 g5 φ hφ
  exact ⟨C, fun g => hC g⟩
end SimpleTraceFormula
end
end
