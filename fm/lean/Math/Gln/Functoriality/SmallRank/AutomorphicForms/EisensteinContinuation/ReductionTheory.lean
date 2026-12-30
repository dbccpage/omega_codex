import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.SphericalData
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open scoped Pointwise
theorem AD_inv {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal τ d) :
    (d.1⁻¹).val = diagonal fun i => ((fun _ => Real.exp (-τ i), 1) : RR F S0) := by
  rw [Matrix.coe_units_inv, h.2]
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; ext <;> simp [← Real.exp_add]
theorem exists_abDet_div_pow_le_HA {z : Fin n} (hz : ∀ i, i ≤ z) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ τ d,
    IsArchimedeanDiagonal τ d → ∃ γ, abDet d / (N * Real.exp (2 * τ z) + δ) ^ Fintype.card (InfinitePlace F) ≤
      AdelicIwasawaHeight (ιG S0 γ * (x * mA d)) := by
  obtain ⟨N, hN⟩ := dirichlet (F := F) (S0 := S0) hδ
  refine ⟨N, fun x hx τ d hd => ?_⟩
  obtain ⟨a, ha, u, hu, rfl⟩ := E6.exists_borelRadical_decomposition hx
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  obtain ⟨p, p1, p2, q, q1, q2, q3⟩ := hN (b.1 z z, b'.1 z z)
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let γ : Sp n F := sl2 z 0 (-(p : F)⁻¹) p q (by simp [p0])
  have bl : ∀ {A : Type} [CommRing A] (φ : F →+* A), (spMap φ γ).val.toBlocks₂₁ = diagonal (Pi.single z (p : A)) ∧
      (spMap φ γ).val.toBlocks₂₂ = diagonal (Function.update 1 z (φ q)) := fun φ => by
    simp only [spMap, γ, sl2, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, diagonal_map (map_zero φ),
      diagonal_eq_diagonal_iff]
    constructor <;> intro i <;> by_cases h : i = z <;> simp [h]
  obtain ⟨u1, u2⟩ := E6.mem_leviUnipotentRadical_iff_components.1 ha
  have h2 : ∀ v, GeneralLinearGroup.map (evS v) d.1 = 1 := fun v => Units.ext (by
    show d.1.val.map _ = _
    rw [hd.2, diagonal_map (map_zero _)]; exact diagonal_one)
  refine ⟨γ, ?_⟩
  rw [adelicHeight_eq_prod_local, abDet_AD hd, Real.exp_nat_mul, ← div_pow, ← Finset.card_univ, ← Finset.prod_const, mul_assoc]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_).trans (le_mul_of_one_le_right
    (Finset.prod_nonneg fun _ _ => (realHeight_pos _).le) (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun v _ => ?_) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun v => ?_)))
  · have := exp_sum_div_le_Hr_mul hz (p := p) (by exact_mod_cast p1) (bl (re w)).1 (bl (re w)).2 (u1.map (evR w)) (symMap (evR w) b)
      (q1 w) (d := GeneralLinearGroup.map (evR w) d.1) (τ := τ) (by
        show d.1.val.map _ = _
        rw [hd.2, diagonal_map (map_zero _)]; rfl) (by
        show (d.1⁻¹).val.map _ = _
        rw [AD_inv hd, diagonal_map (map_zero _)]; rfl)
    rw [mul_assoc] at this
    refine le_trans ?_ this
    gcongr
  · have := one_le_Hv_mul_mS_mul_nS hz (bl (toV v.1)).1 (bl (toV v.1)).2 (u1.map (evS v)) (symMap (evS v) b) (q2 v)
    refine this.trans_eq (congrArg LocalIwasawaHeight (congrArg _ ?_))
    show _ = _ * mS (GeneralLinearGroup.map (evS v) d.1)
    rw [h2, siegelLevi_one₂, mul_one]; rfl
  · have := one_le_Hv_mul_mS_mul_nS hz (bl (toV v.1)).1 (bl (toV v.1)).2 (u2.map (finiteAdeleEval v)) (symMap (finiteAdeleEval v) b') (q3 v)
    refine this.trans_eq (congrArg LocalIwasawaHeight ?_)
    show _ = spMap (finiteAdeleEval v) (spMap (toFiniteAdelesAway F S0) γ * (mS a.2 * nS b' * mS d.2))
    rw [hd.1, siegelLevi_one₂, mul_one, spMap_mul, spMap_mul, spMap_siegelLevi, spMap_siegelUnipotent]
    rfl
theorem near_max (hG : GodementModerateGrowth (F := F) S0 n) (g : GA F S0 n) : ∃ γ, ∀ γ', AdelicIwasawaHeight (ιG S0 γ' * g) ≤ 2 * AdelicIwasawaHeight (ιG S0 γ * g) := by
  obtain ⟨Rp, hR⟩ := GlobalIntertwining.exists_siegelCosetRepresentatives (F := F) (n := n)
  obtain ⟨B, r, h⟩ := hG Rp hR (n + 2) (by linarith)
  have bd : BddAbove (Set.range fun γ => AdelicIwasawaHeight (ιG S0 γ * g)) := ⟨max 1 (B * (1 + htA g) ^ r), by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨t, ⟨h1, a, b, rfl⟩, -⟩ := hR γ
    have := h g {⟨t, h1⟩}
    rw [Finset.sum_singleton] at this
    dsimp only
    rw [ιG_mul, ιG_mul, mul_assoc, mul_assoc, E6.adelicHeight_rational_levi_mul, E6.adelicHeight_siegelRadical_mul (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩))]
    rcases le_total (AdelicIwasawaHeight (ιG S0 t * g)) 1 with e | e
    · exact e.trans (le_max_left _ _)
    · refine le_trans ?_ (this.trans (le_max_right _ _))
      simpa using Real.rpow_le_rpow_of_exponent_le e (show (1 : ℝ) ≤ n + 2 by linarith [n.cast_nonneg (α := ℝ)])⟩
  have p : 0 < ⨆ γ, AdelicIwasawaHeight (ιG S0 γ * g) := (adelicHeight_pos _).trans_le (le_ciSup bd 1)
  obtain ⟨γ, hγ⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  exact ⟨γ, fun γ' => by linarith [le_ciSup bd γ']⟩
theorem symplecticReductionTheory_of_siegel_godement (e2 : E2Siegel F S0) (hG : GodementModerateGrowth (F := F) S0 n) : SymplecticReductionTheory (F := F) S0 n := fun hn => by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ω, Ω, c, -, hΩ, h1, h2⟩ := e2 (Fin n)
  have hY := (hΩ.image E4.continuous_adelicSiegelLevi).mul (E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n))
  set Y := mA '' Ω * AdelicMaximalCompactSp S0 n
  obtain ⟨c1, c0, -, hc⟩ := GodementMeasure.exists_const_mul_HA_le_HA_mul_of_isCompact hY
  obtain ⟨c2, hc2⟩ := hY.bddAbove_image continuous_adelicHeight.continuousOn
  obtain ⟨D, d1, d2, d3⟩ := cpt_torus (hY.mul (E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)))
  obtain ⟨K, k1, k2, k3⟩ := cocompact_rational_maximal_unipotent (F := F) (S0 := S0) (n := n)
  let z : Fin n := ⟨n - 1, by omega⟩
  have hz : ∀ i, i ≤ z := fun i => Fin.le_def.2 (by simp only [z]; omega)
  let δ : ℝ := min (1 / 2) (c1 / (8 * (|c2| + 1)))
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN⟩ := exists_abDet_div_pow_le_HA (F := F) (S0 := S0) hz δ0
  refine ⟨K * mA '' D, min (Real.exp (-c)) (δ / (N + 1)), ⟨k1.mul (d1.image E4.continuous_adelicSiegelLevi), ?_⟩,
    lt_min (Real.exp_pos _) (by positivity), fun g => ?_⟩
  · rintro _ ⟨u, hu, _, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨u, k2 hu, d, (d2 d hd).1, (d2 d hd).2, rfl⟩
  obtain ⟨γ1, m1⟩ := near_max hG g
  obtain ⟨a, u, hu, k, hk, e1⟩ := adelic_iwasawa_siegel (ιG S0 γ1 * g)
  obtain ⟨γ2, υ, hυ, τ, d, κ, hκ, hd, hτ, e2⟩ := h2 a
  have hυ' : υ ∈ LeviUnipotentRadical F S0 n := E6.mem_leviUnipotentRadical_iff_components.2 ⟨fun i j h => (h1 υ hυ i j h).1, fun i j h => (h1 υ hυ i j h).2⟩
  have UB : ∀ u ∈ adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), u ∈ adelicUnipotentRadicalSp S0 (wtB n) := fun u hu => by
    obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu; exact E6.nA_mem_radA_wtB _ _
  obtain ⟨x, hx, y, hy, e⟩ : ∃ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∃ y ∈ Y, ιG S0 (mS γ2 * γ1) * g = x * mA d * y :=
    ⟨mA υ * (mA (d * κ) * u * (mA (d * κ))⁻¹), mul_mem (E6.adelicSiegelLevi_mem_borelRadical hυ') (UB _ (mA_conj_mem_siegelRadical _ hu)), mA κ * k,
      ⟨_, ⟨κ, hκ, rfl⟩, k, hk, rfl⟩, by
      rw [ιG_mul, mul_assoc, e1, ← adelicLevi_rational₂, ← mul_assoc, ← mul_assoc, ← adelicSiegelLevi_mul, e2, adelicSiegelLevi_mul, adelicSiegelLevi_mul, adelicSiegelLevi_mul]; group⟩
  have dD : IsAdelicDiagonal d := ⟨hd.2 ▸ isDiag_diagonal _, hd.1 ▸ isDiag_one⟩
  have last : δ / (N + 1) ≤ Real.exp (2 * τ z) := by
    by_contra! hlt
    obtain ⟨γ, hγ⟩ := hN x hx τ d hd
    have a1 := (hc (ιG S0 γ * (x * mA d)) y hy)
    rw [mul_assoc, ← e, ← mul_assoc _ _ g, ← ιG_mul] at a1
    have a2 : AdelicIwasawaHeight (ιG S0 γ1 * g) ≤ abDet d * (|c2| + 1) := by
      rw [← E6.adelicHeight_rational_levi_mul γ2, ← mul_assoc, ← ιG_mul, e, mul_assoc, E6.adelicIwasawaHeight_borelRadical_mul hx, HA_mA_mul_eq_abDet_mul]
      exact mul_le_mul_of_nonneg_left ((hc2 ⟨y, hy, rfl⟩).trans (by linarith [le_abs_self c2])) (abDet_pos _).le
    have a3 : (N * Real.exp (2 * τ z) + δ) ^ Fintype.card (InfinitePlace F) ≤ 2 * δ := by
      have b1 : N * Real.exp (2 * τ z) + δ ≤ 2 * δ := by
        rw [lt_div_iff₀ (by positivity)] at hlt
        nlinarith [Real.exp_pos (2 * τ z)]
      have b2 : 2 * δ ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (c1 / (8 * (|c2| + 1)))]
      exact (pow_le_of_le_one (by positivity) (b1.trans b2) Fintype.card_ne_zero).trans b1
    have a4 : abDet d / (2 * δ) ≤ _ := (div_le_div_of_nonneg_left (abDet_pos _).le (by positivity) a3).trans hγ
    have a5 := (mul_le_mul_of_nonneg_left a4 c0.le).trans (a1.trans ((m1 _).trans
      (mul_le_mul_of_nonneg_left a2 zero_le_two)))
    have a6 : δ * (8 * (|c2| + 1)) ≤ c1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at a5
    have := abDet_pos d
    nlinarith
  obtain ⟨x1, hx1, d', hd', k', hk', rfl⟩ := adelic_iwasawa_borel_symplectic y
  obtain ⟨γ3, h3⟩ := k3 _ (mul_mem hx (mA_conj_mem_radA_wtB dD hx1))
  obtain ⟨j, -, hj⟩ := Set.exists_max_image (Set.univ : Set (MaximalParabolicIndex n)) (fun i => root τ i.1)
    (Set.Finite.of_finite_image (f := Subtype.val) ((Set.finite_le_nat n).subset (by
      rintro _ ⟨i, -, rfl⟩; exact i.2.2)) Subtype.val_injective.injOn) ⟨⟨n, hn, le_rfl⟩, trivial⟩
  refine ⟨γ3 * (mS γ2 * γ1), j, _, _, ⟨_, h3, _, ⟨d', d3 x1 hx1 d' hd' ⟨_, hy, _, inv_mem_KA hk', by simp⟩, rfl⟩, rfl⟩,
    τ, d, hd, k', hk', ?_, rfl, fun i => ⟨?_, hj i trivial⟩⟩
  · have : mA d' * mA d = mA d * mA d' := by
      rw [← adelicSiegelLevi_mul, ← adelicSiegelLevi_mul]
      exact congrArg mA (Prod.ext (diag_comm hd'.1 dD.1) (diag_comm hd'.2 dD.2))
    rw [ιG_mul, mul_assoc, e]
    dsimp only
    rw [mul_assoc _ (mA d') (mA d), this]; group
  · obtain ⟨i, i1, i2⟩ := i
    unfold root
    split_ifs with h
    · refine (min_le_left _ _).trans (Real.exp_le_exp.2 ?_)
      simp only [τx, dif_pos h, dif_pos (show i - 1 < n by omega)]
      exact hτ _ _ (Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 (by simp only; omega)))
    · obtain rfl : i = n := by simp only at h; omega
      simp only [τx, dif_pos (show i - 1 < i by omega)]
      exact (min_le_right _ _).trans last
theorem inS (e2 : E2Siegel F S0) (l : LeviMeasureData F S0 n) (hs : InSpecL l) : SiegelSetExists (F := F) S0 n := fun hn =>
  siegelSets_of_symplecticReductionTheory (symplecticReductionTheory_of_siegel_godement e2 (inGod hn l hs WhittakerFunctionals.qU)) hn
end EisensteinContinuation.C
