import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.UnitDeterminant
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Level
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_conv
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

def AbsExponentSum {n : ℕ} (μ : Fin n → ℤ) : ℕ := ∑ i, (μ i).natAbs

theorem sum_fin_prod {n : ℕ} {g : ℤ → ℝ} (h0 : ∀ z, 0 ≤ g z) (hg : Summable g) :
    Summable fun a : Fin n → ℤ => ∏ i, g (a i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have h := hg.mul_of_nonneg ih h0 (fun a => Finset.prod_nonneg fun i _ => h0 _)
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
    refine h.congr fun p => ?_
    simp [Fin.prod_univ_succ]

theorem series {B η : ℝ} (hB : 1 ≤ B) (h0 : 0 < η) (h1 : η < 1) :
    ∃ C0 : ℝ, ∀ σ : ℝ, C0 < σ → ∀ (n D : ℕ),
      Summable fun a : Fin n → ℤ => if ∀ i, -(D : ℤ) ≤ a i then B ^ AbsExponentSum a * (η ^ σ) ^ (∑ i, a i) else 0 := by
  refine ⟨Real.log B / (-Real.log η), fun σ hσ n D => ?_⟩
  have hl : 0 < -Real.log η := neg_pos.2 (Real.log_neg h0 h1)
  have hw : 0 < η ^ σ := Real.rpow_pos_of_pos h0 σ
  have hB0 : 0 < B := one_pos.trans_le hB
  have hlt : B * η ^ σ < 1 := by
    rw [← Real.log_neg_iff (mul_pos hB0 hw), Real.log_mul hB0.ne' hw.ne', Real.log_rpow h0]
    have := (div_lt_iff₀ hl).1 hσ
    linarith
  let g : ℤ → ℝ := fun z => if -(D : ℤ) ≤ z then B ^ z.natAbs * (η ^ σ) ^ z else 0
  have hg0 : ∀ z, 0 ≤ g z := fun z => by simp only [g]; split_ifs <;> positivity
  have hg : Summable g := by
    have hi : Function.Injective fun j : ℕ => (j : ℤ) - D := fun a b h => by simpa using h
    refine (hi.summable_iff fun z hz => ?_).1 ?_
    · refine if_neg fun h => hz ⟨(z + D).toNat, ?_⟩
      show ((z + D).toNat : ℤ) - D = z
      omega
    · refine Summable.of_nonneg_of_le (fun j => hg0 _) (fun j => ?_)
        ((summable_geometric_of_lt_one (mul_pos hB0 hw).le hlt).mul_left (B ^ D * (η ^ σ) ^ (-(D : ℤ))))
      simp only [Function.comp, g, if_pos (show -(D : ℤ) ≤ (j : ℤ) - D by omega)]
      rw [sub_eq_add_neg (j : ℤ) (D : ℤ), zpow_add₀ hw.ne', zpow_natCast, mul_pow]
      calc B ^ ((j : ℤ) + -(D : ℤ)).natAbs * ((η ^ σ) ^ j * (η ^ σ) ^ (-(D : ℤ)))
          ≤ B ^ (D + j) * ((η ^ σ) ^ j * (η ^ σ) ^ (-(D : ℤ))) := by gcongr; omega
        _ = _ := by rw [pow_add]; ring
  refine (sum_fin_prod hg0 hg (n := n)).congr fun a => ?_
  by_cases h : ∀ i, -(D : ℤ) ≤ a i
  · rw [if_pos h]
    simp only [g, if_pos (h _)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, AbsExponentSum]
    congr 1
    have : ∀ S : Finset (Fin n), ∏ i ∈ S, (η ^ σ) ^ a i = (η ^ σ) ^ ∑ i ∈ S, a i := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hw.ne']
    exact this _
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem chain {n : ℕ} {μ : Fin n → ℤ} {c : ℕ} (h : ∀ i j : Fin n, j.val = i.val + 1 → μ j - c ≤ μ i)
    (i j : Fin n) (hij : i ≤ j) : μ j - (n * c : ℕ) ≤ μ i := by
  suffices ∀ (d : ℕ) (j : Fin n), j.val = i.val + d → μ j - (d * c : ℕ) ≤ μ i by
    have h1 := this (j.val - i.val) j (by have : i.val ≤ j.val := hij; omega)
    have h2 : (j.val - i.val) * c ≤ n * c := Nat.mul_le_mul_right c (by omega)
    omega
  intro d
  induction d with
  | zero => intro j hj; simp [Fin.ext (show j.val = i.val by omega)]
  | succ d ih =>
    intro j hj
    have h1 := ih ⟨i.val + d, by omega⟩ rfl
    have h2 := h ⟨i.val + d, by omega⟩ j (by simp; omega)
    have h3 : (d + 1) * c = d * c + c := by ring
    omega

variable {x : LocalCorrespondence.LF} {n : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩

theorem q1 (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem norm_whittaker_unipotent_mul₂ {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    {u : x.G n} (hu : ArtinGaloisProofs.a5x_one.IsUnitriangularElement u) (g : x.G n) : ‖W (u * g)‖ = ‖W g‖ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  show ‖Λ (σ.π (u * g) a)‖ = ‖Λ (σ.π g a)‖
  rw [map_mul, Module.End.mul_apply, hΛ u hu.1 hu.2, norm_mul, Circle.norm_coe, one_mul]

theorem gauge_tr (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    {A : ℝ} (hA : 1 ≤ A) (hg : GaugeA D W A) (θ : x.Kˣ) (hθ : ‖θ.val‖ = (x.q : ℝ)⁻¹)
    {X : Type} [TopologicalSpace X] [CompactSpace X] (φ : X → x.G n) (hφ : Continuous fun k => (φ k).val) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (μ : Fin n → ℤ) (k : X),
      ‖LocalCorrespondence.ev W (diagonal (fun i => (θ ^ μ i).val) * (φ k).val)‖ ≤ C * A ^ AbsExponentSum μ ∧
      (LocalCorrespondence.ev W (diagonal (fun i => (θ ^ μ i).val) * (φ k).val) ≠ 0 →
        ∀ i j : Fin n, j.val = i.val + 1 → μ j - c ≤ μ i) := by
  obtain ⟨c, C, hc⟩ := hg
  obtain ⟨Λ, a, hΛ, hWe⟩ := id hW
  obtain ⟨V, hV, hinv⟩ := ArtinGaloisProofs.a5x_wg1.level σ a
  have hcov : ∀ k₀ ∈ (Set.univ : Set X), {k : X | ((φ k₀)⁻¹ * φ k).val ∈ V} ∈ 𝓝 k₀ := fun k₀ _ => by
    refine (continuous_const.matrix_mul hφ).continuousAt.preimage_mem_nhds (t := V) (x := k₀)
      (f := fun k => ((φ k₀)⁻¹).val * (φ k).val) ?_
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact hV
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ hcov
  choose u ν κ hu e using fun k₀ => ArtinGaloisProofs.a5x_one.exists_iwasawa_unitriangular_torus_compact D (φ k₀)
  let N : ℕ := ∑ k₀ ∈ t, AbsExponentSum (ν k₀)
  refine ⟨c + 2 * N, max C 0 * A ^ N, by positivity, fun μ k => ?_⟩
  obtain ⟨k₀, hk₀, hk⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ k))
  let d : x.G n := SymplecticTransfer.dg fun i => θ ^ μ i
  have hd : d.val = diagonal fun i => (θ ^ μ i).val := SymplecticTransfer.diagonalGL_val _
  let ε : Fin n → x.Kˣ := fun i => (θ * D.ϖ⁻¹) ^ μ i
  have hε : ∀ i, ‖(ε i).val‖ = 1 := fun i => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, norm_zpow, norm_mul, norm_inv, hθ,
      LocalCorrespondence.LocalFunctionalEquation.norm_pi, ArtinGaloisProofs.a5x_one.residueCard_real_eq_natCast, inv_inv, inv_mul_cancel₀ (by have := q1 x; positivity), _root_.one_zpow]
  have hk1 : (κ k₀).1 ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x n) ▸ (κ k₀).2
  have hek : SymplecticTransfer.dg ε * (κ k₀).1 ∈ RamanujanSelberg.KO x.v n :=
    (SetLike.ext_iff.1 (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x n) _).2 (mul_mem (SymplecticTransfer.diagonal_mem_integralGL_iff.2 hε) hk1)
  have hspl : d * φ k₀ = d * u k₀ * d⁻¹ * (ArtinGaloisProofs.a5x_one.tA D (μ + ν k₀) * (SymplecticTransfer.dg ε * (κ k₀).1)) := by
    have h1 : d * ArtinGaloisProofs.a5x_one.tA D (ν k₀) = ArtinGaloisProofs.a5x_one.tA D (μ + ν k₀) * SymplecticTransfer.dg ε := by
      refine Units.ext ?_
      simp only [ArtinGaloisProofs.a5x_one.tA, Units.val_mul, GeneralLinearGroup.mkOfDetNeZero, hd, SymplecticTransfer.diagonalGL_val]
      show diagonal _ * diagonal _ = diagonal _ * diagonal _
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      simp only [ε, Pi.add_apply, ← Units.val_mul]
      congr 1
      rw [mul_zpow, _root_.zpow_add, _root_.inv_zpow, mul_comm (θ ^ μ i) (D.ϖ ^ μ i)⁻¹, mul_assoc (D.ϖ ^ μ i),
        mul_left_comm (D.ϖ ^ ν k₀ i) (D.ϖ ^ μ i)⁻¹, mul_inv_cancel_left, mul_comm]
    rw [e k₀, ← mul_assoc (ArtinGaloisProofs.a5x_one.tA D (μ + ν k₀)), ← h1]
    group
  have huu : ArtinGaloisProofs.a5x_one.IsUnitriangularElement (d * u k₀ * d⁻¹) := ArtinGaloisProofs.a5x_one.UU_of_UT_val fun i j hij => by
    rw [Units.val_mul, Units.val_mul, hd, show (d⁻¹).val = diagonal (fun i => ((θ ^ μ i)⁻¹).val) by
      rw [show d⁻¹ = SymplecticTransfer.dg fun i => (θ ^ μ i)⁻¹ from (SymplecticTransfer.diagonalGL_inv₃ _).symm, SymplecticTransfer.diagonalGL_val],
      mul_diagonal, diagonal_mul, (hu k₀).ut i j hij]
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    · simp [Matrix.one_apply_ne h]
  have hWk : W (d * φ k) = W (d * φ k₀) := by
    rw [hWe]
    show Λ (σ.π (d * φ k) a) = Λ (σ.π (d * φ k₀) a)
    rw [show d * φ k = d * φ k₀ * ((φ k₀)⁻¹ * φ k) by group, map_mul σ.π, Module.End.mul_apply, hinv _ hk]
  have hev : LocalCorrespondence.ev W (diagonal (fun i => (θ ^ μ i).val) * (φ k).val) = W (d * φ k) := by
    rw [← hd, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val]
  have hnorm : ‖W (d * φ k)‖ =
      ‖LocalCorrespondence.ev W (diagonal (fun i => (D.ϖ ^ (μ + ν k₀) i).val) * (⟨_, hek⟩ : RamanujanSelberg.KO x.v n).1.val)‖ := by
    rw [hWk, hspl, norm_whittaker_unipotent_mul₂ hW huu, ArtinGaloisProofs.a5x_one.ev_t]
  have hN : ∀ i, (ν k₀ i).natAbs ≤ N := fun i =>
    (Finset.single_le_sum (f := fun i => (ν k₀ i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun k₀ => AbsExponentSum (ν k₀)) (fun _ _ => Nat.zero_le _) hk₀)
  rw [hev]
  refine ⟨?_, fun hne i j hij => ?_⟩
  · rw [hnorm]
    refine (hc _ _).2.trans ?_
    have hT : ∑ i, ((μ + ν k₀) i).natAbs ≤ AbsExponentSum μ + N :=
      (Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _).trans (by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k₀ => AbsExponentSum (ν k₀)) (fun _ _ => Nat.zero_le _) hk₀) _)
    calc C * A ^ ∑ i, ((μ + ν k₀) i).natAbs ≤ max C 0 * A ^ (AbsExponentSum μ + N) :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hA hT) (by positivity) (le_max_right _ _)
      _ = _ := by rw [pow_add]; ring
  · have h0 : LocalCorrespondence.ev W (diagonal (fun i => (D.ϖ ^ (μ + ν k₀) i).val) * (⟨_, hek⟩ : RamanujanSelberg.KO x.v n).1.val) ≠ 0 :=
      norm_ne_zero_iff.1 (hnorm ▸ norm_ne_zero_iff.2 hne)
    have := (hc _ _).1 h0 i j hij
    have := hN i
    have := hN j
    simp only [Pi.add_apply] at *
    omega

theorem box_le (D : LocalCorrespondence.Ms x) (ι : Type) [Fintype ι] (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
    (Measure.pi fun _ : ι => D.dx).real {p | ∀ i, ‖p i‖ ≤ (x.q : ℝ) ^ (R + T)} ≤
      C * ((x.q : ℝ) ^ Fintype.card ι) ^ T := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let b : ℕ → Set x.K := fun t => {y | ‖y‖ ≤ (x.q : ℝ) ^ t}
  have hb : ∀ t : ℕ, D.dx.real (b t) = (x.q : ℝ) ^ t * D.dx.real (b 0) := fun t => by
    have hball : ∀ t : ℕ, (Measure.pi fun _ : Fin 1 => D.dx) {p | ‖p‖ ≤ (x.q : ℝ) ^ t} = D.dx (b t) := fun t => by
      have : {p : Fin 1 → x.K | ‖p‖ ≤ (x.q : ℝ) ^ t} = Set.univ.pi fun _ => b t := by
        ext p
        simp [b, pi_norm_le_iff_of_nonneg, Fin.forall_fin_one]
      rw [this, Measure.pi_pi]
      simp
    have h := SymplecticTransfer.vec_ball (n := 1) (v := x.v) (Measure.pi fun _ => D.dx) (t : ℤ)
    have h0 := hball 0
    have ht := hball t
    simp only [pow_zero] at h0
    simp only [zpow_natCast, Nat.cast_one, one_mul, ArtinGaloisProofs.a5x_one.residueCard_real_eq_natCast] at h
    rw [ht, h0] at h
    simp [Measure.real, h, ENNReal.toReal_ofReal]
  refine ⟨((x.q : ℝ) ^ R * D.dx.real (b 0)) ^ Fintype.card ι, by positivity, fun T => le_of_eq ?_⟩
  have : {p : ι → x.K | ∀ i, ‖p i‖ ≤ (x.q : ℝ) ^ (R + T)} = Set.univ.pi fun _ => b (R + T) := by
    ext p; simp [b]
  rw [this, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  show ∏ _i : ι, D.dx.real (b (R + T)) = _
  rw [Finset.prod_const, Finset.card_univ, hb (R + T), pow_add, ← pow_mul, mul_comm _ T, pow_mul, ← mul_pow]
  ring

end ArtinGaloisProofs.a5y_conv
