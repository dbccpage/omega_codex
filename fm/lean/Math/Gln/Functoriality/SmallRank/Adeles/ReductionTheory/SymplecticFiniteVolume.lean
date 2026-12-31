import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SiegelSetVolume
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.KernelDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ReductionTheory
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.VolumeAndSpectrum
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.GeneralLinearFiniteVolume
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementConvergence
import Gln.Functoriality.SmallRank.Statements.MaassForms.RealPlace
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ}
open EisensteinContinuation.C EisensteinContinuation.K AdelicThetaCover
theorem AD_eq {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal τ d) : d = toG (aT τ) :=
  Prod.ext (Units.ext (h.2.trans (isArchimedeanDiagonal_toG_aT τ).2.symm)) (h.1.trans (isArchimedeanDiagonal_toG_aT τ).1.symm)
theorem ad_S {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal τ d) : (mA d).1.2 = 1 ∧ (mA d).2 = 1 := by
  refine ⟨funext fun v => ?_, by simp [mA, h.1]⟩
  have : GeneralLinearGroup.map (evS v) d.1 = 1 := Units.ext (by
    show d.1.val.map (evS v) = 1
    rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one)
  simp [mA, this]
def ρG (w : InfinitePlace F) : GA F S0 n →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ where
  toFun g := (g.1.1 w).val
  map_one' := rfl
  map_mul' _ _ := rfl
theorem inVol_of (hn : 1 ≤ n) (h : SymplecticReductionTheory (F := F) S0 n) (m : SymplecticMeasureData F S0 n) : WhittakerFunctionals.InVol m := by
  classical
  have := m.haar
  obtain ⟨Ω, t, ⟨h1, h2⟩, t0, h3⟩ := h hn
  obtain ⟨D, d1, d2, d3⟩ := cpt_torus h1
  have hU : IsCompact (Ω * (mA '' D)⁻¹) := h1.mul (d1.image E4.continuous_adelicSiegelLevi).inv
  set U := Ω * (mA '' D)⁻¹
  obtain ⟨B, hB⟩ := hU.bddAbove_image (f := fun u => ‖fun w i j => (u.1.1 w).val i j‖)
    (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j =>
      (continuous_symplectic_entry i j).comp ((continuous_apply w).comp continuous_fst.fst)).norm.continuousOn
  have hB' : ∀ u ∈ U, ∀ w i j, |(u.1.1 w).val i j| ≤ |B| := fun u hu w i j =>
    ((norm_le_pi_norm ((u.1.1 w).val i) j).trans ((norm_le_pi_norm (fun i j => (u.1.1 w).val i j) i).trans
      (norm_le_pi_norm (fun w i j => (u.1.1 w).val i j) w))).trans ((hB ⟨u, hu, rfl⟩).trans (le_abs_self B))
  set c : ℝ := (n + 1) * |Real.log t| with hc
  have c0 : 0 ≤ c := by positivity
  set R := Real.exp (2 * c) * |B| + 1
  have q1 : IsCompact {x : Sp n ℝ | ∀ i j, x.val i j ∈ Icc (-R) R} :=
    isClosedEmbedding_symplectic_val.isCompact_preimage (ent_cpt isCompact_Icc)
  have hQ := (((isCompact_univ_pi fun _ : InfinitePlace F => q1).prod (hU.image continuous_fst.snd)).prod
    (hU.image continuous_snd)).inter_right (isClosed_adelicRadicalSp (wtB n))
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  let z : Fin n := ⟨0, hn⟩
  let sy : ℝ → Sym n ℝ := fun s => ⟨diagonal (Pi.single z s), isSymm_diagonal _⟩
  have xr : ∀ s, ρG w (realPlaceEmbeddingSp w (nS (sy s)) : GA F S0 n) = (nS (sy s)).val := fun s => by simp [ρG, realPlaceEmbeddingSp]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine vol_fin m.μ (ρ := ρG w) (wt := wtB n) ?_ hQ ((d1.image E4.continuous_adelicSiegelLevi).mul (E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)))
    (fun u hu => (mem_adelicRadicalSp_iff.1 hu.2).1 w) ?_ (x := fun s => realPlaceEmbeddingSp w (nS (sy s)))
    ((continuous_realPlaceEmbeddingSp w).comp (continuous_siegelUnipotent.comp (Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_single z)) _)))
    (fun s => by rw [xr]; exact mem_unipotentRadicalSp.1 (siegelUnipotent_mem_unipotentRadical_wtB _)) (a := .inl z) (b := .inr z) (fun s M h => ?_)
    (A := fun τ => mA (toG (aT τ))) (E4.continuous_adelicSiegelLevi.comp (continuous_toG₂.comp aT_cont))
    (fun s t => by rw [aT_add, map_mul, adelicSiegelLevi_mul]) (fun τ => ?_) m.fd
    (C := |B| * Real.exp (6 * c)) (k := 2 / n) (by positivity) fun g => ?_
  · exact continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst.fst)
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
    have a : (ρG w (mA d)).IsDiag := isDiag_mS ((d2 d hd).1.map (map_zero _))
    have b : ρG w k * (ρG w k)ᵀ = 1 := mem_Kre.1 (hk.1 w)
    dsimp only
    rw [map_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ρG w k), b, ← a.diagonal_diag, diagonal_transpose,
      Matrix.one_mul, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  · rw [xr, siegelUnipotent_val, mul_apply, Fintype.sum_sum_type, Finset.sum_eq_single z, Finset.sum_eq_single z, h _ _ le_rfl]
    · simp [sy, add_comm]
    · intro b _ hb; simp [sy, hb.symm]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  · show ((mA (toG (aT τ))).1.1 w).val.IsDiag
    rw [ad_re (isArchimedeanDiagonal_toG_aT τ) w]; exact isDiag_diagonal _
  obtain ⟨γ, j, a, ω, hω, τ, d, hd, k, hk, e, -, hr⟩ := h3 g
  obtain ⟨u, hu, b, b1, b2, rfl⟩ := h2 ω hω
  have hb := d3 u hu b ⟨b1, b2⟩ hω
  have uU : u ∈ U := ⟨_, hω, (mA b)⁻¹, Set.inv_mem_inv.2 ⟨b, hb, rfl⟩, by simp⟩
  obtain ⟨r1, r2, -⟩ := roots t0 hr hn
  have l0 := neg_abs_le (Real.log t)
  have l1 := abs_nonneg (Real.log t)
  have k1 : ∀ i j : Fin n, i ≤ j → -(n * |Real.log t|) ≤ τ i - τ j := fun i j hij => by
    have := chain' (s := -|Real.log t|) (by linarith) (fun i hi => ⟨l0.trans (r1 i hi).1, (r1 i hi).2⟩) hij j.2
    rw [τx_fin, τx_fin] at this; linarith
  have k2 : ∀ i, -c ≤ τ i := fun i => by
    have := k1 i ⟨n - 1, by omega⟩ (Fin.le_def.2 (by simp only; omega))
    rw [← τx_fin (τ := τ) ⟨n - 1, by omega⟩] at this
    simp only at this
    linarith
  have k3 : ∀ x y, wtB n y < wtB n x → -(2 * c) ≤ lam τ x - lam τ y := by
    have : (n : ℝ) * |Real.log t| ≤ 2 * c := by nlinarith
    rintro (x | x) (y | y) h <;> simp only [wtB, lam, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · linarith [k1 x y (Fin.le_def.2 (by omega))]
    · linarith [k2 x, k2 y]
    · omega
    · linarith [k1 y x (Fin.le_def.2 (by omega))]
  have ent : ∀ w x y, ((((mA d)⁻¹ * u * mA d).1.1 w).val x y) = Real.exp (lam τ y - lam τ x) * (u.1.1 w).val x y := by
    intro w x y
    show ((((mA d)⁻¹).1.1 w).val * (u.1.1 w).val * ((mA d).1.1 w).val) x y = _
    rw [ad_re hd, ad_re' hd, mul_diagonal, diagonal_mul, mul_right_comm, ← Real.exp_add, neg_add_eq_sub]
  have ru : (mA d)⁻¹ * u * mA d ∈ adelicUnipotentRadicalSp S0 (wtB n) := by
    have := mA_conj_mem_radA_wtB (d := d⁻¹) ⟨(diag_inv (ad_diag hd).1 d.1.mul_inv).1, (diag_inv (ad_diag hd).2 d.2.mul_inv).1⟩ hu
    rwa [adelicSiegelLevi_inv, inv_inv] at this
  refine ⟨ιG S0 γ, mem_ΓG.2 ⟨_, rfl⟩, τ, (mA d)⁻¹ * u * mA d, ⟨⟨⟨fun w _ x y => abs_le.1 ?_, u, uU, ?_⟩, u, uU, ?_⟩, ru⟩,
    mA b * k, ⟨_, ⟨b, hb, rfl⟩, k, hk, rfl⟩, ?_, ?_⟩
  · rcases le_or_gt (wtB n x) (wtB n y) with o | o
    · rw [(mem_adelicRadicalSp_iff.1 ru).1 w x y o, one_apply]
      have : 0 ≤ Real.exp (2 * c) * |B| := by positivity
      split_ifs <;> simp [R] <;> linarith
    · rw [ent, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_exp.2 (by linarith [k3 x y o])) (hB' u uU w x y) (abs_nonneg _)
        (Real.exp_pos _).le).trans (le_add_of_nonneg_right zero_le_one)
  · simp [(ad_S hd).1]
  · simp [(ad_S hd).2]
  · have : mA b * mA d = mA d * mA b := by
      rw [← adelicSiegelLevi_mul, ← adelicSiegelLevi_mul]
      exact congrArg mA (Prod.ext (diag_comm b1 (ad_diag hd).1) (diag_comm b2 (ad_diag hd).2))
    rw [e, ← AD_eq hd, mul_assoc u, this]; group
  · show |(((mA d)⁻¹ * u * mA d).1.1 w).val _ _| ≤ _
    rw [ent, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (hB' u uU w _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have k4 : ∀ i, |τ i| ≤ τ z + 3 * c := fun i => by
      have := k1 z i (Fin.le_def.2 (Nat.zero_le _))
      exact abs_le.2 ⟨by linarith [k2 i, k2 z], by nlinarith⟩
    have p := Finset.sum_le_card_nsmul Finset.univ (fun i => |τ i|) _ fun i _ => k4 i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← inv_mul_le_iff₀ n0] at p
    simp only [lam, Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv]
    linarith
end LocalHarmonicAnalysis.Red
end
end
section
open NumberField MeasureTheory
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
theorem e2Siegel : E2Siegel F S0 := Red.e2Siegel F S0
theorem generalLinearFiniteVolume₂ : GeneralLinearFiniteVolume F S0 := Red.generalLinearFiniteVolume_totallyReal F S0
theorem symplectic_finite_volume : MaassForm.GL2QuotientFiniteVolume F S0 := fun m => generalLinearFiniteVolume₂ F S0 _ m
variable {F S0} in
theorem unimodL {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : GeneralLinearMeasureData F S0 ι) : m.μ.IsMulRightInvariant :=
  have := m.haar
  WhittakerFunctionals.right_of_lattice m.μ m.fd (generalLinearFiniteVolume₂ F S0 _ m)
theorem inGod (hn : 1 ≤ n) : GodementModerateGrowth (F := F) S0 n :=
  have : NeZero n := ⟨by omega⟩
  let ⟨l⟩ := nonempty_LM F S0 n
  GodementMeasure.inGod_of l (unimodL l.m) (generalLinearFiniteVolume₂ F S0 _ l.m) WhittakerFunctionals.qU
theorem inS0 : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n := fun hn => EisensteinContinuation.C.symplecticReductionTheory_of_siegel_godement (e2Siegel F S0) (inGod F S0 n hn) hn
variable {F S0 n} in
theorem inVol (hn : 1 ≤ n) (m : SymplecticMeasureData F S0 n) : WhittakerFunctionals.InVol m := Red.inVol_of hn (inS0 F S0 n) m
end LocalHarmonicAnalysis
end
