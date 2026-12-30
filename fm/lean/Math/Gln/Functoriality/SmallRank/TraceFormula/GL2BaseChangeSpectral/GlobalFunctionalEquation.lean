import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal Fix ti FT AdmΦ EqualRankIntegral₂ Bd)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open RankinSelbergTheory.EqualRankIntegral
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem zad_trivial_character_eq (μ : Measure (G K n)) (D : Set (G K n)) (W W' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) :
    Zad (1 : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ) μ D W W' Φ s = ∫ g in D, W g * W' g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s) ∂μ := by
  simp only [Zad, MonoidHom.one_apply, Units.val_one, one_mul, mul_assoc]
theorem JJ_eq_integral_WK_mul_WK (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {DP DN : Set (G K n)} (hDP : IsRationalFundamentalDomain (n - 1) μ DP)
    (hDN : IsRationalFundamentalDomain 0 μ DN) {φ₁ φ₂ : G K n → ℂ} (s1 : IsSmoothBoundedCuspidal φ₁) {z₁ : ℂ} (z1 : z₁.re = 0)
    (c1 : ∀ (τ : ℝ) g, φ₁ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * g) = Complex.exp (z₁ * τ) * φ₁ g)
    (s2 : IsSmoothBoundedCuspidal φ₂) {z₂ : ℂ} (z2 : z₂.re = 0) (c2 : ∀ (τ : ℝ) g, φ₂ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * g) = Complex.exp (z₂ * τ) * φ₂ g)
    {Φ : AdelicRowVector K (Fin n) → ℂ} {L : ℕ} (L0 : 0 < L) (hb : ∀ k : ℕ, ∃ A, Bd L k A Φ) (hΦc : Continuous Φ) (β : Bool) {s : ℂ} (hs : 1 < s.re) :
    EqualRankIntegral₂ μ DP φ₁ φ₂ Φ s = ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 φ₁ g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s) ∂μ := by
  obtain ⟨U₁, o1, f1⟩ := s1.lev
  obtain ⟨U₂, o2, f2⟩ := s2.lev
  have hU : IsOpen ((U₁ ⊓ U₂ : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact o1.inter o2
  obtain ⟨k₀, C, hJ⟩ := auxiliary_statement_holds₂ (RankinSelbergTheory.D.jl RankinSelbergTheory.A2.decay) (μ := μ) (DP := DP) (U := U₁ ⊓ U₂) (L := L) hn hμ hDP hU L0 hs
  obtain ⟨A, hA⟩ := hb k₀
  exact (rankinSelberg_eq_integral_partialWhittakerCoefficient RankinSelbergTheory.C2.chain hn hDP hDN hJ s1 (fix_mono f1 inf_le_left) z1 c1 s2 (fix_mono f2 inf_le_right) z2 c2 hA hΦc β s rfl).2
theorem whittaker_contragredient_eq_tilde {φ : G K n → ℂ} (ha : RankinSelbergTheory.Au φ) (b : Bool) : PartialWhittakerCoefficient (χb K !b) 1 (ti φ) = dualWhittaker₃ (PartialWhittakerCoefficient (χb K b) 1 φ) := funext fun g => by
  have := RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose ha (RankinSelbergTheory.L2.ps_χb b) g
  rw [← RankinSelbergTheory.L2.χb_not] at this
  exact this
theorem glob (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {DP DN : Set (G K n)} (hDP : IsRationalFundamentalDomain (n - 1) μ DP)
    (hDN : IsRationalFundamentalDomain 0 μ DN) {σ τ : AutomorphicRepresentationsGL.Cusp K (Fin n)} (uσ : σ.Unitary) (uτ : τ.Unitary) {φ φ' : G K n → ℂ} (mφ : φ ∈ σ.1) (sφ : IsSmoothBoundedCuspidal φ)
    (mφ' : φ' ∈ τ.1) (sφ' : IsSmoothBoundedCuspidal φ') (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) {Φv} (hΦ : AdmΦ Φv) :
    ∃ (t : ℝ) (H : ℂ → ℂ), Differentiable ℂ H ∧ ∀ s : ℂ, 1 < s.re →
      H s = ((s - 1 - t * Complex.I) * (s - t * Complex.I)) *
        Zad (1 : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ) μ DN (PartialWhittakerCoefficient (χb K true) 1 φ) (PartialWhittakerCoefficient (χb K false) 1 φ') (RankinSelbergTheory.pureTensor₃ P (PhF Φv)) s ∧
      H (1 - s) = ((1 - s - 1 - t * Complex.I) * (1 - s - t * Complex.I)) *
        Zad (1 : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ) μ DN (dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ)) (dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ')) (FT (RankinSelbergTheory.pureTensor₃ P (PhF Φv))) s := by
  have hJE := RankinSelbergTheory.D.je RankinSelbergTheory.A2.decay
  have : NeZero n := ⟨hn.ne'⟩
  have p := RankinSelbergTheory.archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := σ.2
  obtain ⟨z₁, z1, hz₁⟩ := id uσ
  obtain ⟨z₂, z2, hz₂⟩ := id uτ
  set t : ℝ := -(z₁ + z₂).im / RankinSelbergTheory.nd K (Fin n) with ht
  have ez : z₁ + z₂ = -(t * Complex.I * RankinSelbergTheory.nd K (Fin n)) := by
    have e3 : (RankinSelbergTheory.nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    apply Complex.ext
    · simp [z1, z2]
    · simp only [ht, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re]
      field_simp
      ring
  have finiteSchwartzBruhat_prod₂ : RankinSelbergTheory.D.FiniteSchwartzBruhat (PhF Φv) := (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨L, L0, hten⟩ := RankinSelbergTheory.D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  set Φ := RankinSelbergTheory.pureTensor₃ P (PhF Φv) with hΦd
  have sb : RankinSelbergTheory.RapidDecayWithFourier Φ := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor P finiteSchwartzBruhat_prod₂
  have bd : ∀ k : ℕ, ∃ A, Bd L k A Φ ∧ Bd L k A (FT Φ) := fun k => by
    obtain ⟨m, C, C0, h⟩ := hten k
    obtain ⟨B, hB⟩ := RankinSelbergTheory.D.exists_schwartzSeminormsBounded m P
    exact ⟨C * B, h _ _ hB⟩
  obtain ⟨U, Uo, Uf⟩ := sφ.lev
  have dat : RankinSelbergTheory.EqualRankIntegral.Dat U L φ φ' Φ (z₁ + z₂) := ⟨sφ, Uf, sφ', sb, bd, by simp [z1, z2], fun τ g => by
    rw [hz₁ φ mφ, hz₂ φ' mφ', add_mul, Complex.exp_add]; ring⟩
  have hc : ∀ x y, ∃ c k C, JEc μ DP μ₁ D₁ U L x y c k C := fun x y => exists_entireFamily_constants hJE μ DP μ₁ D₁ _ _ x y hn hμ hDP hμ₁ hD₁ Uo L0
  obtain ⟨H, Hd, H1, H2, -⟩ := H_ex (Q := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I))
    (A₁ := fun s => (s - t * Complex.I) / RankinSelbergTheory.nd K (Fin n)) (A₀ := fun s => (s - 1 - t * Complex.I) / RankinSelbergTheory.nd K (Fin n))
    (by fun_prop) (by fun_prop) (by fun_prop) hc dat (killDual hn ez _ _ _ _ _)
  refine ⟨t, H, Hd, fun s hs => ⟨?_, ?_⟩⟩
  · rw [H1 s hs, zad_trivial_character_eq]
    congr 1
    exact JJ_eq_integral_WK_mul_WK hn hμ hDP hDN sφ z1 (hz₁ φ mφ) sφ' z2 (hz₂ φ' mφ') L0 (fun k => (bd k).imp fun _ h => h.1) sb.1.1 true hs
  · have e1 : (1 - s).re < 0 := by simp; linarith
    rw [H2 _ e1, sub_sub_cancel, zad_trivial_character_eq]
    congr 1
    have mt := comp_inverseTranspose_mem_dual hz₁ mφ sφ.toAu
    have mt' := comp_inverseTranspose_mem_dual hz₂ mφ' sφ'.toAu
    have := JJ_eq_integral_WK_mul_WK (φ₁ := ti φ) (φ₂ := ti φ') (z₁ := -z₁) (z₂ := -z₂) hn hμ hDP hDN (RankinSelbergTheory.L2.inv K n φ sφ).1 (by simp [z1]) (σ.cen_dual hz₁ _ mt)
      (RankinSelbergTheory.L2.inv K n φ' sφ').1 (by simp [z2]) (τ.cen_dual hz₂ _ mt') L0 (fun k => (bd k).imp fun _ h => h.2) sb.2.1 false hs
    rw [this]
    have a1 := whittaker_contragredient_eq_tilde sφ.toAu true
    have a2 := whittaker_contragredient_eq_tilde sφ'.toAu false
    simp only [Bool.not_true, Bool.not_false] at a1 a2 ⊢
    rw [a1, a2]
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
