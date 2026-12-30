import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedTestFunction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitMeanExchange

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ}

def sg (n r : ℕ) (h : r ≤ n) (i : Fin n) : Fin n :=
  if hi : n - r ≤ i.val then ⟨i.val - (n - r), by omega⟩ else ⟨i.val + r, by omega⟩

theorem injective_blockShiftIndex (h : r ≤ n) : Function.Injective (sg n r h) := by
  intro a b e
  have e' := congrArg Fin.val e
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  unfold sg at e'
  split_ifs at e' <;> simp at e' <;> omega

theorem blockShiftPermMatrix_apply (h : r ≤ n) (i c : Fin n) : blockShiftPermMatrix (x := x) n r i c = if c = sg n r h i then 1 else 0 := by
  have := c.isLt
  have := i.isLt
  by_cases hi : n - r ≤ i.val
  · have hs : (sg n r h i).val = i.val - (n - r) := by simp [sg, hi]
    simp only [blockShiftPermMatrix, of_apply, Fin.ext_iff, hs, if_pos hi]
    exact if_congr (by omega) rfl rfl
  · have hs : (sg n r h i).val = i.val + r := by simp [sg, hi]
    simp only [blockShiftPermMatrix, of_apply, Fin.ext_iff, hs, if_neg hi]

theorem blockShiftPermMatrix_mul (h : r ≤ n) (M : Matrix (Fin n) (Fin n) x.K) : blockShiftPermMatrix n r * M = M.submatrix (sg n r h) id := by
  ext i c
  rw [Matrix.mul_apply, Finset.sum_eq_single (sg n r h i)]
  · simp [blockShiftPermMatrix_apply h]
  · intro b _ hb; simp [blockShiftPermMatrix_apply h, hb]
  · simp

theorem blockShiftPermMatrix_mul_transpose₂ (h : r ≤ n) : blockShiftPermMatrix (x := x) n r * (blockShiftPermMatrix n r)ᵀ = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [blockShiftPermMatrix_mul h, Matrix.submatrix_apply, Matrix.transpose_apply, id, blockShiftPermMatrix_apply h, one_apply]
  exact if_congr (injective_blockShiftIndex h).eq_iff rfl rfl

def weylElementGL (h : r ≤ n) : x.G n := ⟨blockShiftPermMatrix n r, (blockShiftPermMatrix n r)ᵀ, blockShiftPermMatrix_mul_transpose₂ h, mul_eq_one_comm.1 (blockShiftPermMatrix_mul_transpose₂ h)⟩

theorem integralEntries_blockShiftPermMatrix (h : r ≤ n) : ArtinGaloisProofs.f43.HasIntegralEntries₃ (blockShiftPermMatrix (x := x) n r) := fun a b => by
  rw [blockShiftPermMatrix_apply h]
  split_ifs
  · exact (map_one Valued.v).le
  · exact (map_zero Valued.v).trans_le zero_le_one

theorem integralEntries_upperLeftBlockEmbed (a : Matrix (Fin r) (Fin r) x.K) (ha : ArtinGaloisProofs.f43.HasIntegralEntries₃ a) : ArtinGaloisProofs.f43.HasIntegralEntries₃ (upperLeftBlockEmbed n a) := fun i j => by
  simp only [upperLeftBlockEmbed, of_apply]
  split_ifs
  · exact ha _ _
  · exact (map_one Valued.v).le
  · exact (map_zero Valued.v).trans_le zero_le_one

def kk (h : r ≤ n) (k : RamanujanSelberg.KO x.v r) : RamanujanSelberg.KO x.v n :=
  ⟨weylElementGL h * ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit h k.1, by
    obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.1 k.2
    refine ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.2 ⟨?_, ?_⟩
    · exact (integralEntries_blockShiftPermMatrix h).mul (integralEntries_upperLeftBlockEmbed _ h1)
    · rw [_root_.mul_inv_rev, Units.val_mul]
      exact (integralEntries_upperLeftBlockEmbed _ h2).mul fun a b => integralEntries_blockShiftPermMatrix h b a⟩

def mu' (n r : ℕ) (μ : Fin r → ℤ) (i : Fin n) : ℤ :=
  if hi : n - r ≤ i.val then μ ⟨i.val - (n - r), by have := i.isLt; omega⟩ else 0

def dG (μ : Fin r → ℤ) : x.G r where
  val := diagonal fun i => (D.ϖ ^ μ i).val
  inv := diagonal fun i => ((D.ϖ ^ μ i)⁻¹).val
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => Units.mul_inv (D.ϖ ^ μ i))
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => Units.inv_mul (D.ϖ ^ μ i))

def el (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : x.G r := dG D μ * k.1

theorem val_iwasawaElement (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    (el D μ k).val = diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val := rfl

theorem iwasawaElement_mul (μ : Fin r → ℤ) (k u : RamanujanSelberg.KO x.v r) : el D μ (k * u) = el D μ k * u.1 := by
  simp [el, mul_assoc]

theorem ev_unit {m : ℕ} (W : x.G m → ℂ) (g : x.G m) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos g.det_ne_zero]
  congr 1
  exact Units.ext rfl

theorem wwG_mul_ulG_el_eq_diagonal_mul (h : r ≤ n) (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val = diagonal (fun i => (D.ϖ ^ mu' n r μ i).val) * (kk h k).1.val := by
  show _ = _ * (blockShiftPermMatrix n r * upperLeftBlockEmbed n k.1.val)
  rw [val_iwasawaElement, ← ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ h, ← mul_assoc, ← mul_assoc]
  congr 1
  refine Matrix.ext fun i c => ?_
  rw [Matrix.diagonal_mul, blockShiftPermMatrix_mul h, blockShiftPermMatrix_apply h, Matrix.submatrix_apply]
  have := i.isLt
  have := c.isLt
  by_cases hc : c = sg n r h i
  · subst hc
    rw [if_pos rfl, mul_one]
    by_cases hi : n - r ≤ i.val
    · have hs : (sg n r h i).val = i.val - (n - r) := by simp [sg, hi]
      have hr : (sg n r h i).val < r := by omega
      simp only [upperLeftBlockEmbed, of_apply, id, mu', dif_pos hi, dif_pos (And.intro hr hr), diagonal_apply_eq]
      exact congrArg (fun a => (D.ϖ ^ μ a).val) (Fin.ext hs)
    · have hs : (sg n r h i).val = i.val + r := by simp [sg, hi]
      have hr : ¬((sg n r h i).val < r ∧ (sg n r h i).val < r) := by omega
      simp only [upperLeftBlockEmbed, of_apply, id, mu', dif_neg hi, dif_neg hr, if_pos, zpow_zero, Units.val_one]
  · rw [if_neg hc, mul_zero]
    simp only [upperLeftBlockEmbed, of_apply, id]
    split_ifs with h1 h2
    · exact diagonal_apply_ne _ fun e => hc (Fin.ext (congrArg Fin.val e :).symm)
    · exact absurd h2.symm hc
    · rfl

theorem norm_det_iwasawaElement (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : ‖(el D μ k).val.det‖ = ∏ i, ‖(D.ϖ : x.K)‖ ^ μ i := by
  rw [val_iwasawaElement, det_mul, norm_mul, ArtinGaloisProofs.UnramifiedTwistZeta.norm_det_of_mem_maximalCompact₆ k.2, mul_one, det_diagonal, norm_prod]
  simp [Units.val_zpow_eq_zpow_val]

theorem continuous_upperLeftBlockEmbed_matrix : Continuous fun a : Matrix (Fin r) (Fin r) x.K => upperLeftBlockEmbed n a := by
  refine continuous_matrix fun i j => ?_
  simp only [upperLeftBlockEmbed, of_apply]
  split_ifs <;> fun_prop

theorem ev_right {m : ℕ} (W : x.G m → ℂ) (U : Set (Matrix (Fin m) (Fin m) x.K))
    (hU : ∀ g h : x.G m, h.val ∈ U → W (g * h) = W g) (M : Matrix (Fin m) (Fin m) x.K) (g : x.G m)
    (hg : g.val ∈ U) : LocalCorrespondence.ev W (M * g.val) = LocalCorrespondence.ev W M := by
  by_cases hM : M.det = 0
  · have h1 : (M * g.val).det = 0 := by rw [det_mul, hM, zero_mul]
    simp [LocalCorrespondence.ev, hM, h1]
  · set a := GeneralLinearGroup.mkOfDetNeZero M hM
    show LocalCorrespondence.ev W (a.val * g.val) = LocalCorrespondence.ev W a.val
    rw [← Units.val_mul, ev_unit, ev_unit, hU _ _ hg]

def Inv (U : Set (RamanujanSelberg.KO x.v r)) (G : RamanujanSelberg.KO x.v r → ℂ) : Prop := ∀ k, ∀ h ∈ U, G (k * h) = G k

theorem exists_nhd (h : r ≤ n) {Ω : Type} {V : Ω → x.G n → ℂ} {W : x.G r → ℂ} (hV : LevelW V)
    (hW : LevelW fun _ : Unit => W) :
    ∃ U ∈ 𝓝 (1 : RamanujanSelberg.KO x.v r),
      (∀ o μ, Inv U fun k => LocalCorrespondence.ev (V o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val)) ∧
      ∀ μ, Inv U fun k => W (el D μ k) := by
  obtain ⟨A, hA, hA'⟩ := hV
  obtain ⟨B, hB, hB'⟩ := hW
  have hc : Continuous fun k : RamanujanSelberg.KO x.v r => k.1.val := Units.continuous_val.comp continuous_subtype_val
  have h1 : (fun k : RamanujanSelberg.KO x.v r => k.1.val) ⁻¹' B ∈ 𝓝 1 := hc.continuousAt.preimage_mem_nhds (by simpa using hB)
  have h2 : (fun k : RamanujanSelberg.KO x.v r => upperLeftBlockEmbed n k.1.val) ⁻¹' A ∈ 𝓝 1 :=
    (continuous_upperLeftBlockEmbed_matrix.comp hc).continuousAt.preimage_mem_nhds (by simpa [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂] using hA)
  refine ⟨_, inter_mem h1 h2, fun o μ k u hu => ?_, fun μ k u hu => ?_⟩
  · show LocalCorrespondence.ev (V o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ (k * u)).val) = _
    rw [iwasawaElement_mul, Units.val_mul, ← ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ h, ← mul_assoc]
    exact ev_right _ A (hA' o) _ (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit h u.1) hu.2
  · show W (el D μ (k * u)) = _
    rw [iwasawaElement_mul]
    exact hB' () _ _ hu.1

theorem quad {U : Set (RamanujanSelberg.KO x.v r)} (hU : U ∈ 𝓝 1) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (t : ι → RamanujanSelberg.KO x.v r),
    ∀ G : RamanujanSelberg.KO x.v r → ℂ, Inv U G → ∫ k, G k ∂D.dk r = ∑ i, c i * G (t i) := by
  haveI : BorelSpace (RamanujanSelberg.KO x.v r) := ⟨rfl⟩
  haveI : CompactSpace (RamanujanSelberg.KO x.v r) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ r)
  haveI := D.haarK r
  let φ : RamanujanSelberg.KO x.v r → ({G : RamanujanSelberg.KO x.v r → ℂ // Inv U G} → ℂ) := fun k G => G.1 k
  have hφ : IsLocallyConstant φ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have : Tendsto (fun y => a⁻¹ * y) (𝓝 a) (𝓝 1) := by
      simpa using (continuous_const_mul a⁻¹).tendsto a
    filter_upwards [this hU] with y hy
    funext G
    simpa [φ] using G.2 a _ hy
  haveI : Fintype (Set.range φ) := hφ.range_finite.fintype
  refine ⟨Set.range φ, inferInstance, fun i => (((D.dk r).real (φ ⁻¹' {i.1}) : ℝ) : ℂ), fun i => i.2.choose,
    fun G hG => ?_⟩
  have hm : ∀ i : Set.range φ, MeasurableSet (φ ⁻¹' {i.1}) := fun i => (hφ.isOpen_fiber i.1).measurableSet
  have e : ∀ k, G k = ∑ i : Set.range φ, (φ ⁻¹' {i.1}).indicator (fun _ => G i.2.choose) k := by
    intro k
    rw [Finset.sum_eq_single ⟨φ k, k, rfl⟩]
    · rw [Set.indicator_of_mem (by simp)]
      exact (congrFun (Set.mem_range.1 (⟨k, rfl⟩ : φ k ∈ Set.range φ)).choose_spec ⟨G, hG⟩).symm
    · intro i _ hi
      refine Set.indicator_of_notMem (fun hk => hi (Subtype.ext ?_)) _
      simpa [eq_comm] using hk
    · simp
  rw [integral_congr_ae (.of_forall e), integral_finsetSum _ fun i _ => (integrable_const _).indicator (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hm i), Complex.real_smul]

def dl (x : LocalCorrespondence.LF) {r : ℕ} (μ : Fin r → ℤ) : ℂ := ∏ i, (x.q : ℂ) ^ (((r : ℤ) - 1 - 2 * i.val) * μ i)

theorem unipotentQuotientIntegral_eq_tsum_quadrature {U : Set (RamanujanSelberg.KO x.v r)} {ι : Type} [Fintype ι] {c : ι → ℂ} {t : ι → RamanujanSelberg.KO x.v r}
    (hq : ∀ G : RamanujanSelberg.KO x.v r → ℂ, Inv U G → ∫ k, G k ∂D.dk r = ∑ i, c i * G (t i)) (f : x.G r → ℂ)
    (hf : ∀ μ, Inv U fun k => f (el D μ k)) :
    LocalCorrespondence.iwasawaIntegral₂ D f = ∑' μ : Fin r → ℤ, dl x μ * ∑ i, c i * f (el D μ (t i)) := by
  refine tsum_congr fun μ => congrArg _ ?_
  have e : ∀ k : RamanujanSelberg.KO x.v r, LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) = f (el D μ k) :=
    fun k => by rw [← val_iwasawaElement]; exact ev_unit f _
  simp only [e]
  exact hq _ (hf μ)

end ArtinGaloisProofs.SplitMeanExchange
