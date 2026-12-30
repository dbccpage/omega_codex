import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FundamentalClass
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev Emb' : Type := X.Φ → Fin N → ℂ

def inverseHermitianQuadraticValue (x : X.H) (w : Emb' X) : ℝ := ∑ σ : X.Φ, (star (w σ) ⬝ᵥ ((hm (x σ))⁻¹ *ᵥ w σ)).re

def embedVector (v : Fin N → K) : Emb' X := fun σ i => σ.1 (v i)

lemma vlen_eq_vq_embedVector (x : X.H) (v : Fin N → K) : X.columnLength x v = inverseHermitianQuadraticValue X x (embedVector X v) := rfl

lemma embedVector_ne {v : Fin N → K} (hv : v ≠ 0) : embedVector X v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨σ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  intro h
  by_cases hm : σ₀ ∈ X.Φ
  · exact hi ((map_eq_zero σ₀).1 (congrFun (congrFun h ⟨σ₀, hm⟩) i))
  · exact hi ((map_eq_zero _).1 (congrFun (congrFun h ⟨_, not_not.1 (mt (X.typ σ₀).2 hm)⟩) i))

lemma vectorQuadraticForm_pos {x : X.H} (hx : x ∈ X.cone) {w : Emb' X} (hw : w ≠ 0) : 0 < inverseHermitianQuadraticValue X x w := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hw
  refine Finset.sum_pos' (fun τ _ => (hx τ).inv.posSemidef.re_dotProduct_nonneg (w τ)) ⟨σ, Finset.mem_univ _, ?_⟩
  exact (hx σ).inv.re_dotProduct_pos hσ

lemma vectorQuadraticForm_smul (x : X.H) (r : ℝ) (w : Emb' X) : inverseHermitianQuadraticValue X x (r • w) = r ^ 2 * inverseHermitianQuadraticValue X x w := by
  rw [inverseHermitianQuadraticValue, inverseHermitianQuadraticValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : (r • w) σ = (r : ℂ) • w σ := by funext i; simp [Complex.real_smul]
  rw [this, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp [← mul_assoc, pow_two]

lemma continuousOn_vectorQuadraticForm : ContinuousOn (fun p : X.H × Emb' X => inverseHermitianQuadraticValue X p.1 p.2) (X.cone ×ˢ Set.univ) := by
  have hc : ∀ σ : X.Φ, Continuous fun p : X.H × Emb' X => hm (p.1 σ) :=
    fun σ => ArtinGaloisProofs.z6quo.continuous_hermitianMatrix₂.comp ((continuous_apply σ).comp continuous_fst)
  refine continuousOn_finsetSum _ fun σ _ => Complex.continuous_re.comp_continuousOn ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul]
  refine ContinuousOn.smul ((hc σ).matrix_det.continuousOn.inv₀ fun p hp => (hp.1 σ).det_pos.ne') ?_
  exact (Continuous.dotProduct (by fun_prop) ((hc σ).matrix_adjugate.matrix_mulVec (by fun_prop))).continuousOn

lemma continuousOn_vlen (v : Fin N → K) : ContinuousOn (fun x => X.columnLength x v) X.cone := by
  have h1 : ContinuousOn (fun x : X.H => (x, embedVector X v)) X.cone :=
    (continuous_id.prodMk continuous_const).continuousOn
  have h2 : Set.MapsTo (fun x : X.H => (x, embedVector X v)) X.cone (X.cone ×ˢ Set.univ) := fun x hx => ⟨hx, trivial⟩
  exact ContinuousOn.comp (g := fun p : X.H × Emb' X => inverseHermitianQuadraticValue X p.1 p.2) (f := fun x : X.H => (x, embedVector X v))
    (continuousOn_vectorQuadraticForm X) h1 h2

lemma coercive {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) :
    ∃ ε > 0, ∀ x ∈ C, ∀ w : Emb' X, ε * ‖w‖ ^ 2 ≤ inverseHermitianQuadraticValue X x w := by
  rcases (C ×ˢ Metric.sphere (0 : Emb' X) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx w => ?_⟩
    by_cases hw : w = 0
    · simp [hw, inverseHermitianQuadraticValue]
    · exact (Set.eq_empty_iff_forall_notMem.1 he (x, ‖w‖⁻¹ • w) ⟨hx, by simp [norm_smul, hw]⟩).elim
  obtain ⟨⟨x₀, w₀⟩, ⟨h1, h2⟩, hmin⟩ := (hC.prod (isCompact_sphere _ _)).exists_isMinOn hne
    ((continuousOn_vectorQuadraticForm X).mono fun p hp => ⟨hC' hp.1, trivial⟩)
  refine ⟨_, vectorQuadraticForm_pos X (hC' h1) (w := w₀) (fun h => by simp [h] at h2), fun x hx w => ?_⟩
  by_cases hw : w = 0
  · simp [hw, inverseHermitianQuadraticValue]
  have h := hmin (show (x, ‖w‖⁻¹ • w) ∈ C ×ˢ Metric.sphere (0 : Emb' X) 1 from ⟨hx, by simp [norm_smul, hw]⟩)
  simp only [Set.mem_ofPred_eq, vectorQuadraticForm_smul, inv_pow] at h
  rwa [← le_div_iff₀ (pow_pos (norm_pos_iff.2 hw) 2), div_eq_inv_mul]

lemma scale_int (a : FiniteAdelicGeneralLinear₂ K N) : ∃ n : ℕ, n ≠ 0 ∧ ∀ v : Fin N → K, Setup.InLat a v →
    ∀ i, IsIntegral ℤ ((n : K) * v i) := by
  choose n hn0 hn using fun p : Fin N × Fin N => ArtinGaloisProofs.z4trunc.denom1 (a.val p.1 p.2)
  refine ⟨∏ p, n p, Finset.prod_ne_zero_iff.2 fun p _ => hn0 p, fun v hv i => ?_⟩
  set m := ∏ p, n p
  have hle : ∀ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) ((m : K) * v i)‖ ≤ 1 := by
    intro w
    set y := ((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j) with hy
    have e : (((m : w.adicCompletion K) • (cpt w a).val) *ᵥ y) i = algebraMap K (w.adicCompletion K) ((m : K) * v i) := by
      rw [hy, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
      simp
    rw [← e]
    refine ArtinGaloisProofs.z4trunc.mulVec_int (fun p r => ?_) (hv w) i
    show ‖(m : w.adicCompletion K) * (a.val p r) w‖ ≤ 1
    rw [show m = n (p, r) * ∏ x ∈ Finset.univ.erase (p, r), n x from
      (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm, Nat.cast_mul,
      mul_comm ((n (p, r) : ℕ) : w.adicCompletion K), mul_assoc, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hn (p, r) w)
    simpa using ArtinGaloisProofs.z4trunc.norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K)
      (x := ((∏ x ∈ Finset.univ.erase (p, r), n x : ℕ) : ℤ)))
  have hmem := (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K ((m : K) * v i) fun w => by
    have h := (SymplecticTransfer.mem_int_iff _).2 (hle w)
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at h
    exact (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm.trans_le h)
  obtain ⟨z, hz⟩ := hmem
  rw [← hz]
  exact z.2

lemma lat_fin {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) (B : ℝ) (a : FiniteAdelicGeneralLinear₂ K N) :
    {v : Fin N → K | Setup.InLat a v ∧ ∃ x ∈ C, X.columnLength x v ≤ B}.Finite := by
  obtain ⟨ε, hε, hco⟩ := coercive X hC hC'
  obtain ⟨n, hn0, hn⟩ := scale_int a
  set S : Set K := {x | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ n * Real.sqrt (B / ε)}
  have hS : S.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ _
  refine ((Set.Finite.pi fun _ : Fin N => hS).image fun u i => (n : K)⁻¹ * u i).subset ?_
  rintro v ⟨hv, x, hx, hb⟩
  refine ⟨fun i => (n : K) * v i, fun i _ => ⟨hn v hv i, fun φ => ?_⟩, by funext i; simp [hn0]⟩
  have hnorm : ‖embedVector X v‖ ≤ Real.sqrt (B / ε) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hε, mul_comm]
    exact (hco x hx _).trans (by rwa [← vlen_eq_vq_embedVector])
  have hv' : ∀ σ : X.Φ, ‖σ.1 (v i)‖ ≤ Real.sqrt (B / ε) := fun σ =>
    ((norm_le_pi_norm (embedVector X v σ) i).trans (norm_le_pi_norm (embedVector X v) σ)).trans hnorm
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hm : φ ∈ X.Φ
  · exact hv' ⟨φ, hm⟩
  · have := hv' ⟨_, not_not.1 (mt (X.typ φ).2 hm)⟩
    simpa [ComplexEmbedding.conjugate_coe_eq] using this

lemma proper (hS : X.Std) {C₁ C₂ : Set X.H} (h₁ : IsCompact C₁) (h₁' : C₁ ⊆ X.cone) (h₂ : IsCompact C₂)
    (h₂' : C₂ ⊆ X.cone) (q q' : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    {g : GL (Fin N) K | iK K N g • q = q' ∧ ∃ x ∈ C₁, X.act g x ∈ C₂}.Finite := by
  obtain ⟨n, hn0, hn⟩ := ArtinGaloisProofs.z4trunc.denom q.out
  let e : Fin N → Fin N → K := fun i j => (n : K) * (Pi.single i (1 : K) : Fin N → K) j
  have he : ∀ i, Setup.InLat q.out (e i) := fun i => hn _ fun j => by
    by_cases h : j = i
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_eq_of_ne h] using isIntegral_zero
  choose b hb using fun i => (h₁.image_of_continuousOn ((continuousOn_vlen X (e i)).mono h₁')).bddAbove
  let Φ' : GL (Fin N) K → Fin N → Fin N → K := fun g i => g.val *ᵥ e i
  have hinj : Function.Injective Φ' := fun g h hgh => by
    refine Units.ext (Matrix.ext fun r i => ?_)
    have := congrFun (congrFun hgh i) r
    simpa [Φ', e, Matrix.mulVec, dotProduct, Pi.single_apply, hn0] using this
  refine ((Set.Finite.pi fun i : Fin N => lat_fin X h₂ h₂' (b i) q'.out).preimage hinj.injOn).subset ?_
  rintro g ⟨hq, x, hx, hgx⟩ i -
  refine ⟨?_, _, hgx, ?_⟩
  · have := ArtinGaloisProofs.z4trunc.inLat_smul hS g (he i)
    rwa [show (q.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = q from QuotientGroup.out_eq' q, hq] at this
  · rw [ArtinGaloisProofs.z4trunc.vector_length_act_mulVec]
    exact hb i ⟨x, hx, rfl⟩

lemma m_pos {z : X.Z} (hz : z.1 ∈ X.cone) : 0 < X.m z :=
  mul_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hz) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)

lemma m_cont (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Continuous fun x : X.H => X.m (x, q) := by
  show Continuous fun x : X.H => X.detProduct₂ x * Setup.adet q.out
  exact (ArtinGaloisProofs.z6quo.continuous_dete₂ X).mul continuous_const

lemma scaleFreeLength_cont (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (v : Fin N → K) : ContinuousOn (fun x => X.scaleFreeLength (x, q) v) X.cone :=
  (continuousOn_vlen X v).mul ((m_cont X q).continuousOn.rpow_const fun _ hx => Or.inl (m_pos X (z := (_, q)) hx).ne')

lemma not_short {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ c₁ > 0, ∀ x ∈ C, ∀ c ≤ c₁, ¬ X.Short c (x, q) := by
  set p : ℝ := (1 : ℝ) / (N * Fintype.card X.Φ)
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  have hmc : ContinuousOn (fun x => X.m (x, q) ^ p) C :=
    ((m_cont X q).continuousOn.rpow_const fun _ hx => Or.inl (m_pos X (z := (_, q)) hx).ne').mono hC'
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hmc
  set μ₀ := X.m (x₀, q) ^ p
  have hμ₀ : 0 < μ₀ := Real.rpow_pos_of_pos (m_pos X (z := (_, q)) (hC' hx₀)) _
  set L := (lat_fin X hC hC' (1 / μ₀) q.out).toFinset.erase 0
  have hpos : ∀ v ∈ L, ∃ ε > 0, ∀ x ∈ C, ε ≤ X.scaleFreeLength (x, q) v := by
    intro v hv
    obtain ⟨y, hy, hymin⟩ := hC.exists_isMinOn hne ((scaleFreeLength_cont X q v).mono hC')
    refine ⟨_, ?_, fun x hx => hymin hx⟩
    exact mul_pos (by rw [vlen_eq_vq_embedVector]; exact vectorQuadraticForm_pos X (hC' hy) (embedVector_ne X (Finset.ne_of_mem_erase hv)))
      (Real.rpow_pos_of_pos (m_pos X (z := (_, q)) (hC' hy)) _)
  choose! ε hε hle using hpos
  refine ⟨(insert 1 (L.image ε)).min' (Finset.insert_nonempty ..), ?_, fun x hx c hc => ?_⟩
  · rw [gt_iff_lt, Finset.lt_min'_iff]
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro y (rfl | ⟨v, hv, rfl⟩)
    exacts [one_pos, hε v hv]
  rintro ⟨v, hv0, hvl, hlt⟩
  have h1 : X.scaleFreeLength (x, q) v < 1 := hlt.trans_le (hc.trans (Finset.min'_le _ _ (Finset.mem_insert_self ..)))
  have hvpos : 0 < X.columnLength x v := by rw [vlen_eq_vq_embedVector]; exact vectorQuadraticForm_pos X (hC' hx) (embedVector_ne X hv0)
  have hm : X.columnLength x v * μ₀ ≤ X.scaleFreeLength (x, q) v := mul_le_mul_of_nonneg_left (hmin hx) hvpos.le
  have hvL : v ∈ L := Finset.mem_erase.2 ⟨hv0, (Set.Finite.mem_toFinset _).2
    ⟨hvl, x, hx, by rw [le_div_iff₀ hμ₀]; linarith⟩⟩
  have h2 := hc.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε hvL)))
  linarith [hle v hvL x hx]

lemma short_T (hS : X.Std) (c : ℝ) (g : GL (Fin N) K) (z : X.Z) (h : X.Short c z) : X.Short c (X.vertexAction₂ g z) := by
  obtain ⟨v, hv0, hvl, hlt⟩ := h
  refine ⟨g.val *ᵥ v, fun e => hv0 ?_, ?_, ?_⟩
  · have := congrArg (fun w => (g⁻¹).val *ᵥ w) e
    simpa [Matrix.mulVec_mulVec] using this
  · have := ArtinGaloisProofs.z4trunc.inLat_smul hS g hvl
    rwa [show (z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = z.2 from QuotientGroup.out_eq' _] at this
  · rw [Setup.scaleFreeLength, show X.columnLength (X.vertexAction₂ g z).1 (g.val *ᵥ v) = X.columnLength z.1 v from ArtinGaloisProofs.z4trunc.vector_length_act_mulVec X g z.1 v,
      show X.m (X.vertexAction₂ g z) = X.m z from ArtinGaloisProofs.z6quo.m_T X g z]
    exact hlt

lemma short_T_iff (hS : X.Std) (c : ℝ) (g : GL (Fin N) K) (z : X.Z) : X.Short c (X.vertexAction₂ g z) ↔ X.Short c z := by
  refine ⟨fun h => ?_, short_T X hS c g z⟩
  have := short_T X hS c g⁻¹ _ h
  rwa [show X.vertexAction₂ g⁻¹ (X.vertexAction₂ g z) = z from ArtinGaloisProofs.z6quo.T_inv X g z] at this

lemma short_smul (c : ℝ) {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    X.Short c (r • x, q) ↔ X.Short c (x, q) := by
  have hn : ∀ v, X.scaleFreeLength (r • x, q) v = X.scaleFreeLength (x, q) v := by
    intro v
    have h1 : X.columnLength (r • x) v = r⁻¹ * X.columnLength x v := by
      rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have : (hm ((r • x) σ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) • (hm (x σ))⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_nonsing_inv _ (hx σ).det_pos.ne'.isUnit, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
          Complex.ofReal_one, one_smul]
      rw [this, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hk : (N * Fintype.card X.Φ : ℕ) ≠ 0 := mul_ne_zero X.pos.ne' (by
      rw [Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff]
      obtain ⟨i⟩ : Nonempty X.ι := Fintype.card_pos_iff.1 (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X)
      exact ⟨i.1⟩)
    have h2 : 0 ≤ X.detProduct₂ x * Setup.adet q.out := (m_pos X (z := (x, q)) hx).le
    simp only [Setup.scaleFreeLength, Setup.m, ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc, h1]
    rw [Real.mul_rpow (pow_nonneg hr.le _) h2, ← Fintype.card_coe, one_div, ← Nat.cast_mul,
      Real.pow_rpow_inv_natCast hr.le hk]
    field_simp
  simp only [Setup.Short, hn]

end ArtinGaloisProofs.IntersectionSignPoincareDuality
