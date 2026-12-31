import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
open NumberField Matrix MeasureTheory Set
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter χK psK AdelicColumnRadical qV νV ColumnRadicalFundamentalDomain)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem fd_map {H H' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [Group H'] [TopologicalSpace H']
    [MeasurableSpace H'] [BorelSpace H'] (f : H ≃ₜ* H') {Γ : Subgroup H} {Γ' : Subgroup H'} (h : ∀ x, f x ∈ Γ' ↔ x ∈ Γ) {μ : Measure H} {D : Set H}
    (fd : IsFundamentalDomain Γ D μ) : IsFundamentalDomain Γ' (f '' D) (μ.map f) ∧ μ.map f (f '' D) = μ D ∧
      ∀ F : H' → ℂ, ∫ x in f '' D, F x ∂μ.map f = ∫ x in D, F (f x) ∂μ := by
  let m := f.toHomeomorph.toMeasurableEquiv
  have mp : MeasurePreserving m μ (μ.map f) := ⟨m.measurable, rfl⟩
  refine ⟨fd.image_of_equiv f.toEquiv (mp.symm m).quasiMeasurePreserving
    (f.symm.toEquiv.subtypeEquiv fun x => show _ ↔ f.symm x ∈ Γ by rw [← h]; simp) fun g x => show f (f.symm g.1 * x) = g.1 * f x by simp, ?_,
    fun F => mp.setIntegral_image_emb m.measurableEmbedding F D⟩
  exact (m.map_apply _).trans (congrArg μ (preimage_image_eq _ f.injective))

theorem haar_eq_of_fd {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ] {μ ν : Measure H} (_ : μ.IsHaarMeasure) (_ : ν.IsHaarMeasure) {D E : Set H}
    (fd : IsFundamentalDomain Γ D μ) (fe : IsFundamentalDomain Γ E ν) (d : μ D = 1) (e1 : ν E = 1) : μ = ν := by
  have h := Measure.isMulLeftInvariant_eq_smul μ ν
  generalize Measure.haarScalarFactor μ ν = c at h
  have := fd.measure_eq (fe.mono (h ▸ Measure.smul_absolutelyContinuous))
  rw [d, h, Measure.smul_apply, e1] at this
  obtain rfl : c = 1 := by simpa [ENNReal.smul_def] using this.symm
  rw [h, one_smul]

theorem exists_eq_χK (χ : AddChar (AdeleRingProduct K) ℂ) (hc : Continuous χ) (hr : ∀ q, χ (φK K q) = 1) : ∃ a : K, ∀ x, χ x = χK K (φK K a * x) := by
  by_contra! ne
  have P := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isRationalAdditiveSurjection_columnCoord (F := K) (b := (0 : Fin 2)) (c := 1) rfl
  have q := qV (F := K) (n := 2) ((1 : Fin 2) : ℕ)
  let o : LocalHarmonicAnalysis.Four.IndexBelow (1 : Fin 2) := ⟨0, by simp⟩
  have z := LocalHarmonicAnalysis.StrongMultiplicityOne₂.inj psK q P (f := fun x => χ (x o)) ⟨hc.comp (continuous_apply _), fun q x => by
    simp [AddChar.map_add_eq_mul, hr]⟩ (fun ξ => ?_) 0
  · simp at z
  obtain ⟨x, hx⟩ := ne (ξ o)
  obtain ⟨u, hu⟩ := P.surj fun _ => x
  have ch : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch (χK K) ξ (fun _ => x) = χK K (φK K (ξ o) * x) := by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch, Fintype.sum_eq_single o]
    exact fun i hi => (hi (Subtype.ext (Fin.ext (Nat.lt_one_iff.1 i.2)))).elim
  refine q.integral_eq_zero (x := u) (c := conj (χK K (φK K (ξ o) * x)) * χ x) (fun γ h y => ?_) (fun h => hx ?_) fun y => ?_
  · obtain ⟨r, er⟩ := P.rat γ h
    simp only [P.add γ y, er, LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_right, psK.dualCharacter_rational, Pi.add_apply, AddChar.map_add_eq_mul, hr, one_mul]
  · rw [← Complex.inv_eq_conj (psK.nrm _), inv_mul_eq_one₀ (psK.ne _)] at h
    exact h.symm
  · simp only [P.add y u, hu, LocalHarmonicAnalysis.StrongMultiplicityOne₂.dualCharacter_add_right, ch, Pi.add_apply, AddChar.map_add_eq_mul, map_mul]
    ring

variable (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n)

def chi : AddChar (AdeleRingProduct K) ℂ where
  toFun x := Z.ψ (RamanujanSelberg.AdelicModelIsomorphism.psi.symm x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem chi_psi (x : RamanujanSelberg.Ad K) : chi Z (RamanujanSelberg.AdelicModelIsomorphism.psi x) = Z.ψ x := congrArg (fun y => (Z.ψ y : ℂ)) (RingEquiv.symm_apply_apply _ x)

theorem psi_algebraMap (q : K) : RamanujanSelberg.AdelicModelIsomorphism.psi (algebraMap K (RamanujanSelberg.Ad K) q) = φK K q :=
  Prod.ext (Prod.ext (funext fun w => RamanujanSelberg.AdelicModelIsomorphism.re_alg w q) (funext fun w => RamanujanSelberg.AdelicModelIsomorphism.co_alg w q)) rfl

theorem exists_chi_eq : ∃ a : K, a ≠ 0 ∧ ∀ x, chi Z x = χK K (φK K a * x) := by
  obtain ⟨a, h⟩ := exists_eq_χK (chi Z) (continuous_subtype_val.comp (Z.cont.comp RamanujanSelberg.AdelicModelIsomorphism.psi_symm_cont)) fun q => by
    rw [← psi_algebraMap, chi_psi, Z.triv, Circle.coe_one]
  refine ⟨a, fun z => Z.ne (AddChar.ext _ _ fun x => Circle.ext ?_), h⟩
  rw [← chi_psi, h, z]; simp

theorem ps_chi : IsNondegenerateAdeleCharacter (chi Z) := by
  obtain ⟨a, a0, h⟩ := exists_chi_eq Z
  refine ⟨continuous_subtype_val.comp (Z.cont.comp RamanujanSelberg.AdelicModelIsomorphism.psi_symm_cont), fun x => by rw [h, psK.nrm], fun q => by rw [h, ← map_mul, psK.rat],
    fun x hx => psK.nd x fun y => ?_⟩
  have := hx (φK K a⁻¹ * y)
  rwa [h, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ a0, map_one, one_mul] at this

theorem jG_e_apply_eq_psi (x : RamanujanSelberg.G K n) (i j) : (jG (e x)).val i j = RamanujanSelberg.AdelicModelIsomorphism.psi (x.val i j) := rfl

theorem superdiagonalSum_eq {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) : SymplecticTransfer.supA M = ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then M i j else 0 := by
  simp only [SymplecticTransfer.supA, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

theorem character_superdiagonalSum (x : RamanujanSelberg.G K n) : chi Z (SymplecticTransfer.supA (jG (e x)).val) = Z.χ x := by
  rw [ArtinGalois.AdelicMeasuresSpectralDensities.Fix.χ, ← chi_psi, superdiagonalSum_eq]
  simp only [jG_e_apply_eq_psi, map_sum, apply_ite RamanujanSelberg.AdelicModelIsomorphism.psi, map_zero]

theorem character_superdiagonalSum_local (v : RamanujanSelberg.Pl K) (u : AutomorphicComparison.GLv (Fin n) v) : chi Z (SymplecticTransfer.supA (jG (finitePlaceEmbeddingGL v u)).val) = Z.ψl v (SymplecticTransfer.supA u.val) := by
  have gen (ι : v.adicCompletion K →ₙ+* RamanujanSelberg.Ad K) : Z.χ (RamanujanSelberg.emb ι u) = Z.ψ (ι (SymplecticTransfer.supA u.val)) := by
    rw [ArtinGalois.AdelicMeasuresSpectralDensities.Fix.χ, superdiagonalSum_eq]
    congr 2
    simp only [map_sum, apply_ite ι, map_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ite_congr rfl (fun h => ?_) fun _ => rfl
    have ne : i ≠ j := by rintro rfl; omega
    simp [RamanujanSelberg.emb, ne]
  rw [← RamanujanSelberg.AdelicModelIsomorphism.e_fin isAdelicModelComparison_productModelEquiv, character_superdiagonalSum]
  exact gen _

theorem mem_adelicUnipotent_iff (x : RamanujanSelberg.G K n) : x ∈ ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent K n ↔ e x ∈ RankinSelbergTheory.Eu.AdelicUnipotent₂ K n := by
  rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq, ← RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA]
  refine ⟨fun h i j l => ?_, fun h => ⟨fun i j l => RamanujanSelberg.AdelicModelIsomorphism.psi.injective ?_, fun i => RamanujanSelberg.AdelicModelIsomorphism.psi.injective ?_⟩⟩
  · rcases l.eq_or_lt with rfl | l
    · rw [jG_e_apply_eq_psi, h.2, map_one, one_apply_eq]
    · rw [jG_e_apply_eq_psi, h.1 l, map_zero, one_apply_ne l.ne']
  · rw [← jG_e_apply_eq_psi, h i j (le_of_lt l), map_zero, one_apply_ne (ne_of_gt (show j < i from l))]
  · rw [← jG_e_apply_eq_psi, h i i le_rfl, map_one, one_apply_eq]

theorem e_mem_rat (x : RamanujanSelberg.G K n) : (∃ γ, rationalToAdelicGL₄ K _ γ = e x) ↔ x ∈ ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear K n := by
  simp only [← RamanujanSelberg.AdelicModelIsomorphism.e_rat isAdelicModelComparison_productModelEquiv, e.injective.eq_iff]; rfl

def eU : ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent K n ≃ₜ* AdelicColumnRadical n K 1 :=
  ContinuousMulEquiv.trans (N := RankinSelbergTheory.Eu.AdelicUnipotent₂ K n)
    { (e (K := K) (n := n)).toHomeomorph.subtype (p := (· ∈ ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent K n)) (q := (· ∈ RankinSelbergTheory.Eu.AdelicUnipotent₂ K n)) mem_adelicUnipotent_iff with
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) } RankinSelbergTheory.Eu.φU.symm

theorem whittakerCoefficient_eq {φ : RankinSelbergTheory.G K n → ℂ} (inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (x : RamanujanSelberg.G K n) :
    Z.WhittakerCoefficientAt (fun y => φ (e y)) x = RankinSelbergTheory.PartialWhittakerCoefficient (chi Z) 1 φ (e x) := by
  have : BorelSpace (ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent K n) := ⟨rfl⟩
  have := Z.hU
  have q := qV (F := K) (n := n) 1
  have := q.1
  obtain ⟨fd, vol, int⟩ := fd_map eU (Γ' := (Γ1 K (Fin n)).subgroupOf (AdelicColumnRadical n K 1)) (fun u => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL, ← e_mem_rat]
    exact exists_congr fun γ => Subtype.ext_iff) Z.fdU
  have eq : Z.μU.map eU = νV n K 1 := haar_eq_of_fd (ContinuousMulEquiv.isHaarMeasure_map _ _) q.1 fd q.2.1 (vol.trans Z.one) q.2.2.1
  rw [eq] at fd int
  rw [RankinSelbergTheory.PartialWhittakerCoefficient, q.2.1.setIntegral_eq fd, int]
  · refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [← character_superdiagonalSum, Complex.inv_eq_conj ((ps_chi Z).nrm _), map_mul]; rfl
  · rintro ⟨γ, h⟩ u
    obtain ⟨δ, hδ⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 (Subgroup.mem_subgroupOf.1 h)
    show φ (γ.1.1 * u.1.1 * _) * conj (chi Z (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA (γ.1 * u.1))) = _
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 u.2, AddChar.map_add_eq_mul, ← hδ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat, (ps_chi Z).rat, one_mul, mul_assoc]
    exact congrArg (· * _) (inv δ _)

theorem cb_of_isCuspForm_comp {φ : RankinSelbergTheory.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm fun x => φ (e x)) : RamanujanSelberg.Cb φ := RamanujanSelberg.isoC RamanujanSelberg.isoB K n e φ isAdelicModelComparison_productModelEquiv h

theorem cuspFunction_of_cb {φ : RankinSelbergTheory.G K n → ℂ} (h : RamanujanSelberg.Cb φ) : RankinSelbergTheory.Cu φ := by
  refine ⟨⟨h.cont, h.inv⟩, fun g b ⟨c, l⟩ ν E q y => ?_⟩
  obtain ⟨z, hz⟩ := h.cen (aI (tG g))
  have (u : G1 K (Fin n)) : res1 (SymplecticTransfer.rt g φ) (u * y) = z * res1 φ (u * (y * pj g)) := by
    show φ (u.1 * y.1 * g) = z * φ (u.1 * (y.1 * (pj g).1))
    rw [← hz, ← mul_assoc u.1, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc (u.1 * y.1), adelicScalar_mul_normOneProj]
  simp only [this]
  rw [integral_const_mul, h.cusp _ (RamanujanSelberg.UnipotentRadicalParametrization.rad_eq (K := K) b ▸ RamanujanSelberg.UnipotentRadicalParametrization.wt_mem b c l) ν E q, mul_zero]

theorem exists_slab_integral_eq [NeZero n] (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure] {D} (fd : RankinSelbergTheory.IsRationalFundamentalDomain n μ D) (μ₁ : Measure (G1 K (Fin n))) [μ₁.IsHaarMeasure]
    {D₁} (fd₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) : ∃ c : ℝ, 0 < c ∧ ∀ F : RankinSelbergTheory.G K n → ℂ, (∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) →
      (∀ (τ : ℝ) g, F (scA (aI τ) * g) = F g) → ∫ g in D, (RankinSelbergTheory.ad ⁻¹' Icc 1 2).indicator F g ∂μ = c * ∫ g in D₁, F g.1 ∂μ₁ := by
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨fd', hc⟩ := hc D₁ fd₁
  have n0 := RankinSelbergTheory.archimedeanDimension_pos (K := K) (ι := Fin n)
  have l0 : 0 < Real.log 2 / RankinSelbergTheory.nd K (Fin n) := div_pos (Real.log_pos one_lt_two) n0
  refine ⟨c * (Real.log 2 / RankinSelbergTheory.nd K (Fin n)), by positivity, fun F inv cen => ?_⟩
  have sp (p : G1 K (Fin n) × ℝ) : (RankinSelbergTheory.ad ⁻¹' Icc 1 2).indicator F (RankinSelbergTheory.D.spl p) =
      F p.1.1 * (Icc 0 (Real.log 2 / RankinSelbergTheory.nd K (Fin n))).indicator (fun _ => (1 : ℂ)) p.2 := by
    have iff : RankinSelbergTheory.D.spl p ∈ RankinSelbergTheory.ad ⁻¹' Icc 1 2 ↔ p.2 ∈ Icc 0 (Real.log 2 / RankinSelbergTheory.nd K (Fin n)) := by
      rw [mem_preimage, show RankinSelbergTheory.D.spl p = scA (aI p.2) * p.1.1 from rfl, RankinSelbergTheory.ad_eq, logNormDet_mul, tG_scA_aI, tG_eq_zero_of_mem_G1, add_zero, mem_Icc, mem_Icc, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left n0, le_div_iff₀' n0,
        Real.le_log_iff_exp_le two_pos]
    by_cases h : RankinSelbergTheory.D.spl p ∈ RankinSelbergTheory.ad ⁻¹' Icc 1 2
    · rw [indicator_of_mem h, indicator_of_mem (iff.1 h), mul_one]; exact cen _ _
    · rw [indicator_of_notMem h, indicator_of_notMem (iff.not.1 h), mul_zero]
  rw [IsFundamentalDomain.setIntegral_eq fd fd', hc, integral_smul_nnreal_measure, RankinSelbergTheory.D.spl.measurableEmbedding.integral_map]
  · simp only [sp]
    rw [integral_prod_mul (fun g : G1 K (Fin n) => F g.1), integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le l0.le]
    simp only [NNReal.smul_def, Complex.real_smul, sub_zero, Complex.ofReal_mul]
    ring
  · rintro ⟨_, γ, h, rfl⟩ g
    show (RankinSelbergTheory.ad ⁻¹' Icc 1 2).indicator F (rationalToAdelicGL₄ K _ γ * g) = _
    simp only [indicator, mem_preimage, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul, inv]

theorem mem_ΓR {g : RankinSelbergTheory.G K n} : g ∈ RankinSelbergTheory.ΓR K n n ↔ ∃ γ, rationalToAdelicGL₄ K _ γ = g :=
  exists_congr fun _ => and_iff_right fun i _ h => absurd i.2 (not_lt.2 h)

theorem exists_slab' [NeZero n] (μ₁ : Measure (G1 K (Fin n))) [μ₁.IsHaarMeasure] {D₁} (fd₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : RankinSelbergTheory.G K n → ℂ, (∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) → (∀ (τ : ℝ) g, F (scA (aI τ) * g) = F g) →
      ∫ x in Z.D ∩ {x | 1 ≤ RankinSelbergTheory.ad (e x) ∧ RankinSelbergTheory.ad (e x) ≤ 2}, F (e x) ∂Z.μ = c * ∫ g in D₁, F g.1 ∂μ₁ := by
  have : BorelSpace (RamanujanSelberg.G K n) := ⟨rfl⟩
  have := Z.h
  obtain ⟨fd, -, int⟩ := fd_map (H' := RankinSelbergTheory.G K n) e (Γ' := RankinSelbergTheory.ΓR K n n) (fun x => mem_ΓR.trans (e_mem_rat x)) Z.fd
  have : (Z.μ.map (e (K := K) (n := n))).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  obtain ⟨c, c0, h⟩ := exists_slab_integral_eq _ fd μ₁ fd₁
  refine ⟨c, c0, fun F inv cen => ?_⟩
  rw [← h F inv cen, int, ← setIntegral_indicator]
  · rfl
  · exact (isClosed_Icc.preimage (RankinSelbergTheory.ad_cont.comp e.continuous)).measurableSet

end ArtinSoluble.X.A12.Norm
