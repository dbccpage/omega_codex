import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.AdelicIntegralLinearInvariance
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

def T (M : Matrix ι ι K) : (ι → RamanujanSelberg.Ad K) →+ (ι → RamanujanSelberg.Ad K) where
  toFun x i := ∑ j, algebraMap K (RamanujanSelberg.Ad K) (M i j) * x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]

theorem T_cont (M : Matrix ι ι K) : Continuous (T M) := by
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (A := fun _ : ι => RamanujanSelberg.Ad K) j)

theorem T_eq (M : Matrix ι ι K) (x : ι → RamanujanSelberg.Ad K) :
    T M x = (M.map (algebraMap K (RamanujanSelberg.Ad K))).mulVec x := rfl

theorem T_comp [DecidableEq ι] {M N : Matrix ι ι K} (h : M * N = 1) (x : ι → RamanujanSelberg.Ad K) : T M (T N x) = x := by
  rw [T_eq, T_eq, mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

variable (K ι) in
def emb : (ι → K) →+ (ι → RamanujanSelberg.Ad K) where
  toFun q i := algebraMap K (RamanujanSelberg.Ad K) (q i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem T_emb (M : Matrix ι ι K) (q : ι → K) : T M (emb K ι q) = emb K ι (M.mulVec q) := by
  funext i
  show ∑ j, algebraMap K (RamanujanSelberg.Ad K) (M i j) * algebraMap K (RamanujanSelberg.Ad K) (q j) = algebraMap K (RamanujanSelberg.Ad K) (∑ j, M i j * q j)
  simp [map_sum]

variable (K ι) in
abbrev L : AddSubgroup (ι → RamanujanSelberg.Ad K) := (emb K ι).range

instance : Countable (L K ι) := by
  exact (Set.countable_range (emb K ι)).to_subtype

theorem measurableSet_box₂ : MeasurableSet (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) :=
  MeasurableSet.univ_pi fun _ => GT.San.D0_meas

theorem exists_emb_add_mem_Bx (x : ι → RamanujanSelberg.Ad K) : ∃ q : ι → K, emb K ι q + x ∈ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι := by
  choose c hc using fun i => GT.San.exists_rep (x i)
  exact ⟨c, fun i _ => hc i⟩

theorem eq_of_emb_add_mem_Bx {x : ι → RamanujanSelberg.Ad K} {q q' : ι → K} (h : emb K ι q + x ∈ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι)
    (h' : emb K ι q' + x ∈ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) : q = q' :=
  funext fun i => GT.San.rep_unique (h i trivial) (h' i trivial)

theorem isAddFundamentalDomain_preimage_box [DecidableEq ι] {M N : Matrix ι ι K} (hMN : M * N = 1) (hNM : N * M = 1) (μ : Measure (ι → RamanujanSelberg.Ad K)) :
    IsAddFundamentalDomain (L K ι) (T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) μ := by
  refine IsAddFundamentalDomain.mk' ((T_cont N).measurable measurableSet_box₂).nullMeasurableSet fun x => ?_
  obtain ⟨q, hq⟩ := exists_emb_add_mem_Bx (T N x)
  have e : ∀ p : ι → K, T N (emb K ι p + x) = emb K ι (N.mulVec p) + T N x := fun p => by rw [map_add, T_emb]
  refine ⟨⟨emb K ι (M.mulVec q), ⟨_, rfl⟩⟩, ?_, ?_⟩
  · show T N (emb K ι (M.mulVec q) + x) ∈ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι
    rwa [e, mulVec_mulVec, hNM, one_mulVec]
  · rintro ⟨y, p, rfl⟩ h
    have h' : T N (emb K ι p + x) ∈ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι := h
    rw [e] at h'
    refine Subtype.ext (congrArg (emb K ι) ?_)
    rw [← eq_of_emb_add_mem_Bx h' hq, mulVec_mulVec, hMN, one_mulVec]

theorem isAddFundamentalDomain_box [DecidableEq ι] (μ : Measure (ι → RamanujanSelberg.Ad K)) : IsAddFundamentalDomain (L K ι) (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) μ := by
  have h : T (1 : Matrix ι ι K) ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι = ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι := by
    ext x
    rw [Set.mem_preimage, T_eq, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  exact h ▸ isAddFundamentalDomain_preimage_box (one_mul 1) (one_mul 1) μ

variable (K ι) in
abbrev μ : Measure (ι → RamanujanSelberg.Ad K) := Measure.pi fun _ : ι => ArtinGalois.GlobalWhittakerIntegral.mA K

theorem vol_ne_top : μ K ι (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) ≠ ⊤ := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := K)
  have h : ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι ⊆ Set.univ.pi fun _ : ι => C := Set.pi_mono fun _ _ => hs
  exact ((measure_mono h).trans_lt (isCompact_univ_pi fun _ => hC).measure_lt_top).ne

theorem vol_ne_zero [DecidableEq ι] : μ K ι (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) ≠ 0 :=
  (isAddFundamentalDomain_box (μ K ι)).measure_ne_zero (NeZero.ne _)

theorem main [DecidableEq ι] {M N : Matrix ι ι K} (hMN : M * N = 1) (hNM : N * M = 1)
    {f : (ι → RamanujanSelberg.Ad K) → ℂ} (hf : Continuous f) (hp : ArtinGalois.GlobalWhittakerIntegral.Per f) :
    ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f (T M x)) = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f := by
  let e : (ι → RamanujanSelberg.Ad K) ≃+ (ι → RamanujanSelberg.Ad K) :=
    { T M with invFun := T N, left_inv := T_comp hNM, right_inv := T_comp hMN }
  have : (Measure.map (T M) (μ K ι)).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map (μ K ι) (T_cont M) (T_cont N)
  have hm : MeasurableSet (T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) := (T_cont N).measurable measurableSet_box₂
  have hpre : T M ⁻¹' (T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) = ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι := by
    ext x; simp [T_comp hNM]
  have hc := Measure.isAddLeftInvariant_eq_smul (Measure.map (T M) (μ K ι)) (μ K ι)
  have heq : Measure.map (T M) (μ K ι) = μ K ι := by
    have h1 := congrArg (fun m : Measure (ι → RamanujanSelberg.Ad K) => m (T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι)) hc
    simp only [Measure.map_apply (T_cont M).measurable hm, hpre, Measure.smul_apply,
      (isAddFundamentalDomain_preimage_box hMN hNM (μ K ι)).measure_eq (isAddFundamentalDomain_box (μ K ι)), ENNReal.smul_def, smul_eq_mul] at h1
    have h2 := (ENNReal.mul_eq_right vol_ne_zero vol_ne_top).1 h1.symm
    rw [hc, ENNReal.coe_eq_one.1 h2, one_smul]
  calc ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f (T M x))
      = ∫ x in T M ⁻¹' (T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι), f (T M x) ∂(μ K ι) := by rw [hpre]; rfl
    _ = ∫ x in T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι, f x ∂(Measure.map (T M) (μ K ι)) :=
        (setIntegral_map hm hf.aestronglyMeasurable (T_cont M).measurable.aemeasurable).symm
    _ = ∫ x in T N ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι, f x ∂(μ K ι) := by rw [heq]
    _ = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f := by
        refine (isAddFundamentalDomain_preimage_box hMN hNM (μ K ι)).setIntegral_eq (isAddFundamentalDomain_box (μ K ι)) ?_
        rintro ⟨y, q, rfl⟩ x
        exact hp q x

end ArtinGaloisProofs.AdelicIntegralLinearInvariance

theorem ArtinGalois.GlobalWhittakerIntegral.linI_holds : ArtinGalois.GlobalWhittakerIntegral.AdelicIntegralLinearInvariance₂ := by
  intro K _ _ ι _ _ M hM f hf hp
  exact ArtinGaloisProofs.AdelicIntegralLinearInvariance.main (M := M) (N := M⁻¹) (mul_nonsing_inv M hM) (nonsing_inv_mul M hM) hf hp
