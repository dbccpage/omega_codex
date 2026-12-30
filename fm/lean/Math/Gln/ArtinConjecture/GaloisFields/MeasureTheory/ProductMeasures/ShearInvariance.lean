import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Function
noncomputable section
namespace ArtinGaloisProofs.ShearIntegral
variable {K : Type} [Field K] [NumberField K]

theorem shift (h : RamanujanSelberg.Ad K → ℂ) (hp : ∀ (a : K) t, h (algebraMap K (RamanujanSelberg.Ad K) a + t) = h t) (c : RamanujanSelberg.Ad K) :
    ∫ t in GT.San.D0 K, h (t + c) ∂(ArtinGalois.GlobalWhittakerIntegral.mA K) = ∫ t in GT.San.D0 K, h t ∂(ArtinGalois.GlobalWhittakerIntegral.mA K) := by
  have hm : MeasurableSet ((fun t : RamanujanSelberg.Ad K => t - c) ⁻¹' GT.San.D0 K) :=
    GT.San.D0_meas.preimage (continuous_id.sub continuous_const).measurable
  have hd : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K)
      ((fun t : RamanujanSelberg.Ad K => t - c) ⁻¹' GT.San.D0 K) (ArtinGalois.GlobalWhittakerIntegral.mA K) := by
    refine IsAddFundamentalDomain.mk' hm.nullMeasurableSet fun x => ?_
    obtain ⟨a, ha⟩ := GT.San.exists_rep (x - c)
    refine ⟨⟨algebraMap K (RamanujanSelberg.Ad K) a, ⟨a, rfl⟩⟩, ?_, ?_⟩
    · show algebraMap K (RamanujanSelberg.Ad K) a + x - c ∈ GT.San.D0 K
      rwa [add_sub_assoc]
    · rintro ⟨y, a', rfl⟩ h'
      have h'' : algebraMap K (RamanujanSelberg.Ad K) a' + x - c ∈ GT.San.D0 K := h'
      rw [add_sub_assoc] at h''
      exact Subtype.ext (congrArg (algebraMap K (RamanujanSelberg.Ad K)) (GT.San.rep_unique h'' ha))
  have e := (measurePreserving_add_right (ArtinGalois.GlobalWhittakerIntegral.mA K) c).setIntegral_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding h ((fun t : RamanujanSelberg.Ad K => t - c) ⁻¹' GT.San.D0 K)
  have e2 : (fun t : RamanujanSelberg.Ad K => t + c) ⁻¹' ((fun t : RamanujanSelberg.Ad K => t - c) ⁻¹' GT.San.D0 K) = GT.San.D0 K := by
    ext t; simp
  rw [e2] at e
  rw [e]
  refine hd.setIntegral_eq (GT.San.fd _) ?_
  rintro ⟨y, a, rfl⟩ x
  exact hp a x

variable {ι : Type} [Fintype ι]

theorem resample [DecidableEq ι] {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (i : ι) :
    ((Measure.pi fun _ : ι => ν).prod ν).map (fun p => update p.1 i p.2) =
      ν Set.univ • Measure.pi fun _ : ι => ν := by
  have hu : Measurable fun p : (ι → X) × X => update p.1 i p.2 := measurable_update'
  refine ext_of_generate_finite _ generateFrom_pi.symm
    (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : ∀ j, MeasurableSet (s j) := fun j => hs j (Set.mem_univ j)
    have e : (fun p : (ι → X) × X => update p.1 i p.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (update s i Set.univ)) ×ˢ s i := by
      ext ⟨x, t⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, by simpa using h i⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using h j
      · rintro ⟨h, ht⟩ j
        by_cases hj : j = i
        · subst hj; simpa using ht
        · simpa [hj] using h j
    rw [Measure.map_apply hu (MeasurableSet.univ_pi hs'), e, Measure.prod_prod, Measure.smul_apply,
      Measure.pi_pi, Measure.pi_pi, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => ν (s j)) (Finset.mem_univ i), update_self]
    have : ∏ j ∈ Finset.univ.erase i, ν (update s i Set.univ j) = ∏ j ∈ Finset.univ.erase i, ν (s j) :=
      Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  · rw [Measure.map_apply hu MeasurableSet.univ, Measure.smul_apply, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, smul_eq_mul, mul_comm]

theorem integral_congr_coord [DecidableEq ι] {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (i : ι) (F G : (ι → X) → ℂ) (hF : Integrable F (Measure.pi fun _ : ι => ν))
    (hG : Integrable G (Measure.pi fun _ : ι => ν))
    (h : ∀ x, ∫ t, F (update x i t) ∂ν = ∫ t, G (update x i t) ∂ν) :
    ∫ x, F x ∂(Measure.pi fun _ : ι => ν) = ∫ x, G x ∂(Measure.pi fun _ : ι => ν) := by
  by_cases h0 : ν Set.univ = 0
  · have : (Measure.pi fun _ : ι => ν) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp [this]
  have hu : Measurable fun p : (ι → X) × X => update p.1 i p.2 := measurable_update'
  have key : ∀ H : (ι → X) → ℂ, Integrable H (Measure.pi fun _ : ι => ν) →
      (ν Set.univ).toReal • ∫ x, H x ∂(Measure.pi fun _ : ι => ν) =
        ∫ x, ∫ t, H (update x i t) ∂ν ∂(Measure.pi fun _ : ι => ν) := by
    intro H hH
    have h1 : Integrable H (((Measure.pi fun _ : ι => ν).prod ν).map (fun p => update p.1 i p.2)) := by
      rw [resample]; exact hH.smul_measure (measure_ne_top _ _)
    rw [← integral_smul_measure, ← resample ν i, integral_map hu.aemeasurable h1.aestronglyMeasurable]
    exact integral_prod _ ((integrable_map_measure h1.aestronglyMeasurable hu.aemeasurable).1 h1)
  refine smul_right_injective ℂ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩) ?_
  simp only
  rw [key F hF, key G hG]
  simp_rw [h]

theorem d0_fin : IsFiniteMeasure ((ArtinGalois.GlobalWhittakerIntegral.mA K).restrict (GT.San.D0 K)) := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := K)
  exact isFiniteMeasure_restrict.2 ((measure_mono hs).trans_lt hC.measure_lt_top).ne

theorem int_box (F : (ι → RamanujanSelberg.Ad K) → ℂ) (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : ι => (ArtinGalois.GlobalWhittakerIntegral.mA K).restrict (GT.San.D0 K)) := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := K)
  rw [← Measure.restrict_pi_pi]
  exact (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => hC)).mono_set
    (Set.pi_mono fun _ _ => hs)

theorem iq_eq_integral_pi (F : (ι → RamanujanSelberg.Ad K) → ℂ) :
    ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K F = ∫ x, F x ∂(Measure.pi fun _ : ι => (ArtinGalois.GlobalWhittakerIntegral.mA K).restrict (GT.San.D0 K)) := by
  rw [← Measure.restrict_pi_pi]; rfl

theorem shear [LinearOrder ι] (f : (ι → RamanujanSelberg.Ad K) → ℂ) (s : ι → (ι → RamanujanSelberg.Ad K) → RamanujanSelberg.Ad K)
    (hf : Continuous f) (hp : ArtinGalois.GlobalWhittakerIntegral.Per f) (hs : ∀ i, Continuous (s i))
    (hd : ∀ i x y, (∀ j, j < i → x j = y j) → s i x = s i y) :
    ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f (x + fun i => s i x)) = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f := by
  classical
  have := d0_fin (K := K)
  let T : Finset ι → (ι → RamanujanSelberg.Ad K) → (ι → RamanujanSelberg.Ad K) := fun A x j => if j ∈ A then x j + s j x else x j
  have hT : ∀ A, Continuous (T A) := fun A => continuous_pi fun j => by
    by_cases hj : j ∈ A
    · simp only [T, if_pos hj]; exact (continuous_apply j).add (hs j)
    · simp only [T, if_neg hj]; exact continuous_apply j
  have main : ∀ A : Finset ι, ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f (T A x)) = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f := by
    intro A
    induction A using Finset.induction_on_max with
    | empty => simp [T]
    | insert i A hA ih =>
      rw [← ih, iq_eq_integral_pi, iq_eq_integral_pi]
      refine integral_congr_coord _ i _ _ (int_box _ (hf.comp (hT _))) (int_box _ (hf.comp (hT _))) fun x => ?_
      have hi : i ∉ A := fun h => lt_irrefl i (hA i h)
      have hsu : ∀ j, j ≤ i → ∀ t, s j (update x i t) = s j x := fun j hj t =>
        hd j _ _ fun k hk => update_of_ne (hk.trans_le hj).ne t x
      have e1 : ∀ t, T (insert i A) (update x i t) = update (T A x) i (t + s i x) := fun t => by
        funext j
        by_cases hj : j = i
        · subst hj; simp [T, hsu _ le_rfl]
        · by_cases hjA : j ∈ A
          · simp [T, hj, hjA, hsu _ (hA j hjA).le]
          · simp [T, hj, hjA]
      have e2 : ∀ t, T A (update x i t) = update (T A x) i t := fun t => by
        funext j
        by_cases hj : j = i
        · subst hj; simp [T, hi]
        · by_cases hjA : j ∈ A
          · simp [T, hj, hjA, hsu _ (hA j hjA).le]
          · simp [T, hj, hjA]
      simp only [e1, e2]
      refine shift (fun t => f (update (T A x) i t)) (fun a t => ?_) (s i x)
      rw [← hp (Pi.single i a) (update (T A x) i t)]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have := main Finset.univ
  simp only [T, Finset.mem_univ, if_true] at this
  exact this

end ArtinGaloisProofs.ShearIntegral

theorem ArtinGalois.GlobalWhittakerIntegral.shearI_holds : ArtinGalois.GlobalWhittakerIntegral.ShearI := by
  unfold ArtinGalois.GlobalWhittakerIntegral.ShearI
  intro K _ _ ι _ _ f s hf hp hs hd
  exact ArtinGaloisProofs.ShearIntegral.shear f s hf hp hs hd
