import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset Filter Topology

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_finite_galois_containing_finset (K : Subfield Cp) (t : Finset Cp) (ht : ∀ y ∈ t, IsAlgebraic K y) :
    ∃ L : IntermediateField K Cp, FiniteDimensional K L ∧ IsGalois K L ∧ ∀ y ∈ t, y ∈ L := by
  classical
  set P : Polynomial K := ∏ y ∈ t, minpoly K y with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun y hy => minpoly.ne_zero (ht y hy).isIntegral
  have hsplit : (P.map (algebraMap K Cp)).Splits := IsAlgClosed.splits _
  have hS : Polynomial.IsSplittingField K (IntermediateField.adjoin K (P.rootSet Cp)) P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional K (IntermediateField.adjoin K (P.rootSet Cp)) :=
    Polynomial.IsSplittingField.finiteDimensional _ P
  have : Normal K (IntermediateField.adjoin K (P.rootSet Cp)) := Normal.of_isSplittingField P
  refine ⟨IntermediateField.adjoin K (P.rootSet Cp), inferInstance,
    isGalois_iff.2 ⟨inferInstance, inferInstance⟩, fun y hy => ?_⟩
  apply IntermediateField.subset_adjoin
  rw [Polynomial.mem_rootSet]
  refine ⟨hP, ?_⟩
  rw [hPdef, map_prod]
  exact Finset.prod_eq_zero hy (minpoly.aeval K y)

theorem isAlgebraic_of_subfield_le {K₁ K₂ : Subfield Cp} (h : K₁ ≤ K₂) {y : Cp} (hy : IsAlgebraic K₁ y) :
    IsAlgebraic K₂ y := by
  obtain ⟨q, hq0, hq⟩ := hy
  refine ⟨q.map (Subfield.inclusion h),
    (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hq

theorem baseField_le_fix (S : W4Base p Cp G) (H : Subgroup G) : S.F' ≤ S.fix H := by
  intro x hx σ hσ
  exact (Subgroup.mem_inf.1 hσ).2 x hx

section Mono

variable (S : W4Base p Cp G)

theorem mono_mul_mono_eq_mono_add_mul (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem mono_zero_one_eq_one : S.mono 0 1 = 1 := by
  unfold W4Base.mono
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem mono_add₂ (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f + g) = S.mono a f + S.mono a g := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_add, map_add]

theorem mono_zero₂ (a : padicRationalSpace p S.h) : S.mono a 0 = 0 := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_zero, map_zero]

theorem mono_neg₂ (a : padicRationalSpace p S.h) (f : S.PS) : S.mono a (-f) = -S.mono a f := by
  have h := mono_add₂ S a f (-f)
  rw [add_neg_cancel, mono_zero₂] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem mono_sub (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f - g) = S.mono a f - S.mono a g := by
  rw [sub_eq_add_neg, mono_add₂, mono_neg₂, ← sub_eq_add_neg]

theorem mono_sum₂ {ι : Type*} (a : padicRationalSpace p S.h) (s : Finset ι) (f : ι → S.PS) :
    S.mono a (∑ i ∈ s, f i) = ∑ i ∈ s, S.mono a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mono_zero₂]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mono_add₂, ih]

end Mono

section Decomp

variable (S : W4Base p Cp G)

theorem exists_eq_sum_fin_mono (n : ℕ) (F : Subfield Cp) {x : S.Ainf} (hx : x ∈ S.A n F) :
    ∃ (N : ℕ) (a : Fin N → padicRationalSpace p S.h) (f : Fin N → S.PS),
      (∀ i, a i ∈ S.lat n ∧ f i ∈ S.PolydiscTateAlgebra F) ∧ x = ∑ i, S.mono (a i) (f i) := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hx
    exact ⟨1, fun _ => a, fun _ => f, fun _ => ⟨ha, hf⟩, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | one =>
    exact ⟨1, fun _ => 0, fun _ => 1, fun _ => ⟨zero_mem _, one_mem _⟩,
      by simp [mono_zero_one_eq_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, a₁, f₁, h₁, rfl⟩ := hx
    obtain ⟨N₂, a₂, f₂, h₂, rfl⟩ := hy
    refine ⟨N₁ + N₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using h₁ i
      · simpa using h₂ i
    · rw [Fin.sum_univ_add]
      simp
  | neg x _ hx =>
    obtain ⟨N, a, f, h, rfl⟩ := hx
    refine ⟨N, a, fun i => -f i, fun i => ⟨(h i).1, neg_mem (h i).2⟩, ?_⟩
    simp [mono_neg₂, Finset.sum_neg_distrib]
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, a₁, f₁, h₁, rfl⟩ := hx
    obtain ⟨N₂, a₂, f₂, h₂, rfl⟩ := hy
    refine ⟨N₁ * N₂, fun k => a₁ (finProdFinEquiv.symm k).1 + a₂ (finProdFinEquiv.symm k).2,
      fun k => f₁ (finProdFinEquiv.symm k).1 * f₂ (finProdFinEquiv.symm k).2,
      fun k => ⟨add_mem (h₁ _).1 (h₂ _).1, mul_mem (h₁ _).2 (h₂ _).2⟩, ?_⟩
    have he := Equiv.sum_comp finProdFinEquiv.symm
      (fun q : Fin N₁ × Fin N₂ => S.mono (a₁ q.1 + a₂ q.2) (f₁ q.1 * f₂ q.2))
    rw [he, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp [mono_mul_mono_eq_mono_add_mul]

theorem exists_eq_sum_finset_mono (n : ℕ) (F : Subfield Cp) {x : S.Ainf} (hx : x ∈ S.A n F) :
    ∃ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n) ∧ (∀ a, f a ∈ S.PolydiscTateAlgebra F) ∧ x = ∑ a ∈ s, S.mono a (f a) := by
  classical
  obtain ⟨N, a, f, h, rfl⟩ := exists_eq_sum_fin_mono S n F hx
  refine ⟨univ.image a, fun v => ∑ i with a i = v, f i, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact (h i).1
  · intro v
    exact sum_mem fun i _ => (h i).2
  · refine (Finset.sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem a (mem_univ i))
      (fun i => S.mono (a i) (f i))).symm.trans ?_
    refine sum_congr rfl fun v _ => ?_
    rw [mono_sum₂]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2]

end Decomp

section Norms

variable (S : W4Base p Cp G)

theorem qnorm_sum_mono_le {ι : Type*} (s : Finset ι) (a : ι → padicRationalSpace p S.h) (h : ι → S.PS)
    {M : ℝ} (hM : 0 ≤ M) (hh : ∀ i ∈ s, h i ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (h i) ≤ M) :
    S.qnorm (∑ i ∈ s, S.mono (a i) (h i)) ≤ M := by
  classical
  set y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) := ∑ i ∈ s, AddMonoidAlgebra.single (a i) (h i)
    with hydef
  have hcoeff : ∀ v, y.coeff v = ∑ i ∈ s with a i = v, h i := by
    intro v
    rw [hydef, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hyOP : ∀ v, y.coeff v ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (y.coeff v) ≤ M := fun v => by
    rw [hcoeff]
    exact sum_mem_restricted_and_gauss_le S _ _ hM fun i hi => hh i (mem_filter.1 hi).1
  have hmk : Ideal.Quotient.mk (Ideal.span S.rel) y = ∑ i ∈ s, S.mono (a i) (h i) := by
    rw [hydef, map_sum]
    rfl
  unfold W4Base.qnorm
  refine (ciInf_le ⟨0, ?_⟩ ⟨y, fun v => (hyOP v).1, hmk⟩).trans ?_
  · rintro _ ⟨z, rfl⟩
    exact Real.iSup_nonneg fun v => gauss_nonneg₂ S _
  · show (⨆ v, S.gauss (y.coeff v)) ≤ M
    exact ciSup_le fun v => (hyOP v).2

theorem snorm_le_qnorm (x : S.Ainf) : S.snorm x ≤ S.qnorm x := by
  have h0 : ∀ z, 0 ≤ S.qnorm z := fun z =>
    Real.iInf_nonneg fun y => Real.iSup_nonneg fun v => gauss_nonneg₂ S _
  unfold W4Base.snorm
  refine (ciInf_le ⟨0, ?_⟩ 0).trans ?_
  · rintro _ ⟨k, rfl⟩
    exact Real.rpow_nonneg (h0 _) _
  · simp

theorem exists_algebraic_polynomial_gauss_sub_le {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ (Φ : Finset (Fin S.g →₀ ℕ)) (P : MvPolynomial (Fin S.g) Cp),
      (∀ I ∉ Φ, coeff I (P : S.PS) = 0) ∧ (∀ I, IsAlgebraic S.F' (coeff I (P : S.PS))) ∧
      S.gauss (f - (P : S.PS)) ≤ η ∧ S.gauss (P : S.PS) ≤ S.gauss f := by
  classical
  set w : (Fin S.g →₀ ℕ) → ℝ := fun t => t.prod (S.rad · ^ ·) with hw
  have hwpos : ∀ t, 0 < w t := fun t =>
    Finset.prod_pos fun i _ => pow_pos (aedeca_rad_pos S i) _
  have hres : Tendsto (fun t => ‖coeff t f‖ * w t) cofinite (𝓝 0) := (Subring.mem_inf.1 hf).1
  have hfin : {t | ¬ ‖coeff t f‖ * w t < η}.Finite :=
    Filter.eventually_cofinite.1 (hres.eventually (Iio_mem_nhds hη))
  set Φ := hfin.toFinset with hΦdef
  have hΦ : ∀ t, t ∈ Φ ↔ η ≤ ‖coeff t f‖ * w t := by
    intro t
    simp [Φ]
  have hch : ∀ t, ∃ y : Cp, IsAlgebraic S.F' y ∧ ‖coeff t f - y‖ < η / w t := fun t =>
    S.dense_alg _ _ (div_pos hη (hwpos t))
  choose y hyalg hyclose using hch
  set P : MvPolynomial (Fin S.g) Cp := ∑ I ∈ Φ, MvPolynomial.monomial I (y I) with hPdef
  have hgc : ∀ t, coeff t (P : S.PS) = if t ∈ Φ then y t else 0 := by
    intro t
    rw [MvPolynomial.coeff_coe, hPdef, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have h1 : ∀ t, ‖coeff t (f - (P : S.PS))‖ * w t ≤ η := by
    intro t
    rw [map_sub, hgc]
    split_ifs with ht
    · have := hyclose t
      rw [lt_div_iff₀ (hwpos t)] at this
      exact this.le
    · rw [sub_zero]
      exact (not_le.1 fun h => ht ((hΦ t).2 h)).le
  have h2 : ∀ t, ‖coeff t (P : S.PS)‖ ≤ ‖coeff t f‖ := by
    intro t
    rw [hgc]
    split_ifs with ht
    · have hlt : ‖coeff t f - y t‖ ≤ ‖coeff t f‖ := by
        refine (hyclose t).le.trans ?_
        rw [div_le_iff₀ (hwpos t)]
        exact (hΦ t).1 ht
      calc ‖y t‖ = ‖coeff t f + -(coeff t f - y t)‖ := by ring_nf
        _ ≤ max ‖coeff t f‖ ‖-(coeff t f - y t)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = ‖coeff t f‖ := by rw [norm_neg]; exact max_eq_left hlt
    · simp
  refine ⟨Φ, P, fun t ht => by rw [hgc, if_neg ht], fun t => ?_, ?_, ?_⟩
  · rw [hgc]
    split_ifs
    exacts [hyalg t, isAlgebraic_zero]
  · unfold W4Base.gauss MvPowerSeries.gaussNorm
    exact ciSup_le fun t => h1 t
  · unfold W4Base.gauss MvPowerSeries.gaussNorm
    exact ciSup_le fun t => (mul_le_mul_of_nonneg_right (h2 t) (hwpos t).le).trans
      (le_ciSup (hasGaussNorm_rad_of_mem_restricted S hf) t)

end Norms

theorem algebraicCoeffDensity_thm (S : W4Base p Cp G) : algebraicCoeffDensity S := by
  classical
  intro hfix H hH n x hx η hη
  obtain ⟨-, hF'le, bs, hbs⟩ := hfix H hH
  let IF : IntermediateField S.F' Cp := (S.fix H).toIntermediateField fun c => hF'le c.2
  have hIFle : Subalgebra.toSubmodule IF.toSubalgebra ≤ Submodule.span S.F' (bs : Set Cp) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := hbs z hz
    refine Submodule.sum_mem _ fun b hb => ?_
    have : c b * b = (⟨c b, hc b⟩ : S.F') • b := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hb)
  have hIFfin : FiniteDimensional S.F' (Subalgebra.toSubmodule IF.toSubalgebra) :=
    Submodule.finiteDimensional_of_le hIFle
  have : FiniteDimensional S.F' IF := hIFfin
  let bIF := Module.finBasis S.F' IF
  obtain ⟨s, f, hs, hfOP, rfl⟩ := exists_eq_sum_finset_mono S n ⊤ hx
  choose Φ P hP0 hPalg hPη hPle using fun v => exists_algebraic_polynomial_gauss_sub_le S (hfOP v) hη
  set t : Finset Cp := (univ.image fun i => (bIF i : Cp)) ∪
    s.biUnion fun v => (Φ v).image fun I => coeff I (P v : S.PS) with htdef
  have ht : ∀ z ∈ t, IsAlgebraic S.F' z := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (bIF i))
    · obtain ⟨v, -, hz⟩ := mem_biUnion.1 hz
      obtain ⟨I, -, rfl⟩ := mem_image.1 hz
      exact hPalg v I
  obtain ⟨L, hIsLocallyFiniteVector, hLgal, hLt⟩ := exists_finite_galois_containing_finset S.F' t ht
  have hfixL : S.fix H ≤ L.toSubfield := by
    intro z hz
    have h1 := congrArg Subtype.val (bIF.sum_repr (⟨z, hz⟩ : IF))
    simp only at h1
    rw [← h1]
    push_cast
    exact sum_mem fun i _ => L.smul_mem
      (hLt _ (mem_union_left _ (mem_image_of_mem (fun i => (bIF i : Cp)) (mem_univ i))))
  have hgL : ∀ v ∈ s, (P v : S.PS) ∈ S.PolydiscTateAlgebra L.toSubfield := by
    intro v hv
    refine Subring.mem_inf.2 ⟨?_, fun I => ?_⟩
    · show MvPowerSeries.IsRestricted S.rad (P v : S.PS)
      refine tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.2 ?_)
      refine (Φ v).finite_toSet.subset fun I hI => ?_
      simp only [Set.mem_ofPred_eq] at hI
      by_contra hIΦ
      exact hI (by rw [hP0 v I hIΦ]; simp)
    · by_cases hI : I ∈ Φ v
      · exact hLt _ (mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_image.2 ⟨I, hI, rfl⟩⟩))
      · rw [hP0 v I hI]
        exact zero_mem _
  have hsub : (∑ a ∈ s, S.mono a (f a)) - ∑ a ∈ s, S.mono a (P a : S.PS) =
      ∑ a ∈ s, S.mono a (f a - (P a : S.PS)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => (mono_sub S a _ _).symm
  have hq : S.qnorm ((∑ a ∈ s, S.mono a (f a)) - ∑ a ∈ s, S.mono a (P a : S.PS)) ≤ η := by
    rw [hsub]
    refine qnorm_sum_mono_le S s id (fun a => f a - (P a : S.PS)) hη.le fun a ha =>
      ⟨sub_mem (hfOP a) (Subring.mem_inf.2 ⟨(Subring.mem_inf.1 (hgL a ha)).1,
        fun _ => Subfield.mem_top _⟩), hPη a⟩
  exact ⟨L, hIsLocallyFiniteVector, hLgal, hfixL, s, f, fun a => (P a : S.PS),
    fun a ha => ⟨hs a ha, hfOP a, hgL a ha, ⟨P a, rfl⟩, hPη a, hPle a⟩, rfl, hq,
    (snorm_le_qnorm S _).trans hq⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
