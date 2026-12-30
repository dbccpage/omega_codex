import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.SlabIntegralUnfolding
open ArtinGaloisProofs.z6quo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem cone_convex : Convex ℝ X.cone := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ σ => ?_
  have e : hm ((a • x + b • y) σ) = (a : ℂ) • hm (x σ) + (b : ℂ) • hm (y σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_add₆, hermitianMatrix_smul₅, hermitianMatrix_smul₅]
  rw [e]
  exact ((hx σ).smul (Complex.zero_lt_real.2 ha)).add ((hy σ).smul (Complex.zero_lt_real.2 hb))

theorem card_pos : 0 < Fintype.card X.ι := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∈ X.Φ := by
    by_cases h : σ ∈ X.Φ
    · exact ⟨σ, h⟩
    · exact ⟨_, not_not.1 (mt (X.typ σ).2 h)⟩
  exact Fintype.card_pos_iff.2 ⟨(⟨τ, hτ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩

theorem openSimplexCone_meas {d : ℕ} (σ : Fin d → X.Z) : MeasurableSet (X.openSimplexCone σ) := by
  let L : (Fin d → ℝ) → X.H := fun t => ∑ i, t i • (σ i).1
  have e : X.openSimplexCone σ = ⋃ n : ℕ, L '' (Set.univ.pi fun _ => Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, (t i + (t i)⁻¹))
      refine ⟨n, t, fun i => ?_, rfl⟩
      have h := Finset.single_le_sum (f := fun i => t i + (t i)⁻¹)
        (fun j _ => (add_pos (ht j) (inv_pos.2 (ht j))).le) (Finset.mem_univ i)
      have h' := inv_pos.2 (ht i)
      refine ⟨?_, by linarith [ht i]⟩
      rw [one_div, inv_le_comm₀ (by positivity) (ht i)]
      linarith [ht i]
    · rintro ⟨n, t, ht, rfl⟩
      exact ⟨t, fun i => lt_of_lt_of_le (by positivity) (ht i).1, rfl⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ((isCompact_univ_pi fun _ => isCompact_Icc).image ?_).measurableSet
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

def unitToExpBand : Set X.Z := {z | 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1}

theorem measurableSet_band₂ : MeasurableSet (unitToExpBand X) :=
  (measurableSet_le measurable_const (m_meas X)).inter (measurableSet_le (m_meas X) measurable_const)

def F (f : X.Z → ℂ) (z : X.Z) : ℂ := f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))

def A {d : ℕ} (σ : Fin d → X.Z) : Set X.H :=
  X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1}

theorem A_meas {d : ℕ} (σ : Fin d → X.Z) : MeasurableSet (A X σ) :=
  (openSimplexCone_meas X σ).inter
    ((measurableSet_le measurable_const ((continuous_dete₂ X).measurable.mul_const _)).inter
      (measurableSet_le ((continuous_dete₂ X).measurable.mul_const _) measurable_const))

theorem A_cover {d : ℕ} (hd : 0 < d) (σ : Fin d → X.Z) (hs : ∀ i, (σ i).1 ∈ X.cone) :
    ∃ C : Set X.H, IsCompact C ∧ C ⊆ X.cone ∧ A X σ ⊆ C := by
  let C₀ : Set X.H := convexHull ℝ (Set.range fun i => (σ i).1)
  have hC₀ : IsCompact C₀ := (Set.finite_range _).isCompact_convexHull ℝ
  have hC₀' : C₀ ⊆ X.cone := convexHull_min (Set.range_subset_iff.2 hs) (cone_convex X)
  obtain ⟨C, hC, hC', hcov⟩ := slab_translate_mem_compact X hC₀ hC₀' (X.tag σ).out
  refine ⟨C, hC, hC', ?_⟩
  rintro y ⟨⟨t, ht, rfl⟩, h1, h2⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set T := ∑ i, t i with hT
  have hT0 : 0 < T := Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  have hx : ∑ i, (t i / T) • (σ i).1 ∈ C₀ := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => (div_pos (ht i) hT0).le) ?_
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [← Finset.sum_div, ← hT, div_self hT0.ne']
  have e : T • ∑ i, (t i / T) • (σ i).1 = ∑ i, t i • (σ i).1 := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_div_cancel₀ _ hT0.ne']
  rw [← e]
  refine hcov T hT0 _ hx ?_ ?_
  · rw [e, m_eq]; exact h1
  · rw [e, m_eq]; exact h2

def S {d : ℕ} (σ : Fin d → X.Z) : Set X.Z := A X σ ×ˢ {X.tag σ}

theorem S_meas {d : ℕ} (σ : Fin d → X.Z) : MeasurableSet (S X σ) :=
  (A_meas X σ).prod (measurableSet_singleton _)

theorem S_cone {d : ℕ} (hd : 0 < d) (σ : Fin d → X.Z) (hs : ∀ i, (σ i).1 ∈ X.cone) : S X σ ⊆ coneCylinder X := by
  obtain ⟨C, -, hC', hA⟩ := A_cover X hd σ hs
  exact fun z hz => hC' (hA hz.1)

theorem mem_S_iff {d : ℕ} (σ : Fin d → X.Z) (z : X.Z) :
    z ∈ S X σ ↔ (z.1 ∈ X.openSimplexCone σ ∧ z.2 = X.tag σ) ∧ z ∈ unitToExpBand X := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 : z.2 = X.tag σ⟩
    refine ⟨⟨h1, h3⟩, ?_⟩
    show 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1
    rw [Setup.m, h3]; exact h2
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    have h2' : 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1 := h2
    rw [Setup.m, h3] at h2'; exact h2'

theorem int_S {f : X.Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) X.cone) {d : ℕ} (hd : 0 < d)
    (σ : Fin d → X.Z) (hs : ∀ i, (σ i).1 ∈ X.cone) :
    IntegrableOn (F X f) (S X σ) X.μ ∧
      ∫ z in S X σ, F X f z ∂X.μ = ∫ y in A X σ, f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
  obtain ⟨C, hC, hC', hA⟩ := A_cover X hd σ hs
  have hc : ContinuousOn (fun y => F X f (y, X.tag σ)) C := by
    refine ((hf _).mono hC').mul (ContinuousOn.cpow_const
      (Complex.continuous_ofReal.comp (continuous_dete₂ X)).continuousOn fun y hy => ?_)
    exact Or.inl (by simpa using coneDeterminant_pos_of_mem X (hC' hy))
  have hi : IntegrableOn (fun y => F X f (y, X.tag σ)) (A X σ) :=
    (hc.integrableOn_compact hC).mono_set hA
  have e : X.μ.restrict (S X σ) = ((volume : Measure X.H).restrict (A X σ)).prod (Measure.dirac (X.tag σ)) := by
    rw [Setup.μ, S, ← Measure.prod_restrict, Measure.restrict_singleton, Measure.count_singleton, one_smul]
  have hh : IntegrableOn (F X f) (S X σ) X.μ := by
    have h1 : IntegrableOn (fun z : X.Z => F X f (z.1, X.tag σ)) (S X σ) X.μ := by
      rw [IntegrableOn, e]
      exact hi.comp_fst _
    refine h1.congr_fun (fun z hz => ?_) (S_meas X σ)
    have : z.2 = X.tag σ := hz.2
    show F X f (z.1, X.tag σ) = F X f z
    rw [← this]
  refine ⟨hh, ?_⟩
  have h2 := hh
  rw [IntegrableOn, e] at h2
  rw [e, integral_prod _ h2]
  simp only [integral_dirac]
  rfl

theorem F_T {f : X.Z → ℂ} (hinv : ∀ g z, f (X.vertexAction₂ g z) = f z) (g : GL (Fin N) K) {z : X.Z} (hz : z ∈ coneCylinder X) :
    (cc g : ℂ) * F X f (T X g z) = F X f z := by
  have hd : X.detProduct₂ (X.act g z.1) = ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) * X.detProduct₂ z.1 := by
    rw [← prod_Phi X, Setup.detProduct₂, Setup.detProduct₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [z6quo.hermitianMatrix_act₄, det_mul, det_mul, det_conjTranspose, show g.val.map σ.1 = σ.1.mapMatrix g.val from rfl,
      ← RingHom.map_det, mul_comm _ (star _), ← mul_assoc, mul_comm (star _) _, Complex.star_def, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  show (cc g : ℂ) * (f (X.vertexAction₂ g z) * (X.detProduct₂ (X.act g z.1) : ℂ) ^ (-(N : ℂ))) = f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))
  rw [hinv, hd, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast]
  have : ((((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) : ℂ)) ^ N ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Rat.cast_ne_zero.2 (abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (det_ne g)))))
  simp only [cc, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  field_simp

theorem hasSum_hits {f : X.Z → ℂ} (hinv : ∀ g z, f (X.vertexAction₂ g z) = f z)
    (σ : Fin (Fintype.card X.ι) → X.Z) {z : X.Z} (hz : z ∈ coneCylinder X) (hfin : (ArtinGalois.FundamentalChainSplit.hits X σ z).Finite) :
    HasSum (fun g => (cc g : ℂ) * (S X σ).indicator (F X f) (T X g z))
      (((ArtinGalois.FundamentalChainSplit.hits X σ z).ncard : ℂ) * (unitToExpBand X).indicator (F X f) z) := by
  have key : ∀ g, (cc g : ℂ) * (S X σ).indicator (F X f) (T X g z) =
      if g ∈ hfin.toFinset then (unitToExpBand X).indicator (F X f) z else 0 := fun g => by
    have hb : T X g z ∈ unitToExpBand X ↔ z ∈ unitToExpBand X := by
      show (1 ≤ X.m _ ∧ X.m _ ≤ _) ↔ (1 ≤ X.m z ∧ X.m z ≤ _)
      rw [m_T]
    have hS : T X g z ∈ S X σ ↔ g ∈ hfin.toFinset ∧ z ∈ unitToExpBand X := by
      rw [mem_S_iff, hb, Set.Finite.mem_toFinset]; rfl
    by_cases h1 : g ∈ hfin.toFinset
    · by_cases h2 : z ∈ unitToExpBand X
      · rw [Set.indicator_of_mem (hS.2 ⟨h1, h2⟩), if_pos h1, Set.indicator_of_mem h2, F_T X hinv g hz]
      · rw [Set.indicator_of_notMem (fun h => h2 (hS.1 h).2), if_pos h1, Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem (fun h => h1 (hS.1 h).1), if_neg h1, mul_zero]
  simp only [key]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (f := fun g => if g ∈ hfin.toFinset then (unitToExpBand X).indicator (F X f) z else 0) (s := hfin.toFinset)
    (fun g hg => if_neg hg)
  rwa [Finset.sum_congr rfl (fun g hg => if_pos hg), Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at h

end ArtinGaloisProofs.SlabIntegralUnfolding

theorem ArtinGalois.FundamentalChainSplit.unfold_holds : ArtinGalois.FundamentalChainSplit.Unfold := by
  unfold ArtinGalois.FundamentalChainSplit.Unfold
  intro K _ _ N X o c ch _ _ hsupp hcov
  unfold ArtinGalois.FundamentalChainSplit.Integ
  intro D hD f hf hinv hshort
  obtain ⟨hfin, hae⟩ := hcov
  have hd := ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X
  let co : (Fin (Fintype.card X.ι) → X.Z) → ℂ := fun σ => ((ch σ * X.orient o σ : ℤ) : ℂ)
  let h : X.Z → ℂ := fun z => ∑ σ ∈ ch.support, co σ * (ArtinGaloisProofs.SlabIntegralUnfolding.S X σ).indicator (ArtinGaloisProofs.SlabIntegralUnfolding.F X f) z
  have hI := fun σ (hσ : σ ∈ ch.support) => ArtinGaloisProofs.SlabIntegralUnfolding.int_S X hf hd σ (hsupp σ hσ).1
  have hi : ∀ σ ∈ ch.support, Integrable (fun z => co σ * (ArtinGaloisProofs.SlabIntegralUnfolding.S X σ).indicator (ArtinGaloisProofs.SlabIntegralUnfolding.F X f) z) X.μ :=
    fun σ hσ => ((integrable_indicator_iff (ArtinGaloisProofs.SlabIntegralUnfolding.S_meas X σ)).2 (hI σ hσ).1).const_mul _
  have hh : Integrable h X.μ := integrable_finsetSum _ hi
  have hs : ∀ z, z ∉ ArtinGaloisProofs.z6quo.coneCylinder X → h z = 0 := fun z hz => Finset.sum_eq_zero fun σ hσ => by
    rw [Set.indicator_of_notMem fun h' => hz (ArtinGaloisProofs.SlabIntegralUnfolding.S_cone X hd σ (hsupp σ hσ).1 h'), mul_zero]
  have lhs : ∫ z, h z ∂X.μ = ∑ σ ∈ ch.support, co σ *
      ∫ y in ArtinGaloisProofs.SlabIntegralUnfolding.A X σ, f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [integral_const_mul, integral_indicator (ArtinGaloisProofs.SlabIntegralUnfolding.S_meas X σ), (hI σ hσ).2]
  refine lhs.symm.trans ?_
  rw [ArtinGaloisProofs.z6quo.int_fd X hD hh hs,
    show X.slab D = D ∩ ArtinGaloisProofs.SlabIntegralUnfolding.unitToExpBand X from rfl, ← setIntegral_indicator (ArtinGaloisProofs.SlabIntegralUnfolding.measurableSet_band₂ X)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hD.1, ae_restrict_of_ae hae] with z hzD hz
  have hzc : z.1 ∈ X.cone := hD.2.1 z hzD
  have hsum := hasSum_sum (s := ch.support) fun σ hσ =>
    (ArtinGaloisProofs.SlabIntegralUnfolding.hasSum_hits X hinv σ hzc (hfin σ hσ z hzc)).mul_left (co σ)
  have e : (fun g => (ArtinGaloisProofs.z6quo.cc g : ℂ) * h (ArtinGaloisProofs.z6quo.T X g z)) = fun g => ∑ σ ∈ ch.support,
      co σ * ((ArtinGaloisProofs.z6quo.cc g : ℂ) * (ArtinGaloisProofs.SlabIntegralUnfolding.S X σ).indicator (ArtinGaloisProofs.SlabIntegralUnfolding.F X f) (ArtinGaloisProofs.z6quo.T X g z)) := by
    funext g
    simp only [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [e, hsum.tsum_eq]
  by_cases hsh : X.Short c z
  · have h0 : (ArtinGaloisProofs.SlabIntegralUnfolding.unitToExpBand X).indicator (ArtinGaloisProofs.SlabIntegralUnfolding.F X f) z = 0 :=
      Set.indicator_apply_eq_zero.2 fun _ => by simp [ArtinGaloisProofs.SlabIntegralUnfolding.F, hshort z hsh]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact h0.symm
  · have hc := congrArg (fun n : ℤ => (n : ℂ)) (hz hzc hsh)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hc
    simp only [co, Int.cast_mul, ← mul_assoc, ← Finset.sum_mul, hc, one_mul]
    rfl
