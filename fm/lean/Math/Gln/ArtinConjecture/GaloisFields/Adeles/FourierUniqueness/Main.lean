import Gln.ArtinConjecture.GaloisFields.Adeles.FourierUniqueness.Completeness
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.AdelicFourierUniqueness
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

abbrev PS (K : Type) [Field K] [NumberField K] (ι : Type) : AddSubgroup (ι → RamanujanSelberg.Ad K) :=
  AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 K) K
instance : Countable (PS K ι) :=
  Function.Injective.countable (f := fun y (p : ι) =>
    (⟨y.1 p, y.2 p (Set.mem_univ p)⟩ : AdeleRing.principalSubgroup (𝓞 K) K))
    fun _ _ h => Subtype.ext (funext fun p => congrArg Subtype.val (congrFun h p))
theorem measurableSet_Bx₂ : MeasurableSet (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) := by
  have : ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι = ⋂ p, (fun x => x p) ⁻¹' GT.San.D0 K := by
    ext x; simp [ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox, Set.mem_pi]
  rw [this]
  exact MeasurableSet.iInter fun p => (continuous_apply p).measurable GT.San.D0_meas
theorem fdB (μ : Measure (ι → RamanujanSelberg.Ad K)) : IsAddFundamentalDomain (PS K ι) (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) μ := by
  refine IsAddFundamentalDomain.mk' measurableSet_Bx₂.nullMeasurableSet fun x => ?_
  choose c hc using fun p => GT.San.exists_rep (x p)
  refine ⟨⟨fun p => algebraMap K (RamanujanSelberg.Ad K) (c p), fun p _ => ⟨c p, rfl⟩⟩, fun p _ => hc p, ?_⟩
  rintro ⟨y, hy⟩ h
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨c', e'⟩ : ∃ c' : K, algebraMap K (RamanujanSelberg.Ad K) c' = y p := hy p (Set.mem_univ p)
  have h' : algebraMap K (RamanujanSelberg.Ad K) c' + x p ∈ GT.San.D0 K := by
    rw [e']
    exact h p (Set.mem_univ p)
  show y p = _
  rw [← e']
  exact congrArg (algebraMap K (RamanujanSelberg.Ad K)) (GT.San.rep_unique h' (hc p))

theorem main (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hG : ArtinGalois.F3G.IsAdeleClassAddChar Ψ)
    (hnd : ∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0) (f : (ι → RamanujanSelberg.Ad K) → ℂ) (fc : Continuous f)
    (fp : ArtinGalois.GlobalWhittakerIntegral.Per f)
    (h0 : ∀ ξ : ι → K, ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f x * (Ψ (-∑ i, algebraMap K (RamanujanSelberg.Ad K) (ξ i) * x i) : ℂ)) = 0) :
    f = 0 := by
  have h := ps_of Ψ hG hnd
  let ν : Measure (ι → RamanujanSelberg.Ad K) := Measure.pi fun _ : ι => ArtinGalois.GlobalWhittakerIntegral.mA K
  obtain ⟨C0, hC0, hs0⟩ := GT.San.D0_compact (K := K)
  have hC : IsCompact (Set.univ.pi fun _ : ι => C0) := isCompact_univ_pi fun _ => hC0
  have hs : ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι ⊆ Set.univ.pi fun _ : ι => C0 := Set.pi_mono fun _ _ => hs0
  have fin : ν (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) < ⊤ := (measure_mono hs).trans_lt hC.measure_lt_top
  have : IsFiniteMeasure (ν.restrict (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι)) := isFiniteMeasure_restrict.2 fin.ne
  have key := h.complete (κ := ι) (ν.restrict (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι)) (p := id)
    (fun g gc => gc.aestronglyMeasurable) fc (fun q x => fp q x) (fun ξ => by
      have e : (fun u => f (id u) * ch (chi Ψ) ξ (id u)) =
          fun x => f x * (Ψ (-∑ i, algebraMap K (RamanujanSelberg.Ad K) ((-ξ) i) * x i) : ℂ) := funext fun x => by
        simp only [id, ch, chi_apply, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rw [e]; exact h0 (-ξ))
  let g : (ι → RamanujanSelberg.Ad K) → ℝ := fun u => Complex.normSq (f u)
  have gc : Continuous g := Complex.continuous_normSq.comp fc
  have e2 : ∀ u, f (id u) * conj (f (id u)) = ((g u : ℝ) : ℂ) := fun u => Complex.mul_conj _
  simp only [e2] at key
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at key
  have gi : Integrable g (ν.restrict (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι)) :=
    (gc.continuousOn.integrableOn_compact hC).mono_set hs
  have ae := (integral_eq_zero_iff_of_nonneg (fun u => Complex.normSq_nonneg _) gi).1 key
  let U : Set (ι → RamanujanSelberg.Ad K) := {u | g u ≠ 0}
  have Uo : IsOpen U := isOpen_ne_fun gc continuous_const
  have hU : ν (U ∩ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) = 0 := by
    rw [← Measure.restrict_apply Uo.measurableSet]
    exact ae_iff.1 ae
  have hper : ∀ γ : PS K ι, ∀ x, f ((γ : ι → RamanujanSelberg.Ad K) + x) = f x := fun γ x => by
    choose q hq using fun i => γ.2 i (Set.mem_univ i)
    have : (γ : ι → RamanujanSelberg.Ad K) = fun i => algebraMap K (RamanujanSelberg.Ad K) (q i) := funext fun i => (hq i).symm
    rw [this]; exact fp q x
  have inv : ∀ γ : PS K ι, γ +ᵥ U = U := fun γ => Set.ext fun x => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    show g (((-γ : PS K ι) : ι → RamanujanSelberg.Ad K) + x) ≠ 0 ↔ g x ≠ 0
    simp only [g, hper]
  have zero := (fdB ν).measure_zero_of_invariant U inv hU
  funext x0
  by_contra hx0
  have : x0 ∈ U := by simpa [U, g, Complex.normSq_eq_zero] using hx0
  exact (Uo.measure_pos ν ⟨x0, this⟩).ne' zero
end ArtinGaloisProofs.AdelicFourierUniqueness

theorem ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds : ArtinGalois.GlobalWhittakerIntegral.AdelicFourierUniqueness₂ := by
  unfold ArtinGalois.GlobalWhittakerIntegral.AdelicFourierUniqueness₂
  intro K _ _ Ψ hG hnd ι _ f fc fp h0
  exact ArtinGaloisProofs.AdelicFourierUniqueness.main Ψ hG hnd f fc fp h0
