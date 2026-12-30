import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.LatticeKernelExpansion
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.SpectralExpansion
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.UniformBounds
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.AdjointOperators
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicRepresentationsGL (Cusp Cen scA aI rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open SimpleTraceFormula (SmI Gam AdelicUnipotentRadicals Triv IsLocallyConstantCompactSupport₂ adj AutomorphicKernel)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting)
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TwoVariableKernelExpansion
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fac {μ : Measure (G K n)} {ν : Measure (ArchimedeanGL₃ K n)} (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) {A B : GF K n → ℂ}
    {U : Subgroup (GF K n)} (oU : IsOpen (U : Set (GF K n))) (cU : IsCompact (U : Set (GF K n))) (hB : DedekindConjecture.convolutionStatement_holds.Ac U B B)
    (hr : ∀ u ∈ U, ∀ g, A (g * u) = B u * A g) (ha : adj B = B) (lA : IsLocallyConstantCompactSupport₂ A) (υ α β : ArchimedeanGL₃ K n → ℂ) :
    ∃ A', IsLocallyConstantCompactSupport₂ A' ∧ SimpleTraceFormula.cv μ (SimpleTraceFormula.cv μ (tf υ A') (tf α B)) (adj (SimpleTraceFormula.cv μ (tf υ B) (tf β B))) = tf (hI ν υ α β) A := by
  have sf := SimpleTraceFormula.soft K n
  letI mF : MeasurableSpace (GF K n) := borel _
  haveI : SimpleTraceFormula.LG (GF K n) := sf.lgF
  haveI : SimpleTraceFormula.LG (ArchimedeanGL₃ K n) := sf.lgI
  let ρ : Measure (GF K n) := Measure.haar
  obtain ⟨c0, hc0, hc⟩ := DedekindConjecture.convolutionStatement_holds.haar_prod μ ν ρ
  have hpos : 0 < ρ.real (U : Set (GF K n)) :=
    ENNReal.toReal_pos (oU.measure_pos ρ ⟨1, one_mem _⟩).ne' cU.measure_lt_top.ne
  have k0 : ((c0 * ρ.real (U : Set (GF K n)) : ℝ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (mul_pos hc0 hpos).ne')
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = ((c0 * ρ.real (U : Set (GF K n)) : ℝ) : ℂ) ^ 3 := ⟨_, rfl⟩
  have h4 := cv4 (A := fun g => k⁻¹ * A g) hc oU.measurableSet hB (fun u hu g => by rw [hr u hu, mul_left_comm]) ha α β υ
  rw [← hk] at k0 h4
  have h5 : (fun x => k * DedekindConjecture.convolutionStatement_holds.pureTensor₂ (hI ν υ α β) (fun g => k⁻¹ * A g) x) = tf (hI ν υ α β) A := funext fun x => by
    simp only [DedekindConjecture.convolutionStatement_holds.pureTensor₂, tf]
    rw [mul_left_comm, mul_inv_cancel_left₀ k0]
  exact ⟨fun g => k⁻¹ * A g, ⟨(IsLocallyConstant.const _).mul lA.1, lA.2.mul_left⟩, h4.trans h5⟩
theorem integral_kernel_centre_unfolding (hn : 0 < n) {c : ℝ} (hc : 0 < c) {h : G K n → ℂ} (hh : DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ h) (x y : G K n) :
    ∫ r in (0 : ℝ)..c, AutomorphicKernel (Gam K n c) h (scA (aI (-r)) * x) y = Kf h x y := by
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have : NeZero n := ⟨hn.ne'⟩
  let f : GL (Fin n) K × ℤ → Gam K n c := fun p => ⟨_, SimpleTraceFormula.CuspidalSpectrum.gam_of p.1 p.2⟩
  have bf : Function.Bijective f := ⟨fun p q e => ((S.mem hn c hc _).1 (f p).2).unique
      (by rw [SimpleTraceFormula.CuspidalSpectrum.a_pow]) (by rw [SimpleTraceFormula.CuspidalSpectrum.a_pow, e]), fun g =>
    let ⟨γ, k, e⟩ := SimpleTraceFormula.CuspidalSpectrum.of_gam S hc g.2; ⟨(γ, k), Subtype.ext e.symm⟩⟩
  exact integral_lattice_kernel_unfolding (S.disc hn c hc) hh (a := fun r => scA (aI r)) (AutomorphicRepresentationsGL.continuous_adelicScalar.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele)
    (fun r s => by rw [AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]) (by rw [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]) (fun r g => AutomorphicRepresentationsGL.adelicScalar_comm _ g) hc
    (rationalToAdelicGL₄ K _) (.ofBijective f bf) (fun p => rfl) x y
end TwoVariableKernelExpansion
open TwoVariableKernelExpansion in
theorem kex : KernelSpectralExpansionStatement := by
  intro K _ _ n _ c μ D ν υ α β A v t s hν hυ hα hβ lA hA
  obtain ⟨U, B, oU, cU, aB, hr, jB, lB, hB, cB⟩ := ex_B t lA hA
  obtain ⟨A', lA', e⟩ := fac s.2.2.1 hν oU cU aB hr jB lA υ α β
  obtain ⟨C, hC⟩ := DedekindConjecture.LatticeSpectralExpansion.bd DedekindConjecture.smB s hα lB
  obtain ⟨C', hC'⟩ := DedekindConjecture.LatticeSpectralExpansion.bd DedekindConjecture.smB s hβ lB
  obtain ⟨U₁, o₁, h₁⟩ := DedekindConjecture.smB K n c μ D υ A' s hυ lA'
  obtain ⟨U₂, o₂, h₂⟩ := DedekindConjecture.smB K n c μ D υ B s hυ lB
  obtain ⟨hn, hc, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  have hσ := fun p : {π : Cusp K (Fin n) // Triv c π} => ((b1 _).2 ⟨p.1, rfl, p.2⟩).1
  have c1 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hυ lA'
  have c2 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hυ lB
  have c3 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hα lB
  have c4 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hβ lB
  have ch : DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ (tf (hI ν υ α β) A) := e ▸ (c1.cv c3).cv (cc_adj (c2.cv c4))
  obtain ⟨ι, cι, p, φ, ψ, r1, r2, r3, r4, r5⟩ := main hD (S.disc hn c hc) ((S.fd hn c hc μ hμ).2 D hD) S.closed
    (fun p : {π : Cusp K (Fin n) // Triv c π} => p.1.1) hσ
    (fun Z => ⟨fun hZ => let ⟨π, t, e⟩ := (b3 Z).1 hZ; ⟨⟨π, t⟩, e⟩, fun ⟨π, e⟩ => (b3 Z).2 ⟨π.1, π.2, e⟩⟩)
    (fun p q h => Subtype.ext (b4 _ _ p.2 q.2 h)) b5 b6 c1 c2 c3 c4 (cB β hβ) hC hC'
  rw [e] at r4 r5
  have mφ := fun i => (hσ _).1 (r1 i).1
  have mψ := fun i => (hσ _).1 (r1 i).2.1
  refine ⟨{i // Cen (p i).1.1 0}, fun i => (p i.1).1, fun i => RightConvolution₄ μ (tf υ A') (φ i.1), fun i => RightConvolution₄ μ (tf υ B) (ψ i.1),
    ⟨inferInstance, ⟨U₁ ⊓ U₂, o₁.inter o₂, fun i => ?_⟩, fun m => ?_, fun x y => ?_⟩,
    fun i => ⟨i.2, b2 _ (p i.1).2, ⟨_, _, _, hυ, lA', (r1 _).1, rfl⟩, ⟨_, _, _, hυ, lB, (r1 _).2.1, rfl⟩, ?_⟩,
    fun σ h0 x => ?_⟩
  · obtain ⟨_, -, a⟩ := h₁ 0
    obtain ⟨_, -, b⟩ := h₂ 0
    exact ⟨(a _ (mφ _)).1, (b _ (mψ _)).1, fun u hu => (a _ (mφ _)).2.1 u hu.1, fun u hu => (b _ (mψ _)).2.1 u hu.2⟩
  · obtain ⟨Ca, -, a⟩ := h₁ m
    obtain ⟨Cb, -, b⟩ := h₂ m
    refine ⟨_, _, fun i => ⟨(a _ (mφ _)).2.2, (b _ (mψ _)).2.2⟩, ?_, ?_⟩ <;> simp only [mul_pow]
    · exact (r2.mul_left _).subtype _
    · exact (r3.mul_left _).subtype _
  · have : ∀ i, ∃ s : ℂ, Cen (p i).1.1 s ∧ Complex.exp (s * c) = 1 ∧ (Cen (p i).1.1 0 → s = 0) := fun i => by
      by_cases h : Cen (p i).1.1 0
      · exact ⟨0, h, by simp, fun _ => rfl⟩
      · obtain ⟨s, a, b⟩ := (p i).2
        exact ⟨s, a, b, fun h' => absurd h' h⟩
    choose s s1 s2 s3 using this
    have := avg (s := s) (x := fun i => RightConvolution₄ μ (tf υ A') (φ i) x * conj (RightConvolution₄ μ (tf υ B) (ψ i) y)) hc
      (fun i => SimpleTraceFormula.CuspidalSpectrum.re0 hc (s2 i)) s2 (k := fun r => AutomorphicKernel (Gam K n c) (tf (hI ν υ α β) A) (scA (aI (-r)) * x) y) fun r => by
      refine (congrArg (HasSum · _) (funext fun i => ?_)).mp (r4 (scA (aI (-r)) * x) y)
      simp only [mul_assoc (scA _), s1 i _ (r1 i).1, RightConvolution₄]
      rw [← mul_assoc, ← integral_const_mul]
      simp only [mul_left_comm (tf υ A' _)]
    rw [integral_kernel_centre_unfolding hn hc ch] at this
    refine (congrArg (HasSum · _) (funext fun i => ?_)).mp
      ((hasSum_subtype_iff_of_support_subset (s := {i | Cen (p i).1.1 0}) fun i hi => ?_).2 this)
    · exact if_pos (s3 _ i.2)
    · by_contra h
      exact hi (if_neg fun z : s i = 0 => h (by have := s1 i; rwa [z] at this))
  · obtain ⟨f, hf, ne⟩ := (r1 i.1).2.2
    have : μ.IsInvInvariant := SimpleTraceFormula.IsTwoSidedHaarMeasure.toIsInvInvariant
    obtain ⟨w, m, w0, hw⟩ := DedekindConjecture.typ.ex_psi hD (hσ _) c3.1 c3.2 hf ne
    refine DedekindConjecture.typ.supercuspidal_loc_of_simple_type_vector S hn hc μ hD _ (p i.1).2 v t m w0 fun j hj => ?_
    rw [hw (finitePlaceEmbeddingGL v j) (conj (t.χ j)) fun x => ?_, Complex.conj_conj]
    show α (x.1 * 1) * B (x.2 * (finitePlaceEmbeddingGL v j).2) = _
    rw [mul_one, hB j hj]; simp only [tf]; ring
  · exact r5 ⟨σ, 0, h0, by simp⟩ {i : {i // Cen (p i).1.1 0} // (p i.1).1 = σ} (fun i => i.1.1)
      (Subtype.val_injective.comp Subtype.val_injective)
      (fun i => ⟨fun ⟨j, e⟩ => Subtype.ext (by rw [← e]; exact j.2), fun e => by
        have e' : (p i).1 = σ := congrArg Subtype.val e
        exact ⟨⟨⟨i, e' ▸ h0⟩, e'⟩, rfl⟩⟩) x
end CyclicBaseChange.E.S
