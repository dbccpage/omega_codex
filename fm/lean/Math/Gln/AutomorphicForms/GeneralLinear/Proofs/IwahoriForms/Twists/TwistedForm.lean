import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTwistedForm
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

open Matrix GeneralLinearForms.RankinSelbergDefinitions

section tw
variable {A : Type} [CommRing A] {n : ℕ}
theorem det_uni {i : ℕ} (x : Blk n i → A) : Matrix.GeneralLinearGroup.det (uni x) = 1 := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  rw [Matrix.det_of_upperTriangular]
  · apply Finset.prod_eq_one
    intro a _
    have h1 : ¬ (a.val < i ∧ i ≤ a.val) := by omega
    simp [uni, blk, h1]
  · intro a b hab
    have hab' : b.val < a.val := hab
    have h1 : ¬ (a.val < i ∧ i ≤ b.val) := by omega
    have h2 : a ≠ b := fun h => by subst h; omega
    simp [uni, blk, h1, Matrix.one_apply_ne h2]

theorem det_partialDiagonal₂ {i : ℕ} (hi : i ≤ n) (t : Aˣ) :
    Matrix.GeneralLinearGroup.det (blockScalarDiagonal i t : GL (Fin n) A) = t ^ i := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
  show (Matrix.diagonal fun a : Fin n => if a.val < i then (t : A) else 1).det = _
  rw [Matrix.det_diagonal, Fin.prod_univ_eq_prod_range (fun m => if m < i then (t : A) else 1) n,
    ← Finset.prod_range_mul_prod_Ico _ hi,
    Finset.prod_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm)), Finset.prod_const,
    Finset.card_range,
    Finset.prod_congr rfl (fun m hm => if_neg (by simp at hm; omega)), Finset.prod_const_one, mul_one]

end tw

theorem valued_det_le_one_of_mem_maximalCompact {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := hx
  have : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x₀).val.det = (v.adicCompletionIntegers k).subtype x₀.val.det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact x₀.val.det.2
theorem valued_det_eq_one_of_mem_maximalCompact₂ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det = 1 := by
  have h1 := valued_det_le_one_of_mem_maximalCompact v x hx
  have h2 := valued_det_le_one_of_mem_maximalCompact v x⁻¹ ((KO v n).inv_mem hx)
  have h3 : Valued.v x.val.det * Valued.v x⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v x.val.det * Valued.v x⁻¹.val.det := h3.symm
    _ ≤ Valued.v x.val.det * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem esymm_map_mul_const (a : Multiset ℂ) (e : ℂ) (i : ℕ) : (a.map (· * e)).esymm i = e ^ i * a.esymm i := by
  have := Multiset.pow_smul_esymm e i a
  simp only [smul_eq_mul] at this
  rw [this]
  congr 2
  funext x; ring

theorem det_finiteEmbedding_eq_det_finiteEmbedding_det {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (hcmp : ∀ n, AdelicAnalysis.AdelicGLComponentProperties k n) (u : Pl k) {n : ℕ} (x : GL (Fin n) (u.adicCompletion k)) :
    GeneralLinearGroup.det (finitePlaceEmbedding u x : G k n) = GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 (GeneralLinearGroup.det x)) : G k 1) := by
  have pd : ∀ (m : ℕ) (y : G k m) (w : Pl k), pv w (GeneralLinearGroup.det y).val = (gv w y).val.det := fun m y w => by
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl
  have pi' : ∀ (m : ℕ) (y : G k m), pinf (GeneralLinearGroup.det y).val = (glInfiniteComponent y).val.det := fun m y => by
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl
  refine Units.ext (B.ext _ _ ?_ fun w => ?_)
  · rw [pi', pi', ((hcmp n).jF u x).1, ((hcmp 1).jF u _).1]; simp
  · rw [pd, pd]
    by_cases hw : w = u
    · subst hw
      rw [((hcmp n).jF w x).2.1, ((hcmp 1).jF w _).2.1, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, det_partialDiagonal₂ le_rfl, pow_one]
    · rw [((hcmp n).jF u x).2.2 w hw, ((hcmp 1).jF u _).2.2 w hw]; simp

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → TwistIsCuspForm := by
  intro _ _ _ hbas hcmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ n φ θ hθ
  have B := hbas k
  have n0 : ∀ z, θ z ≠ 0 := fun z h => by
    have := hθ.abs z; rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨fun h => ⟨h.cont.mul (hθ.cont.comp GeneralLinearGroup.continuous_det), fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩, fun u a e hS he => ?_⟩
  · show φ _ * θ _ = φ g * θ _
    rw [h.inv, map_mul, map_mul, GeneralLinearGroup.map_det]
    have := hθ.triv (GeneralLinearGroup.det γ)
    rw [show θ (Units.map (algebraMap k (Ad k) : k →* Ad k) (GeneralLinearGroup.det γ)) = 1 from this, one_mul]
  · obtain ⟨c, hc⟩ := h.cen z
    refine ⟨c * θ (GeneralLinearGroup.det (blockScalarDiagonal n z : G k n)), fun g => ?_⟩
    show φ _ * θ _ = _ * (φ g * θ _)
    rw [hc, map_mul, map_mul]; ring
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => by rw [norm_mul, hθ.abs, mul_one]; exact hC g⟩
  · intro i h0 h1 μ _ D hD g
    have e1 : ∀ x : Blk n i → Ad k, φ (uni x * g) * θ (GeneralLinearGroup.det (uni x * g)) = φ (uni x * g) * θ (GeneralLinearGroup.det g) := fun x => by
      rw [map_mul, det_uni, one_mul]
    simp only [e1]
    rw [integral_mul_const, h.cusp i h0 h1 μ D hD g, zero_mul]
  · intro h0
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h.ne
    exact (mul_ne_zero hg (n0 _)) (congrFun h0 g)
  · obtain ⟨hc, hK, hT⟩ := hS
    have mK : ∀ κ ∈ KO u n, θ (GeneralLinearGroup.det (finitePlaceEmbedding u κ : G k n)) = 1 := fun κ hκ => by
      rw [det_finiteEmbedding_eq_det_finiteEmbedding_det B (hcmp k) u κ]
      have := he (GeneralLinearGroup.det κ) 0 (by rw [GeneralLinearGroup.val_det_apply, valued_det_eq_one_of_mem_maximalCompact₂ u κ hκ]; simp)
      simpa using this
    refine ⟨by rw [Multiset.card_map, hc], fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show φ _ * θ _ = φ g * θ _
      rw [hK κ hκ, map_mul, map_mul, mK κ hκ, mul_one]
    · unfold hecke
      have hterm : ∀ h ∈ MulAction.orbit (KO u n) ((blockScalarDiagonal i ϖ : GL (Fin n) (u.adicCompletion k)) : _ ⧸ KO u n),
          φ (g * finitePlaceEmbedding u h.out) * θ (GeneralLinearGroup.det (g * finitePlaceEmbedding u h.out)) = (θ (GeneralLinearGroup.det g) * e ^ i) * φ (g * finitePlaceEmbedding u h.out) := by
        rintro _ ⟨κ, rfl⟩
        obtain ⟨κ', hκ'⟩ := QuotientGroup.mk_out_eq_mul (KO u n) ((κ : GL (Fin n) (u.adicCompletion k)) * blockScalarDiagonal i ϖ)
        have ho : (κ • ((blockScalarDiagonal i ϖ : GL (Fin n) (u.adicCompletion k)) : _ ⧸ KO u n)).out = (κ : GL (Fin n) (u.adicCompletion k)) * blockScalarDiagonal i ϖ * (κ' : GL (Fin n) (u.adicCompletion k)) := hκ'
        have hd : θ (GeneralLinearGroup.det (finitePlaceEmbedding u ((κ : GL (Fin n) (u.adicCompletion k)) * blockScalarDiagonal i ϖ * (κ' : GL (Fin n) (u.adicCompletion k))) : G k n)) = e ^ i := by
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, mK κ κ.2, mK κ' κ'.2, one_mul, mul_one, det_finiteEmbedding_eq_det_finiteEmbedding_det B (hcmp k) u (blockScalarDiagonal i ϖ), det_partialDiagonal₂ hi]
          have := he (ϖ ^ i) i (by
            rw [Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]; simp)
          simpa using this
        rw [ho, map_mul GeneralLinearGroup.det g, map_mul θ, hd]; ring
      rw [finsum_mem_congr rfl hterm, ← mul_finsum_mem]
      have := hT ϖ hϖ i hi g
      unfold hecke at this
      rw [this, esymm_map_mul_const]
      show _ = _ * _ * (φ g * θ _)
      ring

end GeneralLinearForms.Proofs₂.IwahoriTwistedForm
