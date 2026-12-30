import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualForm
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

section abs
variable {ι ι' A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
def TT (e : ι' ≃ ι) : (ι → A) ≃+ (ι' → A) where
  toFun x p := -x (e p)
  invFun y p := -y (e.symm p)
  left_inv x := by funext p; simp
  right_inv y := by funext p; simp
  map_add' x y := by funext p; simp [add_comm]
theorem TT_cont (e : ι' ≃ ι) : Continuous (TT (A := A) e) := continuous_pi fun p => (continuous_apply (e p)).neg
theorem TT_conts (e : ι' ≃ ι) : Continuous (TT (A := A) e).symm := continuous_pi fun p => (continuous_apply (e.symm p)).neg

theorem transport [MeasurableSpace (ι → A)] [BorelSpace (ι → A)] [MeasurableSpace (ι' → A)] [BorelSpace (ι' → A)] (e : ι' ≃ ι) (Γ : AddSubgroup A)
    (μ : Measure (ι → A)) [μ.IsAddHaarMeasure] (D : Set (ι → A)) (hD : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : ι => Γ) D μ) :
    (Measure.map (TT (A := A) e) μ).IsAddHaarMeasure ∧ IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : ι' => Γ) (TT (A := A) e '' D) (Measure.map (TT (A := A) e) μ) ∧
    ∀ f : (ι' → A) → ℂ, ∫ x in D, f (TT e x) ∂μ = ∫ y in TT (A := A) e '' D, f y ∂(Measure.map (TT (A := A) e) μ) := by
  have hm : Measurable (TT (A := A) e) := (TT_cont e).measurable
  have hms : Measurable (TT (A := A) e).symm := (TT_conts e).measurable
  refine ⟨AddEquiv.isAddHaarMeasure_map μ (TT e) (TT_cont e) (TT_conts e), ?_, fun f => ?_⟩
  · refine hD.image_of_equiv (TT (A := A) e).toEquiv ?_
      { toFun := fun g => ⟨(TT (A := A) e).symm g.1, fun p _ => by
          have := g.2 (e.symm p) (Set.mem_univ _)
          exact Γ.neg_mem this⟩
        invFun := fun g => ⟨TT (A := A) e g.1, fun p _ => by
          have := g.2 (e p) (Set.mem_univ _)
          exact Γ.neg_mem this⟩
        left_inv := fun g => Subtype.ext (by simp)
        right_inv := fun g => Subtype.ext (by simp) } ?_
    · refine MeasurePreserving.quasiMeasurePreserving ⟨hms, ?_⟩
      show Measure.map (TT (A := A) e).symm (Measure.map (TT (A := A) e) μ) = μ
      rw [Measure.map_map hms hm]
      have : ((TT (A := A) e).symm ∘ (TT (A := A) e)) = id := funext fun x => by simp
      rw [this, Measure.map_id]
    · intro g x
      show TT (A := A) e ((TT (A := A) e).symm g.1 + x) = g.1 + TT (A := A) e x
      rw [map_add, AddEquiv.apply_symm_apply]
  · have emb : MeasurableEmbedding (TT (A := A) e) :=
      (Homeomorph.mk (TT (A := A) e).toEquiv (TT_cont e) (TT_conts e)).measurableEmbedding
    rw [emb.setIntegral_map, Set.preimage_image_eq _ (TT (A := A) e).injective]
end abs

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem ent {R : Type} [CommRing R] {n : ℕ} (y : GL (Fin n) R) (a b : Fin n) : (wl n * transposeInverse₃ y * wl n).val a b = y⁻¹.val (Fin.rev b) (Fin.rev a) := by
  have h1 : ∀ c d : Fin n, (wl n : GL (Fin n) R).val c d = if Fin.rev c = d then 1 else 0 := fun c d => by
    simp [wl, Matrix.one_apply]
  have h2 : ∀ c d : Fin n, (transposeInverse₃ y).val c d = y⁻¹.val d c := fun c d => rfl
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply, h1, h2]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · rw [Finset.sum_eq_single (Fin.rev a)]
    · simp
    · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [if_neg (fun h => hc (by rw [← h, Fin.rev_rev])), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

def eB (n i : ℕ) (hi : i < n) : Blk n (n - i) ≃ Blk n i where
  toFun p := ⟨(Fin.rev p.1.2, Fin.rev p.1.1), by have := p.2; have := p.1.1.isLt; have := p.1.2.isLt; simp only [Fin.val_rev]; omega⟩
  invFun p := ⟨(Fin.rev p.1.2, Fin.rev p.1.1), by have := p.2; have := p.1.1.isLt; have := p.1.2.isLt; simp only [Fin.val_rev]; omega⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem th_uni {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalAddGroup R] (n i : ℕ) (hi : i < n) (x : Blk n i → R) : wl n * transposeInverse₃ (uni x) * wl n = uni (TT (eB n i hi) x) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ent]
  show ((1 : Matrix (Fin n) (Fin n) R) - blk x) (Fin.rev b) (Fin.rev a) = ((1 : Matrix (Fin n) (Fin n) R) + blk (TT (eB n i hi) x)) a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Fin.rev_inj, blk, Matrix.of_apply]
  have e1 : (b = a) ↔ (a = b) := eq_comm
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.val < n - i ∧ n - i ≤ b.val
  · have h' : (Fin.rev b).val < i ∧ i ≤ (Fin.rev a).val := by simp only [Fin.val_rev]; omega
    rw [dif_pos h, dif_pos h']
    simp only [e1, sub_eq_add_neg]
    rfl
  · have h' : ¬ ((Fin.rev b).val < i ∧ i ≤ (Fin.rev a).val) := by simp only [Fin.val_rev]; omega
    rw [dif_neg h, dif_neg h']
    simp only [e1, sub_zero, add_zero]

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → AdelicAnalysis.AdelesLocallyCompact → DualIsCuspForm := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ _ _ _ _ _ _ _ _ k _ _ n φ h
  obtain ⟨h1, hw1, hw2, -, -, -⟩ := hwl (Ad k) n
  obtain ⟨-, -, -, -, -, hm⟩ := hwl k n
  obtain ⟨m1, m2⟩ := hm (Ad k) (algebraMap k (Ad k))
  have th_mul : ∀ g g' : G k n, wl n * transposeInverse₃ (g * g') * wl n = (wl n * transposeInverse₃ g * wl n) * (wl n * transposeInverse₃ g' * wl n) := fun g g' => by
    rw [(h1 g g').1]
    calc wl n * (transposeInverse₃ g * transposeInverse₃ g') * wl n = wl n * transposeInverse₃ g * 1 * transposeInverse₃ g' * wl n := by group
      _ = _ := by rw [← hw2]; group
  have th_th : ∀ g : G k n, wl n * transposeInverse₃ (wl n * transposeInverse₃ g * wl n) * wl n = g := fun g => by
    rw [(h1 _ _).1, (h1 _ _).1, hw1, (h1 g g).2.1]
    calc wl n * (wl n * g * wl n) * wl n = (wl n * wl n) * g * (wl n * wl n) := by group
      _ = g := by rw [hw2]; group
  have ct : Continuous fun g : G k n => transposeInverse₃ g := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (Ad k))).matrix_transpose
    · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad k))).matrix_transpose
  refine ⟨h.cont.comp ((continuous_const.mul ct).mul continuous_const), fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show φ _ = φ _
    rw [th_mul, ← m2, ← m1, ← map_mul, ← map_mul, h.inv]
  · obtain ⟨c, hc⟩ := h.cen z⁻¹
    refine ⟨c, fun g => ?_⟩
    show φ _ = c * φ _
    have e : wl n * transposeInverse₃ (blockScalarDiagonal n z : G k n) * wl n = blockScalarDiagonal n z⁻¹ := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      rw [ent]
      show (Matrix.diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : (Ad k)ˣ) : Ad k) else 1) (Fin.rev b) (Fin.rev a) = (Matrix.diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : (Ad k)ˣ) : Ad k) else 1) a b
      simp only [Matrix.diagonal_apply, Fin.rev_inj, Fin.is_lt, if_true]
      by_cases hab : a = b
      · simp [hab]
      · rw [if_neg hab, if_neg (fun h => hab h.symm)]
    rw [th_mul, e, hc]
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => hC _⟩
  · intro i h0 hi μ _ D hD g
    haveI : BorelSpace (Blk n i → Ad k) := ⟨rfl⟩
    haveI : BorelSpace (Blk n (n - i) → Ad k) := ⟨rfl⟩
    obtain ⟨t1, t2, t3⟩ := transport (eB n i hi) (AdeleRing.principalSubgroup (𝓞 k) k) μ D hD
    have e : ∀ x : Blk n i → Ad k, dl φ (uni x * g) = φ (uni (TT (eB n i hi) x) * (wl n * transposeInverse₃ g * wl n)) := fun x => by
      show φ _ = _
      rw [th_mul, th_uni n i hi x]
    simp only [e]
    rw [t3 fun y => φ (uni y * (wl n * transposeInverse₃ g * wl n))]
    exact h.cusp (n - i) (by omega) (by omega) _ _ t2 _
  · intro h0
    apply h.ne
    funext g
    have := congrFun h0 (wl n * transposeInverse₃ g * wl n)
    simp only [dl, th_th] at this
    exact this

end GeneralLinearForms.Proofs₂.IwahoriDualForm
