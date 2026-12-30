import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.InvariantCutoff
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
section
open scoped NumberField Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section Q
def frob {m : Type} [Fintype m] (B : Matrix m m ℂ) : ℝ := ∑ p, ∑ q, Complex.normSq (B p q)
theorem frobeniusNormSq_eq_trace {m : Type} [Fintype m] (B : Matrix m m ℂ) : (frob B : ℂ) = (Bᴴ * B).trace := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl
theorem frobeniusNormSq_unitary_conj {m : Type} [Fintype m] [DecidableEq m] (B k : Matrix m m ℂ) (h : kᴴ * k = 1) : frob (k * B * kᴴ) = frob B := by
  have h' : k * kᴴ = 1 := mul_eq_one_comm.1 h
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace, frobeniusNormSq_eq_trace]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (k * (Bᴴ * kᴴ) * (k * B * kᴴ)).trace = (k * (Bᴴ * (kᴴ * k) * B) * kᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (kᴴ * (k * (Bᴴ * B))).trace := by rw [h, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
theorem normSq_smooth : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
  simp only [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
end Q
section two
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
abbrev ArchMatrixAlgebraTwo (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : Type := AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ
def frobeniusDistSqOne (X : ArchMatrixAlgebraTwo E) : ℝ := ∑ i, frob (X i - 1)
theorem contDiff_matrixEntry (i : AutomorphicRepresentationsGL.CP E) (p q : Fin (1 + 1)) : ContDiff ℝ ∞ fun X : ArchMatrixAlgebraTwo E => X i p q :=
  (LinearMap.toContinuousLinearMap ({ toFun := fun X => X i p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ArchMatrixAlgebraTwo E →ₗ[ℝ] ℂ)).contDiff
theorem contDiff_frobeniusDistSqOne : ContDiff ℝ ∞ (frobeniusDistSqOne (E := E)) := by
  unfold frobeniusDistSqOne frob
  refine ContDiff.sum fun i _ => ContDiff.sum fun p _ => ContDiff.sum fun q _ => normSq_smooth.comp ?_
  simp only [Matrix.sub_apply]
  exact (contDiff_matrixEntry i p q).sub contDiff_const
theorem frobeniusDistSqOne_nonneg (X : ArchMatrixAlgebraTwo E) : 0 ≤ frobeniusDistSqOne X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
theorem normSq_le_frobeniusDistSqOne (X : ArchMatrixAlgebraTwo E) (i p q) : Complex.normSq ((X i - 1) p q) ≤ frobeniusDistSqOne X := by
  have h1 : Complex.normSq ((X i - 1) p q) ≤ ∑ q, Complex.normSq ((X i - 1) p q) :=
    Finset.single_le_sum (f := fun q => Complex.normSq ((X i - 1) p q)) (fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ q)
  have h2 : ∑ q, Complex.normSq ((X i - 1) p q) ≤ frob (X i - 1) :=
    Finset.single_le_sum (f := fun p => ∑ q, Complex.normSq ((X i - 1) p q))
      (fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
  have h3 : frob (X i - 1) ≤ frobeniusDistSqOne X :=
    Finset.single_le_sum (f := fun i => frob (X i - 1))
      (fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  linarith
theorem frobeniusDistSqOne_one : frobeniusDistSqOne (1 : ArchMatrixAlgebraTwo E) = 0 := by
  simp [frobeniusDistSqOne, frob]
theorem frobeniusDistSqOne_conj (u : GLTwoHarmonicDatum E) {k : GiTwo E} (hk : k ∈ u.S.K) (x : GiTwo E) : frobeniusDistSqOne (u.S.r (k * x * k⁻¹)) = frobeniusDistSqOne (u.S.r x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (u.K k).1 hk i
  have e : ((k⁻¹ i : GL (Fin (1 + 1)) ℂ)).val = (k i).valᴴ := by
    have : ((k i)⁻¹ : GL (Fin (1 + 1)) ℂ).val = (k i).valᴴ := Units.inv_eq_of_mul_eq_one_left h
    exact this
  have h' : (k i).val * (k i).valᴴ = 1 := mul_eq_one_comm.1 h
  rw [u.r, u.r]
  show frob (((k i) * (x i) * (k⁻¹ i) : GL (Fin (1 + 1)) ℂ).val - 1) = _
  rw [Units.val_mul, Units.val_mul, e, ← frobeniusNormSq_unitary_conj ((x i).val - 1) (k i).val h]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h']
theorem small (u : GLTwoHarmonicDatum E) {U : Set (GiTwo E)} (hU : U ∈ 𝓝 (1 : GiTwo E)) : ∃ ε > 0, ∀ x, frobeniusDistSqOne (u.S.r x) < ε → x ∈ U := by
  rw [u.S.toLG.emb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, hs⟩ := hU
  let l : ArchMatrixAlgebraTwo E ≃ₗ[ℝ] (AutomorphicRepresentationsGL.CP E → Fin (1 + 1) → Fin (1 + 1) → ℂ) :=
    { toFun := fun X i p q => X i p q, invFun := fun b i => Matrix.of (b i), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let L := l.toContinuousLinearEquiv
  have hV : L.symm ⁻¹' t ∈ 𝓝 (L (u.S.toLG.r 1)) := L.symm.continuous.continuousAt.preimage_mem_nhds (by
    rw [L.symm_apply_apply]; exact ht)
  obtain ⟨δ, δp, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ ^ 2, by positivity, fun x hx => hs ?_⟩
  have : L (u.S.toLG.r x) ∈ Metric.ball (L (u.S.toLG.r 1)) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff δp]
    intro i
    rw [dist_pi_lt_iff δp]
    intro p
    rw [dist_pi_lt_iff δp]
    intro q
    have e := (normSq_le_frobeniusDistSqOne (u.S.r x) i p q).trans_lt hx
    rw [Complex.normSq_eq_norm_sq] at e
    have e2 := lt_of_pow_lt_pow_left₀ 2 δp.le e
    rw [dist_eq_norm]
    have e3 : (L (u.S.toLG.r x) i p q - L (u.S.toLG.r 1) i p q) = ((u.S.r x i) - 1) p q := by
      rw [map_one]; rfl
    rw [e3]; exact e2
  have h2 := hb this
  rw [Set.mem_preimage, L.symm_apply_apply] at h2
  exact h2
end two
section Qx
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem bump_two (u : GLTwoHarmonicDatum E) : CodifferentialOrthogonal.Bump u.S u.d.g.μG := fun U hU => by
  have := u.d.g.hG
  obtain ⟨C, cstC', hC⟩ := exists_compact_mem_nhds (1 : GiTwo E)
  obtain ⟨ε, εp, hε⟩ := small u (inter_mem hU hC)
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (1 - t / ε) with hρ
  have ρc : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const ε))
  have ρ0 : ∀ t, ε ≤ t → ρ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ t / ε := (one_le_div εp).2 ht
    linarith)
  have ρ1 : ρ 0 = 1 := by simp [hρ, Real.smoothTransition.one]
  set a₀ : GiTwo E → ℝ := fun x => ρ (frobeniusDistSqOne (u.S.r x)) with ha₀
  have sm : IsLocallySmoothRestriction u.S.toLG a₀ := (smooth_r₂ (L := u.S.toLG)).comp (ρc.comp contDiff_frobeniusDistSqOne)
  have sup : ∀ x, a₀ x ≠ 0 → x ∈ U ∩ C := fun x hx => hε x (lt_of_not_ge fun h => hx (ρ0 _ h))
  have cs : HasCompactSupport a₀ := HasCompactSupport.intro cstC' fun x hx => by
    by_contra h
    exact hx (sup x h).2
  have nn : ∀ x, 0 ≤ a₀ x := fun x => Real.smoothTransition.nonneg _
  have one : a₀ 1 = 1 := by
    simp only [ha₀, map_one]
    rw [show (1 : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) = (1 : ArchMatrixAlgebraTwo E) from rfl, frobeniusDistSqOne_one, ρ1]
  have pos : 0 < ∫ x, a₀ x ∂u.d.g.μG :=
    sm.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero cs nn (x := 1) (by rw [one]; exact one_ne_zero)
  refine ⟨fun x => (∫ x, a₀ x ∂u.d.g.μG)⁻¹ * a₀ x, (smooth_const_lieGroup _).mul sm, cs.mul_left, fun x => mul_nonneg (inv_nonneg.2 pos.le) (nn x),
    by rw [integral_const_mul, inv_mul_cancel₀ pos.ne'], fun x hx => (sup x (right_ne_zero_of_mul hx)).1, fun k hk x => ?_⟩
  simp only [ha₀, frobeniusDistSqOne_conj u hk]
end Qx
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section P1
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
def l2HeckeMonoidHom : Gf →* Module.End ℂ (QuotientL2Space g) where
  toFun s := (rightTranslateL2 g (g.j2 s)).toLinearMap
  map_one' := by
    ext x
    simp only [map_one]
    exact r0_one g x
  map_mul' a b := by
    ext x
    simp only [map_mul]
    exact r0_mul g _ _ x
def l2HeckeAlgebraHom : MonoidAlgebra ℂ Gf →ₐ[ℂ] Module.End ℂ (QuotientL2Space g) := MonoidAlgebra.lift ℂ _ Gf l2HeckeMonoidHom
theorem hl0_single (s : Gf) (a : ℂ) (x : QuotientL2Space g) : l2HeckeAlgebraHom (MonoidAlgebra.single s a) x = a • rightTranslateL2 g (g.j2 s) x := by
  simp [l2HeckeAlgebraHom, MonoidAlgebra.lift_single]
  rfl
theorem cochainHeckeAlgebraHom_apply (t : MonoidAlgebra ℂ Gf) (X : L2CochainSpace ι g) (P : Finset ι) : cochainHeckeAlgebraHom t X P = l2HeckeAlgebraHom t (X P) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, PiLp.add_apply, ha, hb]
  | single s a =>
    rw [cochainHeckeAlgebraHom_single, hl0_single]
    simp only [LinearMap.smul_apply, matL_apply₂, PiLp.smul_apply, mOp_one]
theorem l2HeckeAlgebraHom_smoothingOp {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (t : MonoidAlgebra ℂ Gf) (W : QuotientL2Space g) :
    l2HeckeAlgebraHom t (smoothingOp g a W) = smoothingOp g a (l2HeckeAlgebraHom t W) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [smoothingOp]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smoothingOp_add ha ca]
  | single s c => rw [hl0_single, hl0_single, smoothingOp_smul, rightTranslateL2_j2_smoothingOp ha ca]
theorem hl0_rep (φ : C2S g.Γ g.μ g.D ∅) (t : MonoidAlgebra ℂ Gf) :
    ∃ φ' : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ' = l2HeckeAlgebraHom t (jH (hSig0 g) φ) ∧
      ∀ x : G × Gf, φ'.1 (g.e.symm x) = ArithmeticGroupCohomology.transl ℂ t (fun y => φ.1 (g.e.symm (x.1, y))) x.2 := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, fun x => by simp⟩
  | add a b ha hb =>
    obtain ⟨p, p1, p2⟩ := ha
    obtain ⟨q, q1, q2⟩ := hb
    refine ⟨p + q, by rw [map_add, p1, q1]; simp, fun x => ?_⟩
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, ← p2, ← q2]
    rfl
  | single s c =>
    refine ⟨c • rtL (hSig0 g) (g.j2 s) φ, ?_, fun x => ?_⟩
    · rw [hl0_single, map_smul, π0_j (hSig0 g) g.hD]
    · rw [ArithmeticGroupCohomology.transl_single]
      show c * φ.1 (g.e.symm x * g.j2 s) = c • φ.1 (g.e.symm (x.1, x.2 * s))
      rw [show g.e.symm x * g.j2 s = g.e.symm (x.1, x.2 * s) from by
        apply g.e.injective
        rw [map_mul, e_j2', g.e.apply_symm_apply, g.e.apply_symm_apply]
        exact Prod.ext (by simp) rfl]
      rfl
theorem cusp_gen (hB : Bump S g.μG) {K₀ : Subgroup Gf} {s : ℝ} {t₀ t₁ : MonoidAlgebra ℂ Gf}
    (hCu : ∀ f : G × Gf → ℂ, (fun x => f (g.e x)) ∈ SymplecticTransfer.C2 g.Γ ∅ g.μ g.D → (∀ y ∈ K₀, ∀ x : G × Gf, f (x.1, x.2 * y) = f x) →
      (∀ x : G × Gf, ArithmeticGroupCohomology.transl ℂ t₁ (fun y => f (x.1, y)) x.2 = s * f x) → SymplecticTransfer.Cuspidal g.Γ g.𝒩 fun x => f (g.e x))
    (hI : ∀ F : Gf → ℂ, (∀ y ∈ K₀, ∀ x, F (x * y) = F x) → ArithmeticGroupCohomology.transl ℂ t₀ F = ArithmeticGroupCohomology.transl ℂ t₁ F)
    {J₁ : Subgroup Gf} (J₁o : IsOpen (J₁ : Set Gf)) (J₁c : IsCompact (J₁ : Set Gf))
    (J₁le : J₁ ≤ K₀) {W : QuotientL2Space g} (hW : ∀ y ∈ K₀, rightTranslateL2 g (g.j2 y) W = W) (he : l2HeckeAlgebraHom t₀ W = (s : ℂ) • W) :
    W ∈ Set.range (incl g) := by
  refine mem_of_isClosed_of_smoothingOp_mem hB (incl_closed g) fun a ac ca => ?_
  have cc := continuous_ofReal_comp ac
  have cs := hasCompactSupport_ofReal_comp ca
  obtain ⟨φ, hφ⟩ := exists_continuous_eq_smoothingOp cc cs J₁o J₁c fun k hk => hW k (J₁le hk)
  set f : G × Gf → ℂ := fun x => φ.1 (g.e.symm x) with hf
  have ef : (fun x => f (g.e x)) = φ.1 := funext fun x => by simp [hf]
  have h1 : (fun x => f (g.e x)) ∈ SymplecticTransfer.C2 g.Γ ∅ g.μ g.D := by
    rw [ef]; exact φ.2
  have fix : ∀ y ∈ K₀, rtL (hSig0 g) (g.j2 y) φ = φ := fun y hy => by
    apply hilbertEmbedding_injective (hSig0 g) g.hD
    rw [← π0_j (hSig0 g) g.hD, hφ]
    show rightTranslateL2 g _ (smoothingOp g _ W) = _
    rw [rightTranslateL2_j2_smoothingOp cc cs, hW y hy]
  have es : ∀ (x : G × Gf) y, g.e.symm (x.1, x.2 * y) = g.e.symm x * g.j2 y := fun x y => by
    apply g.e.injective
    rw [map_mul, e_j2', g.e.apply_symm_apply, g.e.apply_symm_apply]
    exact Prod.ext (by simp) rfl
  have h2 : ∀ y ∈ K₀, ∀ x : G × Gf, f (x.1, x.2 * y) = f x := fun y hy x => by
    have := congrFun (congrArg Subtype.val (fix y hy)) (g.e.symm x)
    simp only [hf, es]
    exact this
  have h3 : ∀ x : G × Gf, ArithmeticGroupCohomology.transl ℂ t₁ (fun y => f (x.1, y)) x.2 = s * f x := fun x => by
    obtain ⟨φ', p1, p2⟩ := hl0_rep φ t₀
    have q : φ' = (s : ℂ) • φ := by
      apply hilbertEmbedding_injective (hSig0 g) g.hD
      rw [p1, hφ, l2HeckeAlgebraHom_smoothingOp cc cs, he, smoothingOp_smul, map_smul, hφ]
    have r := p2 x
    rw [q] at r
    rw [← hI (fun y => f (x.1, y)) fun y hy x' => h2 y hy (x.1, x')]
    exact r.symm
  have c := hCu f h1 h2 h3
  rw [ef] at c
  refine ⟨jH (hSig g) ⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2.1, c⟩, ?_⟩
  rw [inclusion_classMap_eq, ← hφ]
end P1
section P2
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem cusp_mem (hCus : TemperedL2EigenfunctionIsCuspidal) (hC2 : CuspsExistGLTwo) (d1 : TwistedTraceFormula.C.DegreeInvariance) (d2 : TwistedTraceFormula.C.DegreeSupermodularNorthcott) (u : GLTwoHarmonicDatum E) (hB : Bump u.S u.d.g.μG)
    {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) {v : Pl E} (hJv : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {s : ℝ}
    (hs : s ^ 2 ≤ 4 * SymplecticTransfer.qv v) {J₁ : Subgroup (GLTwoFiniteAdelic E)} (J₁o : IsOpen (J₁ : Set (GLTwoFiniteAdelic E))) (J₁c : IsCompact (J₁ : Set (GLTwoFiniteAdelic E)))
    (J₁le : J₁ ≤ (levelWithCentre J).K) {W : QuotientL2Space u.d.g} (hW : ∀ y ∈ (levelWithCentre (E := E) J).K, rightTranslateL2 u.d.g (u.d.g.j2 y) W = W)
    {t₀ : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)} (ht : t₀ - heckeT v ∈ (levelWithCentre J).ideal) (he : l2HeckeAlgebraHom t₀ W = (s : ℂ) • W) :
    W ∈ Set.range (incl u.d.g) :=
  cusp_gen hB (K₀ := (levelWithCentre (E := E) J).K) (t₁ := heckeT v) (fun f h1 h2 h3 => hCus hC2 d1 d2 E u J hJ v hJv s hs f h1 h2 h3)
    (fun F hF => by
      have sub : F ∈ (levelWithCentre (E := E) J).sub ℂ := fun k y => by
        show F (y * k.1) = ((1 : ℂˣ) : ℂ) • F y
        simpa using hF k.1 k.2 y
      have z := (ArithmeticGroupCohomology.Level.mem_sub _).1 sub _ ht
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at z
      exact z) J₁o J₁c J₁le hW he
end P2
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section T
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
open WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators
theorem IsL2ClassOfForm.inv {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x := by
  rintro _ ⟨γ, hγ, rfl⟩ x
  funext P
  obtain ⟨φ, a, b⟩ := h P
  have := φ.2.2.1 γ hγ (g.e.symm x)
  rw [b, b, map_mul, g.e.apply_symm_apply] at this
  exact this
theorem IsL2ClassOfForm.vanish {X : L2CochainSpace ι g} {c : Frm G Gf ι} (h : IsL2ClassOfForm g X c) {P : Finset ι} (hP : X P = 0) (x : G × Gf) : c x P = 0 := by
  obtain ⟨φ, a, b⟩ := h P
  have : φ = 0 := hilbertEmbedding_injective (hSig0 g) g.hD (by rw [a, hP, map_zero])
  have e := b (g.e.symm x)
  rw [g.e.apply_symm_apply, this] at e
  exact e.symm
theorem R0_rep {X : L2CochainSpace ι g} {c : Frm G Gf ι} {v : Finset ι → g.π.E} (hX : ∀ P, X P = incl g (v P))
    (h : ∀ P, Repr g (v P) fun x => c x P) : IsL2ClassOfForm g X c := fun P => by
  obtain ⟨φ, a, b⟩ := h P
  exact ⟨⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2.1, fun _ h => h.elim⟩, by rw [hX, ← a, inclusion_classMap_eq], b⟩
theorem form_triv {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} (hχ : ∀ u, L.χ u = 1) {c : Frm G Gf ι} (h : Form S Γ L c) :
    Form S Γ (ArithmeticGroupCohomology.Level.triv ℂ L.K) c :=
  ⟨⟨h.1.eqK, h.1.inv, fun u x => (h.1.lev u x).trans (by rw [hχ u]; rfl)⟩, h.2⟩
theorem form_of_triv {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} (hχ : ∀ u, L.χ u = 1) {c : Frm G Gf ι}
    (h : Form S Γ (ArithmeticGroupCohomology.Level.triv ℂ L.K) c) : Form S Γ L c :=
  ⟨⟨h.1.eqK, h.1.inv, fun u x => (h.1.lev u x).trans (by rw [hχ u]; rfl)⟩, h.2⟩
theorem isHarmonicCochain_of_closed_coclosed (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) {J : Subgroup Gf} {Y : L2CochainSpace ι g} {F : Frm G Gf ι} (hY : IsL2ClassOfForm g Y F) (hF : IsOpenLevelForm S (latticeImage g) F)
    (hJ : ∀ u ∈ J, ∀ x : G × Gf, F (x.1, x.2 * u) = F x)
    (hK : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ F (x.1 * k, x.2) = F x) (d1 : dExt S F = 0) (d2 : dCod S F = 0) :
    IsHarmonicCochain S g J Y := by
  refine ⟨fun u hu => IsL2ClassOfForm.uniq g (isL2ClassOfForm_rightTranslate g hY _) ?_, fun q hq => matOp_compact_eq_self_of_equivariant hY (hK q hq), fun X b hb hX => ?_, fun X b hb hX => ?_⟩
  · convert hY using 1
    funext x
    rw [e_j2', show x * ((1 : G), u) = (x.1, x.2 * u) from Prod.ext (by simp) rfl, hJ u hu]
  · rw [inner_eq_zero_symm, inner_R0 g hX hY, inner_dExt_eq_inner_dCod hC hl hb.1 hF (.inl hb.2), d2]
    simp [formInnerProduct₂]
  · rw [inner_R0 g hY hX, ← inner_dExt_eq_inner_dCod hC hl hF hb.1 (.inr hb.2), d1]
    simp [formInnerProduct₂]
end T
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
section U
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)

variable {S g}
open WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators
variable {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ]
theorem abs_main (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (hB : Bump S g.μG) {r : ℕ} (z : CentralDirections S r) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} (hh : HarmonicRepresentative (S := S) g i h)
    (hLast : ∀ v : Finset ι → g.π.E, (∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) →
      (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v) →
      (∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap u = u) →
        ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
        ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0) →
      ∃ y, ∀ P, i y (P, default) = v P)
    (hIso : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) y, IsIsotypicVector L M y ↔ Form S (latticeImage g) L (h y))
    (hHk : ∀ (t : MonoidAlgebra ℂ Gf) y, h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y))
    {L : ArithmeticGroupCohomology.Level ℂ Gf} (hχ : ∀ u, L.χ u = 1) {J₁ : Subgroup Gf} (J₁o : IsOpen (J₁ : Set Gf)) (J₁c : IsCompact (J₁ : Set Gf)) (J₁le : J₁ ≤ L.K)
    {T : Type} (t : T → MonoidAlgebra ℂ Gf) (θ : T → ℂ) (x₀ : T) (s₀ : ℝ) (hθ : θ x₀ = s₀)
    (hcu : ∀ W : QuotientL2Space g, (∀ y ∈ L.K, rightTranslateL2 g (g.j2 y) W = W) → l2HeckeAlgebraHom (t x₀) W = (s₀ : ℂ) • W → W ∈ Set.range (incl g))
    (k : ℕ) {c c' : Frm G Gf ι} (hc : Form S (latticeImage g) L c) (hb : z.Bas c) (hd : HasDegree₂ k c) (hcl : dExt S c = 0) (hcs : HasCompactSupportMod (latticeImage g) c)
    (hc' : IsOpenLevelForm S (latticeImage g) c') (hcs' : HasCompactSupportMod (latticeImage g) c') (hcc : dCod S c' = 0) (hne : formInnerProduct₂ g c c' ≠ 0)
    (he : ∀ x, ∃ b, IsCompactTestForm S (latticeImage g) b ∧ heckeAction₂ (t x) c - θ x • c = dExt S b) :
    ∃ y, y ≠ 0 ∧ IsIsotypicVector L M y ∧ HasDegree₂ k (h y) ∧ z.Bas (h y) ∧ ∀ x, M.π.asAlgebraHom (t x) y = θ x • y := by
  have hKo : IsOpen (L.K : Set Gf) := Subgroup.isOpen_mono J₁le J₁o
  obtain ⟨ψ, xc, X', hx, hX', hI, hn, heq⟩ := exists_psi hC hl z hKo t θ k (form_triv hχ hc) (fun j s x => (hb j x).2 s) hd hcl hcs
    hc' hcs' hcc hne he
  have hw0 : ∀ P, ψ P ∈ Set.range (incl g) := fun P => by
    refine hcu _ (fun y hy => ?_) ?_
    · have := congrArg (fun X : L2CochainSpace ι g => X P) (hI.lev y hy)
      simpa only [mOp_one] using this
    · have := congrArg (fun X : L2CochainSpace ι g => X P) (hI.hk x₀)
      simp only [cochainHeckeAlgebraHom_apply, hθ] at this
      exact this
  choose w hw using hw0
  replace hw := fun P => (hw P).symm
  have hrm : IsHarmonicCochain S g J₁ ψ := ⟨fun u hu => hI.lev u (J₁le hu), hI.eqK, hI.od, hI.orthogonalCodifferential⟩
  have gen : ∀ (Y : L2CochainSpace ι g) (v : Finset ι → g.π.E), IsHarmonicCochain S g J₁ Y → (∀ P, Y P = incl g (v P)) → ∃ y, ∀ P, i y (P, default) = v P :=
    fun Y v hY hv => hLast v (mem_Sm_of_isHarmonicCochain J₁o hY hv) (fun _ hk => harmonic_fixed_K hY hv hk) fun u hu _ => weak_all hB J₁o J₁c hY hv hu
  obtain ⟨y₁, e₁⟩ := gen ψ w hrm hw
  have hR : IsL2ClassOfForm g ψ (h y₁) := R0_rep hw fun P => by
    have := hh.rep y₁ P
    rwa [e₁] at this
  have hz : ∀ j s (x : G × Gf), h y₁ (x.1 * S.ex (z.Z j) s, x.2) = h y₁ x := fun j s x => by
    have h1 := isL2ClassOfForm_rightTranslate g hR (g.j1 (S.ex (z.Z j) s))
    rw [hI.cen j s, e_j1'] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g h1 hR) x
    rw [← h2]
    rw [show x * (S.ex (z.Z j) s, (1 : Gf)) = (x.1 * S.ex (z.Z j) s, x.2) from Prod.ext rfl (by simp)]
  have hJ0 : ∀ u ∈ L.K, ∀ x : G × Gf, h y₁ (x.1, x.2 * u) = h y₁ x := fun u hu x => by
    have h1 := isL2ClassOfForm_rightTranslate g hR (g.j2 u)
    rw [hI.lev u hu, e_j2'] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g h1 hR) x
    rw [← h2, show x * ((1 : G), u) = (x.1, x.2 * u) from Prod.ext (by simp) rfl]
  set F := horizontalProjection z (h y₁) with hFd
  have hFs : IsSmoothForm₂ S F := smth_hproj z (hh.sm y₁)
  have d1 : dExt S F = 0 := funext fun x => by
    rw [hFd, dExt_hp z (hh.sm y₁) hz, (hh.cl y₁).1]
    simp
  have d2 : dCod S F = 0 := funext fun x => by
    rw [hFd, dCod_hp z (hh.sm y₁) hz, (hh.cl y₁).2]
    simp
  have hFK : ∀ q ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp q)) *ᵥ F (x.1 * q, x.2) = F x := fun q hq x => by
    have cm := proj_comm_K z hq
    simp only [hFd, horizontalProjection]
    rw [Matrix.mulVec_mulVec, ← cm.eq, ← Matrix.mulVec_mulVec, hh.eqK y₁ q hq x]
  have hFJ : ∀ u ∈ L.K, ∀ x : G × Gf, F (x.1, x.2 * u) = F x := fun u hu x => by
    simp only [hFd, horizontalProjection, hJ0 u hu]
  have hFΓ : ∀ γ ∈ latticeImage g, ∀ x, F (γ * x) = F x := fun γ hγ x => by
    simp only [hFd, horizontalProjection, IsL2ClassOfForm.inv hR γ hγ]
  have hFe : IsEquivariantForm₃ S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ L.K) F := ⟨hFK, hFΓ, fun u x => (hFJ u.1 u.2 x).trans (by
    show _ = ((1 : ℂˣ) : ℂ) • F x
    simp)⟩
  have hFT : IsOpenLevelForm S (latticeImage g) F := ⟨L.K, hKo, hFe, hFs⟩
  have hY := R0_hp z hR
  set Y := matOp (proj z.z) (rightTranslateL2 g 1) ψ with hYd
  have hYv : ∀ P, Y P = incl g (∑ Q, proj z.z P Q • w Q) := fun P => by
    show _ = inclL2LinearMap _
    simp only [hYd, mOp_apply, map_sum, map_smul, hw]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [r0_one]; rfl
  obtain ⟨y₂, e₂⟩ := gen Y _ (isHarmonicCochain_of_closed_coclosed hC hl hY hFT (fun u hu => hFJ u (J₁le hu)) hFK d1 d2) hYv
  have hR₂ : IsL2ClassOfForm g Y (h y₂) := R0_rep hYv fun P => by
    have := hh.rep y₂ P
    rwa [e₂] at this
  have hy₂ : h y₂ = F := IsL2ClassOfForm.inj g hR₂ hY
  refine ⟨y₂, fun e0 => ?_, ?_, ?_, fun j x => ?_, fun x => ?_⟩
  · have f0 : F = 0 := by rw [← hy₂, e0, map_zero]
    have Y0 : Y = 0 := IsL2ClassOfForm.uniq g hY (by
      have e3 : horizontalProjection z (h y₁) = 0 := f0
      rw [e3]; exact R0_zero)
    have fx : matOp (proj z.z) (rightTranslateL2 g 1) xc = xc := by
      refine IsL2ClassOfForm.uniq g (R0_hp z hx) ?_
      convert hx using 1
      funext x
      exact proj_fix z.orth fun j => (hb j x).1
    have a := inner_matL_left g (proj z.z) 1 ψ xc
    rw [CodifferentialOrthogonal.proj_H z.orth, inv_one] at a
    have a2 : ⟪Y, xc⟫_ℂ = ⟪ψ, xc⟫_ℂ := by
      have a3 : ⟪matOp (proj z.z) (rightTranslateL2 g 1) ψ, xc⟫_ℂ = ⟪ψ, matOp (proj z.z) (rightTranslateL2 g 1) xc⟫_ℂ := a
      rw [fx] at a3
      exact a3
    rw [Y0, inner_zero_left, heq] at a2
    have p0 : ψ = 0 := inner_self_eq_zero.1 a2.symm
    exact hn (by rw [p0, inner_zero_right])
  · rw [hIso, hy₂]
    exact form_of_triv hχ ⟨hFe, hFs⟩
  · rw [hy₂]
    exact hasDegree_horizontalProjection z fun x P hP => IsL2ClassOfForm.vanish hR (hI.deg P hP) x
  · rw [hy₂]
    refine ⟨hp_contr z j x, fun s => ?_⟩
    simp only [hFd, horizontalProjection, hz]
  · apply hh.inj
    have q1 : heckeAction₂ (t x) (h y₁) = θ x • h y₁ := by
      have a1 := isL2ClassOfForm_hecke hR (t x)
      rw [hI.hk x] at a1
      exact IsL2ClassOfForm.inj g a1 (hR.smul _)
    rw [hHk, hy₂, map_smul, hy₂, hFd, heck_hproj_comm, q1]
    funext p
    simp [horizontalProjection, Matrix.mulVec_smul]
end U
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
theorem invariant_bump_statement_holds : CompactEigenclassPairingStatement := by
  intro hIn0 hAvg hCus hCusp hD1 hD2 E _ _ _ _ u h hh J hJ X t θ v x₀ s₀ k c c' ht hJv htv hθ hs₀ hc hcb hcd hcl hcs hc' hcd' hcs' hcc' hne hev
  obtain ⟨hEP, hStar, hCalc, hFlow, hSmoo, hDecC, hDual, hHR, hHodge⟩ := hIn0
  have hl : HasCompactOpenSubgroupBasis (GLTwoFiniteAdelic E) := u.glTwoFiniteAdelicGroupProperty
  obtain ⟨hO, hCp, hle, -, -, -⟩ := hAvg hCalc E u J hJ
  obtain ⟨-, J₁, J₁o, J₁c, J₁le, -⟩ := hO
  have J₁z : J₁ ≤ (levelWithCentre (E := E) J).K := J₁le.trans hle
  obtain ⟨h₀, hrep, -, -, -, -, hIso, hHk, hLast⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty _ u.w u.d.g _ _ _ _ u.w1 u.glTwoSmoothness u.harm
  have eh : h₀ = h := by
    ext y : 1
    funext x
    ext P
    exact congrFun (ArchimedeanCentralAction.reprUniq (hrep.rep y P) (hh.rep y P)) x
  subst eh
  have hχ : ∀ w, (levelWithCentre (E := E) J).χ w = 1 := fun w => rfl
  have hχ' : ∀ w, (compactLevel (E := E) J).χ w = 1 := fun w => rfl
  have hoC : IsOpen (((compactLevel (E := E) J).K : Subgroup (GLTwoFiniteAdelic E)) : Set (GLTwoFiniteAdelic E)) := Subgroup.isOpen_mono J₁le J₁o
  have hoZ : IsOpen (((levelWithCentre (E := E) J).K : Subgroup (GLTwoFiniteAdelic E)) : Set (GLTwoFiniteAdelic E)) := Subgroup.isOpen_mono J₁z J₁o
  refine abs_main hCalc hl (bump_two u) u.z hh hLast hIso hHk hχ J₁o J₁c J₁z t θ x₀ s₀ hθ
    (fun W hW he => cusp_mem hCus hCusp hD1 hD2 u (bump_two u) hJ hJv hs₀ J₁o J₁c J₁z hW (htv) he) k hc hcb hcd hcl hcs
    ⟨_, hoC, form_triv hχ' hc'⟩ hcs' hcc' hne fun x => ?_
  obtain ⟨b, hb, hbs, e⟩ := hev x
  exact ⟨b, ⟨⟨_, hoZ, form_triv hχ hb⟩, hbs⟩, e⟩
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
