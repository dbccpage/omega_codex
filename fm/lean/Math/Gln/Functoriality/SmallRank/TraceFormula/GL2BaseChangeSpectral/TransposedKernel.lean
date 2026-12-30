import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.BadPairsStatement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.FibrewiseSums
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SumIntegralInterchange
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.EqualRankIntegrands
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.TermwiseIntegration
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.TransposedKernelFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsAdelicUnipotentInvariant)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
open TermwiseIntegrationLemmas
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem hasSum_doubleWhittakerCoefficient₂ (β : Bool) {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (z y : G K n) :
    HasSum (fun i => PartialWhittakerCoefficient (χb K β) 1 (φ i) z * PartialWhittakerCoefficient (χb K β) 1 (st (ψ i)) y) (WW β k z y) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  have := hc
  obtain ⟨a, b, hab, sa, sb⟩ := hm 0
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) β
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ b i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have ns : ∀ i x, ‖st (ψ i) x‖ ≤ b i := fun i x => by rw [st_apply, RCLike.norm_conj]; exact nb i _
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (nb i 1)
  have sab := sum_ab a0 b0 sa sb
  have cs : ∀ i, Continuous (st (ψ i)) := fun i => (sc_st (hU i).2.1).cont
  have cφ : ∀ i, Continuous (φ i) := fun i => (hU i).1.cont
  have nw : ∀ i, ‖PartialWhittakerCoefficient (χb K β) 1 (st (ψ i)) y‖ ≤ b i := fun i => norm_whittakerCoeff_le hχ (ns i) y
  have s1 : ∀ x, HasSum (fun i => φ i x * PartialWhittakerCoefficient (χb K β) 1 (st (ψ i)) y) (PartialWhittakerCoefficient (χb K β) 1 (fun y' => k x (iT y')) y) := fun x => by
    have := hasSum_whittakerCoeff hχ (h := fun i y' => φ i x * st (ψ i) y') (f := fun y' => k x (iT y')) (c := fun i => a i * b i)
      (fun i => continuous_const.mul (cs i))
      (fun i y' => by rw [norm_mul]; exact mul_le_mul (na i x) (ns i y') (norm_nonneg _) (a0 i))
      sab (fun y' => hsum x (iT y')) y
    simpa only [whittakerCoeff_const_mul] using this
  have s2 := hasSum_whittakerCoeff hχ (h := fun i x => φ i x * PartialWhittakerCoefficient (χb K β) 1 (st (ψ i)) y)
    (f := fun x => PartialWhittakerCoefficient (χb K β) 1 (fun y' => k x (iT y')) y) (c := fun i => a i * b i)
    (fun i => (cφ i).mul continuous_const)
    (fun i x => by rw [norm_mul]; exact mul_le_mul (na i x) (nw i) (norm_nonneg _) (a0 i)) sab s1 z
  simp only [whittakerCoeff_mul_const] at s2
  exact s2
theorem isKernelExpansion_swap {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) :
    IsKernelExpansion (swapKernel₂ k) (fun i => star (ψ i)) fun i => star (φ i) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  refine ⟨hc, ⟨U, Uo, fun i => ⟨RankinSelbergTheory.L2.sc_star (hU i).2.1, RankinSelbergTheory.L2.sc_star (hU i).1, fix_star (hU i).2.2.2, fix_star (hU i).2.2.1⟩⟩,
    fun m => ?_, fun x y => ?_⟩
  · obtain ⟨a, b, hab, sa, sb⟩ := hm m
    exact ⟨b, a, fun i => ⟨seminormBound_star (hab i).2, seminormBound_star (hab i).1⟩, sb, sa⟩
  · have := hsum y x
    simpa [swapKernel₂, mul_comm] using this
theorem dual : TransposedKernelDuality := by
  rintro K _ _ n hn k ⟨ι, φ, ψ, h⟩
  refine ⟨⟨ι, _, _, isKernelExpansion_swap h⟩, fun b z y => ?_⟩
  obtain ⟨U, -, hU⟩ := h.2.1
  refine (hasSum_doubleWhittakerCoefficient₂ (!b) (isKernelExpansion_swap h) z y).unique ?_
  convert hasSum_doubleWhittakerCoefficient₂ b h (LongWeylInvTranspose y) (LongWeylInvTranspose z) using 2 with i
  have e1 : st (star (φ i)) = ti (φ i) := by rw [st, star_star]
  have e2 : star (ψ i) = ti (st (ψ i)) := by rw [st, RankinSelbergTheory.EqualRankIntegral.comp_inverseTranspose_involutive]
  rw [e1, mul_comm, ((RankinSelbergTheory.L2.inv K n _ (hU i).1).2.2.2 b y).1, e2, ((RankinSelbergTheory.L2.inv K n _ (sc_st (hU i).2.1)).2.2.2 b z).1]
  rfl
theorem admissible_schwartz_update {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (h : AdmΦ Φ) (v : Pl K) {q} (hq : q ∈ SymplecticTransfer.SchwartzBruhatSpace n v) :
    AdmΦ (Function.update Φ v q) := by
  refine ⟨fun w => ?_, (h.2.and (Set.finite_singleton v).eventually_cofinite_notMem).mono fun w e => ?_⟩
  · by_cases e : w = v
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact h.1 w
  · rw [Function.update_of_ne e.2, e.1]
theorem pureTensor_update_eq_finprod_mul (hn : 0 < n) {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (v : Pl K) {z : G K n} (hz : cp v z.2 = 1) {q}
    (h : AdmΦ (Function.update Φ v q)) (x : GLv (Fin n) v) :
    RankinSelbergTheory.EqualRankIntegral.PhF (Function.update Φ v q) (RankinSelbergTheory.fin (lr (z * finitePlaceEmbeddingGL v x))) =
      (∏ᶠ (w) (_ : w ≠ v), Φ w (SymplecticTransfer.eA n _ ᵥ* (cp w z.2).val)) * q (SymplecticTransfer.eA n _ ᵥ* x.val) := by
  rw [RankinSelbergTheory.EqualRankIntegral.PhF, ← mul_finprod_cond_ne v ((RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible h).fin _), mul_comm, Function.update_self, RankinSelbergTheory.EqualRankIntegral.fin_lr hn,
    Prod.snd_mul, map_mul, hz, one_mul, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
  congr 1
  refine finprod_congr fun w => finprod_congr fun e => ?_
  rw [Function.update_of_ne e, RankinSelbergTheory.EqualRankIntegral.fin_lr hn, Prod.snd_mul, map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, mul_one]
theorem localFactorFourier_holds : LocalFactorFourier := by
  intro K _ _ n hn P Φ v z h hz
  have ei : ∀ x, RankinSelbergTheory.inf (lr (z * finitePlaceEmbeddingGL v x)) = RankinSelbergTheory.inf (lr z) := fun x => by
    rw [RankinSelbergTheory.EqualRankIntegral.inf_lr, RankinSelbergTheory.EqualRankIntegral.inf_lr, Prod.fst_mul, show (finitePlaceEmbeddingGL v x).1 = 1 from rfl, mul_one]
  refine ⟨P (RankinSelbergTheory.inf (lr z)) * ∏ᶠ (w) (_ : w ≠ v), Φ w (SymplecticTransfer.eA n _ ᵥ* (cp w z.2).val),
    RankinSelbergTheory.ArchimedeanFourierTransform₂ P (RankinSelbergTheory.inf (lr z)) * (RankinSelbergTheory.D.cS K n)⁻¹ * ∏ᶠ (w) (_ : w ≠ v), hat (psi w) (Φ w) (SymplecticTransfer.eA n _ ᵥ* (cp w z.2).val),
    fun q hq x => ⟨?_, ?_⟩⟩
  · rw [RankinSelbergTheory.pureTensor₃, pureTensor_update_eq_finprod_mul hn v hz (admissible_schwartz_update h v hq), ei, mul_assoc]
  · have e : (fun w => hat (psi w) (Function.update Φ v q w)) = Function.update (fun w => hat (psi w) (Φ w)) v (hat (psi v) q) := by
      funext w
      by_cases e : w = v
      · subst e; simp
      · simp [Function.update_of_ne e]
    have a := RankinSelbergTheory.D.admΦ_hat (admissible_schwartz_update h v hq)
    have p := RankinSelbergTheory.D.prod_localFourier_eq_finiteAdelicFourierTransform (admissible_schwartz_update h v hq) (RankinSelbergTheory.fin (lr (z * finitePlaceEmbeddingGL v x)))
    rw [e] at a p
    have p2 := pureTensor_update_eq_finprod_mul hn v hz a x
    have p3 : RankinSelbergTheory.D.cS K n * RankinSelbergTheory.Ff (RankinSelbergTheory.EqualRankIntegral.PhF (Function.update Φ v q)) (RankinSelbergTheory.fin (lr (z * finitePlaceEmbeddingGL v x))) = _ := p.symm.trans p2
    rw [RankinSelbergTheory.D.fourier_pure_tensor, RankinSelbergTheory.pureTensor₃, ei, mul_assoc, mul_assoc, ← p3, ← mul_assoc _ (RankinSelbergTheory.D.cS K n), inv_mul_cancel₀ (RankinSelbergTheory.D.cS_ne n), one_mul]
theorem away : TestFunctionAwayFromPlace := by
  intro K _ _ n hn T d a v i
  let f : ∀ w : Pl K, GLv (Fin n) w → ℂ := fun w => if h : w ∈ T.S' then d.p w (a ⟨w, h⟩) i else 0
  let A : GF K n → ℂ := fun g => SimpleTraceFormula.Glob.In T.S' g * ∏ w ∈ T.S'.erase v.1, f w (cp w g)
  have ec : ∀ (w : Pl K) (x : GF K n), SimpleTraceFormula.cp w x = cp w x := fun _ _ => rfl
  have key : ∀ φ g, φ (cp v.1 g) * A g = SimpleTraceFormula.Glob.FiniteTestFunction T.S' (Function.update f v.1 φ) g := fun φ g => by
    simp only [A, SimpleTraceFormula.Glob.FiniteTestFunction, ec]
    rw [← Finset.mul_prod_erase _ _ v.2, Function.update_self, mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  have inv : ∀ g g' : GF K n, (∀ w ≠ v.1, cp w g = cp w g') → A g = A g' := fun g g' e => by
    simp only [A, SimpleTraceFormula.Glob.In, ec]
    congr 1
    · refine if_congr (forall_congr' fun w => forall_congr' fun hw => ?_) rfl rfl
      rw [e w fun c => hw (c ▸ v.2)]
    · exact Finset.prod_congr rfl fun w hw => by rw [e w (Finset.ne_of_mem_erase hw)]
  have ty : ∀ (u : Pl K) (hu : u ∈ T.S') (j : GLv (Fin n) u) (c : ℂ), v.1 ≠ u → (∀ g, f u (g * j) = c * f u g) →
      ∀ g, A (g * (finitePlaceEmbeddingGL u j).2) = c * A g := fun u hu j c ne hc g => by
    have m : u ∈ T.S'.erase v.1 := Finset.mem_erase.2 ⟨ne.symm, hu⟩
    simp only [A, SimpleTraceFormula.Glob.In, ec]
    rw [← Finset.mul_prod_erase _ _ m, ← Finset.mul_prod_erase _ (fun w => f w (cp w g)) m, map_mul, AutomorphicRepresentationsGL.Loc.cp_jF_snd, hc,
      mul_left_comm c, mul_assoc c]
    congr 1
    · refine if_congr (forall_congr' fun w => forall_congr' fun hw => ?_) rfl rfl
      rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (show w ≠ u from fun c => hw (c ▸ hu)), mul_one]
    · congr 2
      exact Finset.prod_congr rfl fun w hw => by rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (Finset.ne_of_mem_erase hw), mul_one]
  refine ⟨A, ⟨fun x g => ⟨inv _ _ fun w e => ?_, inv _ _ fun w e => ?_⟩, fun φ hφ => ?_⟩, fun j => funext fun g => ?_,
    fun e ne j hj => ty _ T.m₂ j _ ne fun g => ?_, fun e ne j hj => ty _ T.m₃ j _ ne fun g => ?_⟩
  · rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, mul_one]
  · rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, one_mul]
  · rw [funext (key φ)]
    refine SimpleTraceFormula.Glob.finiteTestFunction_isLocallyConstantCompactSupport (SimpleTraceFormula.soft K n) fun w hw => ?_
    by_cases e : w = v.1
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]
      simp only [f, hw, dif_pos]
      exact (d.lc w _ i).1
  · rw [key]
    simp only [HomogeneousDecomposition.A, SimpleTraceFormula.Glob.FiniteTestFunction, SimpleTraceFormula.Glob.In, ec]
    rw [mul_comm, ← Finset.prod_coe_sort T.S' fun w => Function.update f v.1 (d.p v.1 j i) w (cp w g)]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases e : w = v
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne fun c => e (Subtype.ext c)]
      simp only [f, w.2, dif_pos]
  · subst e; simp only [f, T.m₂, dif_pos]; exact d.e₂ _ j hj g
  · subst e; simp only [f, T.m₃, dif_pos]; exact d.e₃ _ j hj g
end CyclicBaseChange.E.S.TransposedKernelFactors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.TransposedKernelFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsAdelicUnipotentInvariant)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sum_eq_zero_of_sum_update_eq_zero {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (v : I) (f : (∀ w, Fin (m w)) → ℂ)
    (h : ∀ a, ∑ j, f (Function.update a v j) = 0) : ∑ a, f a = 0 := by
  let e := Equiv.piSplitAt v fun w => Fin (m w)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases isEmpty_or_nonempty (Fin (m v)) with c | ⟨⟨j₀⟩⟩
  · simp
  · rw [← h (e.symm (j₀, r))]
    refine Finset.sum_congr rfl fun j _ => congrArg f (funext fun w => ?_)
    by_cases c : w = v
    · subst c; simp [e]
    · rw [Function.update_of_ne c]; simp [e, c]
variable {v : Pl K}
theorem iT_jF_eq_jF_inverseTranspose (x : GLv (Fin n) v) : iT (finitePlaceEmbeddingGL v x : G K n) = finitePlaceEmbeddingGL v (inverseTransposeLocal x) := by
  refine Prod.ext ?_ ((SimpleTraceFormula.soft K n).ext _ _ fun w => ?_)
  · have : iT (finitePlaceEmbeddingGL v x : G K n) = (1, _) := RankinSelbergTheory.L2.iT_inr_eq_inr (finitePlaceEmbeddingGL v x : G K n).2
    rw [this]; rfl
  · show cp w _ = cp w _
    rw [RankinSelbergTheory.LocalIntegrandEulerProduct.cp_iT_eq_invT]
    by_cases e : w = v
    · subst e; rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.cp_jF_snd]; rfl
    · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact Units.ext (by simp [SymplecticTransfer.invTranspose])
theorem longWeylInvTranspose_mul_localInclusion (z : G K n) (x : GLv (Fin n) v) : LongWeylInvTranspose (z * finitePlaceEmbeddingGL v x) = LongWeylInvTranspose z * (finitePlaceEmbeddingGL v (SymplecticTransfer.Jn n _))⁻¹ * finitePlaceEmbeddingGL v (LocalLongWeylInvTranspose x) := by
  rw [LongWeylInvTranspose, LongWeylInvTranspose, LocalLongWeylInvTranspose, RankinSelbergTheory.adelicInvTranspose_mul, iT_jF_eq_jF_inverseTranspose, map_mul]; group
theorem lcc_comp_mul_left_mul_right {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {φ : H → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) (x t : H) :
    IsLocallyConstantCompactSupport₂ fun g => φ (x * g * t) :=
  ⟨h.1.comp_continuous (by fun_prop), h.2.comp_homeomorph ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight t))⟩
theorem locallyConstantCompactSupport_translate {φ : GLv (Fin n) v → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) (x t : GLv (Fin n) v) : IsLocallyConstantCompactSupport₂ fun g => φ (x * g * t) := lcc_comp_mul_left_mul_right h x t
def KernelFiniteRankPointsTrivialAtPlace : Prop := AllK fun K _ _ n => ∀ (μ : Measure (G K n)) (σ : Cusp K (Fin n)) k (v : Pl K) b (z y : G K n), μ.IsHaarMeasure →
  Cen σ.1 0 → σ.Unitary → HasSmoothVectorExpansion μ σ k → cp v z.2 = 1 → cp v y.2 = 1 → IsFiniteSumWhittakerProducts b (σ.loc v) fun x y' => WW b k (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y')
theorem doubleWhittakerCoefficient_translate (b : Bool) (k : G K n → G K n → ℂ) (z y : G K n) (x y' : GLv (Fin n) v) :
    WW b (fun z w => k (z * finitePlaceEmbeddingGL v x) (w * finitePlaceEmbeddingGL v (inverseTransposeLocal y'))) z y = WW b k (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y') := by
  simp only [WW, PartialWhittakerCoefficient, ← mul_assoc, RankinSelbergTheory.adelicInvTranspose_mul, iT_jF_eq_jF_inverseTranspose]
def Fam (μ : Measure (G K n)) (σ : Cusp K (Fin n)) (𝒦 : (GLv (Fin n) v → ℂ) → G K n → G K n → ℂ) : Prop :=
  (∀ φ, IsLocallyConstantCompactSupport₂ φ → HasSmoothVectorExpansion μ σ (𝒦 φ) ∧ ∀ x t z y, 𝒦 (fun g => φ (x⁻¹ * g * t)) z y = 𝒦 φ (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v t)) ∧
    ∀ b z y, ∃ B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ, ∀ φ, IsLocallyConstantCompactSupport₂ φ → B φ = WW b (𝒦 φ) z y
theorem Fam.bt {μ : Measure (G K n)} {σ : Cusp K (Fin n)} {𝒦 : (GLv (Fin n) v → ℂ) → G K n → G K n → ℂ} (h : Fam μ σ 𝒦) (b z y) :
    ∃ B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ, ∀ φ, IsLocallyConstantCompactSupport₂ φ → TranslatedFunctional₂ B φ = fun x y' => WW b (𝒦 φ) (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y') := by
  obtain ⟨B, hB⟩ := h.2 b z y
  refine ⟨B, fun φ hφ => funext fun x => funext fun y' => ?_⟩
  rw [TranslatedFunctional₂, hB _ (locallyConstantCompactSupport_translate hφ _ _), ← doubleWhittakerCoefficient_translate]
  congr 1
  exact funext fun z => funext fun w => (h.1 φ hφ).2 x _ z w
theorem wt_eq (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (z y : G K n) : ∃ (c : ℂ) (g : ℝ → ℂ), ∀ p : GLv (Fin n) v × GLv (Fin n) v,
    wt C κ (z * finitePlaceEmbeddingGL v p.1) (y * finitePlaceEmbeddingGL v p.2) = c * (g (lev p) * cc C p) := by
  refine ⟨C.χ₁ (adelicDet z) * C.χ₂ (adelicDet y), fun r => √(ad z * ad y * r) * κ (-Real.log (ad z * ad y * r)), fun p => ?_⟩
  have a : ∀ (z : G K n) (x : GLv (Fin n) v), ad (z * finitePlaceEmbeddingGL v x) = ad z * ‖x.val.det‖ := fun z x => by
    rw [RankinSelbergTheory.ad_mul]; congr 1; rw [ad, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.Loc.ideleNorm_localEmbedding]; rfl
  have e : ad (z * finitePlaceEmbeddingGL v p.1) * ad (y * finitePlaceEmbeddingGL v p.2) = ad z * ad y * lev p := by rw [a, a, lev]; ring
  simp only [wt, cc]
  rw [← e, Real.sqrt_mul (RankinSelbergTheory.ad_pos _).le, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding]
  simp only [map_mul, Units.val_mul, Complex.ofReal_mul]
  ring
theorem Pv_update {T : Top K n} (d : HomogeneousDecomposition T) (a : d.I) (v : T.S') (j) (i : Fin 2) :
    d.LocalVectorFunction (Function.update a v j) i = Function.update (d.LocalVectorFunction a i) v.1 (d.q v.1 j i) := by
  funext w
  by_cases e : w = v.1
  · subst e; rw [Function.update_self, SplitCentreIntegral.Pv_of_mem₂ d _ i v.2]; simp
  · rw [Function.update_of_ne e]
    by_cases h : w ∈ T.S'
    · rw [SplitCentreIntegral.Pv_of_mem₂ d _ i h, SplitCentreIntegral.Pv_of_mem₂ d _ i h, Function.update_of_ne fun c => e (congrArg Subtype.val c)]
    · rw [SplitCentreIntegral.Pv_of_notMem d _ i h, SplitCentreIntegral.Pv_of_notMem d _ i h]
theorem glob (hf : FoldingCharacterChange) (he : TermwiseIntegration) (hF : LocalIntegrationFirst₂) (hn : 0 < n) {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} (u : I) (v : Pl K) (b : Bool) (C : UnitaryIdeleCharacterPair K)
    {μ : Measure (G K n)} {D} {κ} (k₁ k₂ : (∀ w, Fin (m w)) → G K n → G K n → ℂ) (Φ₁ Φ₂ : (∀ w, Fin (m w)) → AdelicRowVector K (Fin n) → ℂ)
    (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hκ : Kap κ) (e₁ : ∀ a, ExK (k₁ a)) (e₂ : ∀ a, ExK (k₂ a)) (r₁ : ∀ a, Rap (Φ₁ a)) (r₂ : ∀ a, Rap (Φ₂ a))
    (h : ∀ a, ∀ z y : G K n, cp v z.2 = 1 → cp v y.2 = 1 → ∫ p, ∑ j, FoldedKernelIntegrand b C κ (k₁ (Function.update a u j)) (k₂ (Function.update a u j))
      (Φ₁ (Function.update a u j)) (Φ₂ (Function.update a u j)) (z * finitePlaceEmbeddingGL v p.1, y * finitePlaceEmbeddingGL v p.2) ∂(mN n v).prod (mN n v) = 0) :
    (∫ z in D, ∫ y in D, ∑ a, TwoKernelTerm C κ (k₁ a) (k₂ a) (Φ₁ a) (Φ₂ a) z y ∂μ ∂μ) = 0 := by
  have := (SimpleTraceFormula.soft K n).lgA
  have := (SimpleTraceFormula.soft K n).uhA μ hμ
  have F := fun a => hf K n hn C μ D κ _ _ _ _ b hμ hD hκ (e₁ a) (e₂ a) (r₁ a) (r₂ a)
  have i : ∀ a, Integrable (fun p : G K n × G K n => TwoKernelTerm C κ (k₁ a) (k₂ a) (Φ₁ a) (Φ₂ a) p.1 p.2) ((μ.restrict D).prod (μ.restrict D)) := fun a => by
    obtain ⟨ι₁, φ₁, ψ₁, x₁⟩ := e₁ a
    obtain ⟨ι₂, φ₂, ψ₂, x₂⟩ := e₂ a
    exact (he K n hn C μ D κ _ _ _ _ _ _ _ _ _ _ hμ hD hκ x₁ x₂ (r₁ a) (r₂ a)).1
  rw [← integral_prod (fun p : G K n × G K n => ∑ a, TwoKernelTerm C κ (k₁ a) (k₂ a) (Φ₁ a) (Φ₂ a) p.1 p.2) (integrable_finset_sum _ fun a _ => i a),
    integral_finset_sum _ fun a _ => i a]
  simp only [fun a => (F a).2.2.2.2]
  refine sum_eq_zero_of_sum_update_eq_zero u _ fun a => ?_
  rw [← integral_finset_sum _ fun j _ => (F _).2.2.2.1]
  refine hF K n hn μ D v _ hμ hD (continuous_finset_sum _ fun j _ => (F _).1) (fun y x hx g => ?_) (fun y x hx g => ?_)
    (integrable_finset_sum _ fun j _ => (F _).2.2.2.1) (h a)
  · exact Finset.sum_congr rfl fun j _ => (F _).2.1 y x hx g
  · exact Finset.sum_congr rfl fun j _ => (F _).2.2.1 y x hx g
end CyclicBaseChange.E.S.TransposedKernelFactors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsAdelicUnipotentInvariant)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
open TransposedKernelFactors
theorem kernelExpansion_of_hasSmoothVectorExpansion {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G K n)} {σ k} (h : HasSmoothVectorExpansion μ σ k) : ExK k :=
  let ⟨ι, φ, ψ, e, _⟩ := h; ⟨ι, φ, ψ, e⟩
theorem bad_of (he : TermwiseIntegration) (hf : FoldingCharacterChange) (hF : LocalIntegrationFirst₂) (hk : KernelLocalLinearity) (hr : KernelFiniteRankPointsTrivialAtPlace) (hl : LocalPairVanishing) : OtherPairsVanish := by
  intro K _ _ n hn C T d c μ D₀ D σ τ v z₁ z₂ k₁ k₂ s0 hD uσ uτ cσ cτ hv n₂ n₃ hz m₁ m₂ mg hK
  have hμ : μ.IsHaarMeasure := s0.2.2.1
  let u : T.S' := ⟨v, hv⟩
  have fam : ∀ a : d.I, ∃ 𝒦₁ 𝒦₂ : (GLv (Fin n) v → ℂ) → G K n → G K n → ℂ, Fam μ σ 𝒦₁ ∧ Fam μ τ 𝒦₂ ∧
      ∀ j, k₁ (Function.update a u j) = 𝒦₁ (d.p v j 0) ∧ k₂ (Function.update a u j) = 𝒦₂ (d.p v j 1) := fun a => by
    obtain ⟨A₁, a₁, b₁, c₁, -⟩ := away K n hn T d a u 0
    obtain ⟨A₂, a₂, b₂, -, c₂⟩ := away K n hn T d a u 1
    obtain ⟨𝒦₁, p₁, q₁⟩ := hk K n hn c μ D₀ T.ν (T.h 4) (T.h 0) (T.h 1) A₁ v T.v₂ T.t₂ σ s0 T.haar (T.sm _) (T.sm _) (T.sm _)
      n₂.symm a₁ (c₁ rfl n₂) cσ uσ
    obtain ⟨𝒦₂, p₂, q₂⟩ := hk K n hn c μ D₀ T.ν (T.h 5) (T.h 2) (T.h 3) A₂ v T.v₃ T.t₃ τ s0 T.haar (T.sm _) (T.sm _) (T.sm _)
      n₃.symm a₂ (c₂ rfl n₃) cτ uτ
    refine ⟨𝒦₁, 𝒦₂, ⟨fun φ h => ⟨(p₁ φ h).1, (p₁ φ h).2.2⟩, q₁⟩, ⟨fun φ h => ⟨(p₂ φ h).1, (p₂ φ h).2.2⟩, q₂⟩, fun j => ⟨?_, ?_⟩⟩
    · refine (p₁ _ (d.lc v j 0).1).2.1 _ ?_
      have := (hK (Function.update a u j)).1
      rwa [HomogeneousDecomposition.h, if_pos rfl, b₁] at this
    · refine (p₂ _ (d.lc v j 1).1).2.1 _ ?_
      have := (hK (Function.update a u j)).2
      rwa [HomogeneousDecomposition.h, if_neg (by decide), b₂] at this
  have ex : ∀ a, ExK (k₁ a) ∧ ExK (k₂ a) := fun a => by
    obtain ⟨𝒦₁, 𝒦₂, f₁, f₂, e⟩ := fam a
    have := e (a u)
    rw [Function.update_eq_self] at this
    rw [this.1, this.2]
    exact ⟨kernelExpansion_of_hasSmoothVectorExpansion (f₁.1 _ (d.lc v _ 0).1).1, kernelExpansion_of_hasSmoothVectorExpansion (f₂.1 _ (d.lc v _ 1).1).1⟩
  obtain ⟨hκ, hA, -⟩ := tok K n hn T d
  have loc : ∀ (𝒦₁ 𝒦₂ : (GLv (Fin n) v → ℂ) → G K n → G K n → ℂ), Fam μ σ 𝒦₁ → Fam μ τ 𝒦₂ → ∀ z y : G K n, cp v z.2 = 1 → cp v y.2 = 1 →
      ∀ g : ℝ → ℂ, ∫ x, g (lev x) * cc C x * ∑ j, WW true (𝒦₁ (d.p v j 0)) (z * finitePlaceEmbeddingGL v x.1) (y * finitePlaceEmbeddingGL v x.2) *
        WW false (𝒦₂ (d.p v j 1)) (z * finitePlaceEmbeddingGL v x.1) (y * finitePlaceEmbeddingGL v x.2) * d.q v j 0 (SymplecticTransfer.eA n _ ᵥ* x.1.val) * d.q v j 1 (SymplecticTransfer.eA n _ ᵥ* x.2.val)
        ∂(mN n v).prod (mN n v) = 0 ∧
      ∫ x, g (lev x) * cc C.dual x * ∑ j, WW true (𝒦₁ (d.p v j 0)) (z * finitePlaceEmbeddingGL v (LocalLongWeylInvTranspose x.2)) (y * finitePlaceEmbeddingGL v (LocalLongWeylInvTranspose x.1)) *
        WW false (𝒦₂ (d.p v j 1)) (z * finitePlaceEmbeddingGL v (LocalLongWeylInvTranspose x.2)) (y * finitePlaceEmbeddingGL v (LocalLongWeylInvTranspose x.1)) *
        hat (psi v) (d.q v j 1) (SymplecticTransfer.eA n _ ᵥ* x.1.val) * hat (psi v) (d.q v j 0) (SymplecticTransfer.eA n _ ᵥ* x.2.val) ∂(mN n v).prod (mN n v) = 0 := by
    intro 𝒦₁ 𝒦₂ f₁ f₂ z y hz' hy' g
    obtain ⟨B₁, b₁⟩ := f₁.bt true z y
    obtain ⟨B₂, b₂⟩ := f₂.bt false z y
    have := hl K n hn C v (σ.loc v) (τ.loc v) z₁ z₂ (d.m v) (d.p v) (d.q v) (T.F v) B₁ B₂ ((RankinSelbergTheory.Main.facEx K n σ true hn uσ).1 v).1
      ((RankinSelbergTheory.Main.facEx K n τ true hn uτ).1 v).1 (fun b => ⟨((RankinSelbergTheory.Main.facEx K n σ b hn uσ).1 v).2.2, ((RankinSelbergTheory.Main.facEx K n τ b hn uτ).1 v).2.2⟩) mg hz
      (d.lc v) (d.eq v hv) m₁ m₂ (fun φ h => ⟨by rw [b₁ φ h]; exact hr K n hn μ σ _ v true z y hμ cσ uσ (f₁.1 φ h).1 hz' hy',
        by rw [b₂ φ h]; exact hr K n hn μ τ _ v false z y hμ cτ uτ (f₂.1 φ h).1 hz' hy'⟩) g
    simpa only [fun j => b₁ _ (d.lc v j 0).1, fun j => b₂ _ (d.lc v j 1).1] using this
  have ph : ∀ (a : d.I) (i : Fin 2) (z : G K n), cp v z.2 = 1 → ∃ r r' : ℂ, ∀ j (x : GLv (Fin n) v),
      d.HomogeneousVectorTensor (Function.update a u j) i (lr (z * finitePlaceEmbeddingGL v x)) = r * d.q v j i (SymplecticTransfer.eA n _ ᵥ* x.val) ∧
      FT (d.HomogeneousVectorTensor (Function.update a u j) i) (lr (z * finitePlaceEmbeddingGL v x)) = r' * hat (psi v) (d.q v j i) (SymplecticTransfer.eA n _ ᵥ* x.val) := fun a i z h => by
    obtain ⟨r, r', e⟩ := localFactorFourier_holds K n hn (T.P i) (d.LocalVectorFunction a i) v z (hA a i).1 h
    refine ⟨r, r', fun j x => ?_⟩
    rw [HomogeneousDecomposition.HomogeneousVectorTensor, Pv_update]
    exact e _ (d.lc v j i).2 x
  constructor
  · refine glob hf he hF hn u v true C k₁ k₂ _ _ hμ hD hκ (fun a => (ex a).1) (fun a => (ex a).2) (fun a => (hA a 0).2.2.1)
      (fun a => (hA a 1).2.2.1) fun a z y hz' hy' => ?_
    obtain ⟨𝒦₁, 𝒦₂, f₁, f₂, e⟩ := fam a
    obtain ⟨w, g, hw⟩ := wt_eq (v := v) C d.κ z y
    obtain ⟨r₁, s₁, p₁⟩ := ph a 0 z hz'
    obtain ⟨r₂, s₂, p₂⟩ := ph a 1 y hy'
    have := congrArg (w * r₁ * r₂ * ·) (loc _ _ f₁ f₂ z y hz' hy' g).1
    simp only [mul_zero, ← integral_const_mul] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [FoldedKernelIntegrand, hw, fun j => (e j).1, fun j => (e j).2, fun j x => (p₁ j x).1, fun j x => (p₂ j x).1, Finset.mul_sum, Bool.not_true]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine glob hf he hF hn u v false C.dual (fun a => swapKernel₂ (k₁ a)) (fun a => swapKernel₂ (k₂ a)) _ _ hμ hD (TermwiseIntegrationLemmas.kap_neg hκ)
      (fun a => (dual K n hn _ (ex a).1).1) (fun a => (dual K n hn _ (ex a).2).1) (fun a => ?_) (fun a => ?_) fun a z y hz' hy' => ?_
    · exact (hA a 1).2.2.2
    · exact (hA a 0).2.2.2
    obtain ⟨𝒦₁, 𝒦₂, f₁, f₂, e⟩ := fam a
    obtain ⟨w, g, hw⟩ := wt_eq (v := v) C.dual (fun x => d.κ (-x)) z y
    obtain ⟨s₁, r₁, p₁⟩ := ph a 1 z hz'
    obtain ⟨s₂, r₂, p₂⟩ := ph a 0 y hy'
    have aw : ∀ z : G K n, cp v z.2 = 1 → cp v (LongWeylInvTranspose z * (finitePlaceEmbeddingGL v (SymplecticTransfer.Jn n _))⁻¹).2 = 1 := fun z h => by
      have e : cp v (LongWeylInvTranspose z).2 = SymplecticTransfer.Jn n _ * SymplecticTransfer.invTranspose (cp v z.2) := RankinSelbergTheory.LocalIntegrandEulerProduct.cp_Jg_mul_iT v z
      have o : SymplecticTransfer.invTranspose (1 : GLv (Fin n) v) = 1 := Units.ext (by simp [SymplecticTransfer.invTranspose])
      rw [Prod.snd_mul, map_mul, e, h, o, mul_one, Prod.snd_inv, map_inv, AutomorphicRepresentationsGL.Loc.cp_jF_snd, mul_inv_cancel]
    have := congrArg (w * r₁ * r₂ * ·) (loc _ _ f₁ f₂ _ _ (aw y hy') (aw z hz') g).2
    simp only [mul_zero, ← integral_const_mul] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have d₁ : ∀ a z y, WW false (swapKernel₂ (k₁ a)) z y = WW true (k₁ a) (LongWeylInvTranspose y) (LongWeylInvTranspose z) := fun a => (dual K n hn _ (ex a).1).2 true
    have d₂ : ∀ a z y, WW true (swapKernel₂ (k₂ a)) z y = WW false (k₂ a) (LongWeylInvTranspose y) (LongWeylInvTranspose z) := fun a => (dual K n hn _ (ex a).2).2 false
    simp only [FoldedKernelIntegrand, hw, Bool.not_false, d₁, d₂, longWeylInvTranspose_mul_localInclusion]
    simp only [fun j => (e j).1, fun j => (e j).2, fun j x => (p₁ j x).2, fun j x => (p₂ j x).2,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
end CyclicBaseChange.E.S
end
end
