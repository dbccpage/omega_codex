import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
import Gln.Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.SegmentLemmas
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.JacquetEigenvalues
open RamanujanSelberg RamanujanSelberg.UnipotentHeckeOperator RamanujanSelberg.CompletionIsometryTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
theorem norm_uEigenvalue_le_of_jacquetExponentBound (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v)) (hsm : SymplecticTransfer.Smooth ρ.π) {t : ℝ}
    (hJ : JacquetExponentBound₂ ρ t) (i : ℕ) (c : ℂ) (hi : 0 < i) (hin : i < n) (h : IsUOperatorEigenvalue ρ i c) :
    ‖c‖ ≤ √(q v) ^ (i * (n - i)) * q v ^ ((i : ℝ) * t) := by
  obtain ⟨y, hy0, hfix, ϖ, hϖ, hU⟩ := h
  have hq0 : (0 : ℝ) < q v := SymplecticTransfer.residueCard_pos₃ v
  by_cases hc : c = 0
  · subst hc
    simp only [norm_zero]
    have := Real.rpow_pos_of_pos hq0 ((i : ℝ) * t)
    positivity
  obtain ⟨hcard, hun, hO, ⟨hfin, hrep⟩, -⟩ := GT.locF K v
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hb₀ : GT.Reps fun b : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) b.out := hrep
  have hb := reps_pi (P := Blk n i) hb₀
  have hA : RadicalContractionRelations (uni : (Blk n i → Fv K v) → GLv (Fin n) v) (blockScalarDiagonal i ϖ) ϖ := ⟨uni_add, uni_zero, blockScalarDiagonal_mul_unipotentOfBlock ϖ⟩
  have hu := GT.PrincipalSeriesHeckeU.UM_completion_of_locF GT.locF K v
  have hϖ' : GT.Unif ϖ := (hun ϖ).2.2 hϖ
  have hNF : IsFixedByIntegralRadical ρ uni y := fun x hx => hfix fun p => ⟨x p, ((hO _).1).1 (hx p)⟩
  have hU' : ContractingOperatorEnd ρ uni (blockScalarDiagonal i ϖ) (fun (f : Blk n i → 𝓞 K ⧸ v.asIdeal) p => algebraMap (𝓞 K) (Fv K v) (f p).out) y = c • y := by
    rw [contractingOperatorEnd_apply, ← hU, finsum_eq_sum_of_fintype]
  have hsm' : ∀ ξ : ρ.Y, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Blk n i → Fv K v, (∀ p, ‖t p‖ < ε) → ρ.π (uni t) ξ = ξ := fun ξ =>
    ball_of_open (hsm ξ) uni_cont (by simp [uni_zero])
  have hnm : y ∉ JacquetModuleKernel ρ i := not_mem hA hu hb hϖ' hsm' hy0 hNF hc hU'
  have hJ' := hJ i hi hin ϖ hϖ y _ hnm (mod_W hb hU')
  have hC : ((Fintype.card (Blk n i → 𝓞 K ⧸ v.asIdeal) : ℕ) : ℂ) = ((q v ^ (i * (n - i)) : ℝ) : ℂ) := by
    rw [Fintype.card_fun, card_blk hin.le, hcard _ _ hb₀]
    simp [q]
  rw [hC, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hJ'
  have hs : 0 < √(q v) ^ (i * (n - i)) := pow_pos (Real.sqrt_pos.2 hq0) _
  have hss : q v ^ (i * (n - i)) = √(q v) ^ (i * (n - i)) * √(q v) ^ (i * (n - i)) := by
    rw [← mul_pow, Real.mul_self_sqrt hq0.le]
  rw [hss] at hJ'
  have h3 : ‖c‖ / (√(q v) ^ (i * (n - i)) * √(q v) ^ (i * (n - i))) * √(q v) ^ (i * (n - i)) =
      ‖c‖ / √(q v) ^ (i * (n - i)) := by
    field_simp
  rw [h3] at hJ'
  exact (div_le_iff₀' hs).1 hJ'
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ}
  {c : Fv K v ≃+* Fv L w} {t : ℝ}
theorem jacquetExponentBound_of_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : IsIsomorphicRep ρ ρ') (s : JacquetExponentBound₂ ρ t) : JacquetExponentBound₂ ρ' t := by
  obtain ⟨e, he⟩ := e
  have he' : ∀ g y, e.symm (ρ'.π g y) = ρ.π g (e.symm y) := fun g y => e.injective (by simp [he])
  intro i i0 i1 ϖ hϖ y a hy ha
  exact s i i0 i1 ϖ hϖ (e.symm y) a (fun z => hy (by simpa using map_mem_jacquetModuleKernel_of_intertwining e he z))
    (by simpa [he'] using map_mem_jacquetModuleKernel_of_intertwining e.symm he' ha)
theorem jacquetExponentBound_pullback (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : JacquetExponentBound₂ ρ t) : JacquetExponentBound₂ (pull c ρ) t := by
  intro i i0 i1 ϖ hϖ y a hy ha
  have := s i i0 i1 _ (unif_map h hϖ) y a (by rwa [jacquetModuleKernel_pullback] at hy) (by
    rw [jacquetModuleKernel_pullback] at ha
    rwa [← gm_dia_eq_dia_map])
  have q : RamanujanSelberg.q v = RamanujanSelberg.q w := h.q
  rwa [q]
end
theorem exists_transport_jacquetExponentBound {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ} (π : Cusp K (Fin n))
    (hu : π.Unitary) : ∃ π' : Cusp k (Fin n), π'.Unitary ∧ ∀ v t, JacquetExponentBound₂ (π'.loc (plE σ v)) t → JacquetExponentBound₂ (π.loc v) t := by
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  refine ⟨π', unit_tr σ hu e, fun v t h => ?_⟩
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
  have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  exact (both (P := fun ρ => JacquetExponentBound₂ ρ t) (Q := fun ρ => JacquetExponentBound₂ ρ t) (fun _ _ => jacquetExponentBound_of_iso) (fun _ _ => jacquetExponentBound_of_iso)
    (fun _ => jacquetExponentBound_pullback tp) (fun _ => jacquetExponentBound_pullback tp.symm) I).1 h
end CyclicBaseChange.JacquetEigenvalues
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace JacquetEigenvalues
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx nx_twc_eq_add)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open CMBaseChange (sg isobaricSegments)
theorem jacquetExponentBound_local_of_unitary (I : AutomorphicTensorProduct.In) (tg : TGx) (b : BoundTowardsRamanujanAE) (x : ExponentDictionary) (tc : FinitePlaceExponentLeOfAE) {k : Fld} [NumberField k] (hT : IsTotallyRealOrCM₂ k) {n : ℕ}
    (π : Cusp k (Fin n)) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl k) : JacquetExponentBound₂ (π.loc v) (1 / 2 - 1 / (2 * (n / 2 : ℕ))) := by
  by_cases n2 : 2 ≤ n
  swap
  · intro i i0 i1
    omega
  have n0 : 0 < n := by omega
  obtain ⟨c, hc, -⟩ := tg k hT
  let ρ : CF k := cf π n0
  have hB : ExponentBoundAE {ρ} (1 / 2 - 1 / (2 * (n / 2 : ℕ))) := b k c hc ρ hu n2
  have top := tc k hT ρ v _ hu hB
  have dx := (x k ρ v hu).2.1
  have s : IsUnlinkedSegmentProduct (localComponentClass π v) (sg (localComponentClass π v)) := CMBaseChange.isUnlinkedSegmentProduct_localComponentClass I ρ v
  have g := (LocalHarmonicAnalysis.locAll.1 k _ π v).1.1
  have du := isDual_conj_of_unitary (x := ptV k v) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc hu (LocalHarmonicAnalysis.locAll.1 k _ π v).1)
  have hlo : ∀ p ∈ sg (localComponentClass π v), -(1 / 2 - 1 / (2 * (n / 2 : ℕ)) : ℝ) ≤ nx p.1 := fun p m => by
    have m2 := hermitian_segments_symmetric n0 g du s m
    have e : nx (tw (nu _ (-(2 * nx p.1 : ℝ))) p.1) = -nx p.1 := by
      rw [show (-((2 * nx p.1 : ℝ) : ℂ)) = ((-(2 * nx p.1) : ℝ) : ℂ) by push_cast; rfl, AutomorphicTensorProduct.tw_re, nx_twc_eq_add (s.cu p m).pos]
      ring
    have := top (-nx p.1) ((dx _).2 ⟨_, by rw [CMBaseChange.isobaricSegments_singleton]; exact m2, e⟩)
    linarith
  exact jacquetExponentBound_of_forall_le g _ fun μ y μ0 H => LocalHarmonicAnalysis.GeometricLemma.JacquetEigenvalues.mul_sum_le_of_XE_of_segments (x := ptV k v) n0 g s hlo μ0 H
end JacquetEigenvalues
open RamanujanSelberg JacquetEigenvalues in
theorem boundU (I : AutomorphicTensorProduct.In) (tg : TGx) (b : BoundTowardsRamanujanAE) (x : ExponentDictionary) (tc : FinitePlaceExponentLeOfAE) : HeckeUEigenvalueBound := fun F _ _ hF f v i c hi hin hE => by
  let ι : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  have n2 : NumberField ι.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ ι.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  obtain ⟨π, hU, hl⟩ := down F f
  have ue := (linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds F f.n f.φ π v hl).2.2 i c hE
  obtain ⟨π', hu', hJ⟩ := exists_transport_jacquetExponentBound s.symm π hU
  exact norm_uEigenvalue_le_of_jacquetExponentBound F f.n v _ (satakeLocalComponentProperties_holds F f.n π v).1.1 (hJ v _ (jacquetExponentBound_local_of_unitary I tg b x tc hT π' hu' _)) i c hi hin ue
end CyclicBaseChange
end
end
