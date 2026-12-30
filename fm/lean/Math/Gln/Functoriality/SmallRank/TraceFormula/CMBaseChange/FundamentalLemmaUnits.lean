import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.InfinitePlaces
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.UnitElements
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
open scoped NumberField Topology Classical
open Matrix Filter Polynomial MeasureTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (GA RP CP)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.R.Unit
open SimpleTraceFormula SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext Good)
open SimpleTraceFormula.Desc (nrm_tw nrm_succ nrm_zero)
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
theorem cjT (b : CMBaseChangeDatum σ m n T N wI) {T₁ N₁ : Finset (Pl F)} (b₁ : CMBaseChangeDatum σ m n T₁ N₁ wI) (u : T₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) (k : Fin (m + 1)) :
    mapGLSymm (b₁.ιT u k) (cp (b₁.wT u k) (b.θS x).1) = mapGLSymm (b₁.ιT u (k + 1)) (cp (b₁.wT u (k + 1)) x.1) := by
  have h1 := b.θ_S x
  have h2 := b₁.L_T (AutomorphicRepresentationsGL.cjE σ.toRingEquiv ((1, x.1) : GA L (Fin n))) u k
  have h3 := b₁.cj ((1, x.1) : GA L (Fin n))
  have h4 := b₁.L_T ((1, x.1) : GA L (Fin n)) u (k + 1)
  rw [← h1] at h2 h3
  change cp (b₁.wT u k) (b.θS x).1 = _ at h2
  change cp (b₁.wT u (k + 1)) x.1 = _ at h4
  rw [h2, h4, h3]
  simp only [mapGL_symm_mapGL]
theorem cjN (b : CMBaseChangeDatum σ m n T N wI) {T₁ N₁ : Finset (Pl F)} (b₁ : CMBaseChangeDatum σ m n T₁ N₁ wI) (u : N₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) :
    cp (b₁.w u) (b.θS x).1 = (b₁.le u).θ n (cp (b₁.w u) x.1) := by
  have h1 := b.θ_S x
  have h2 := b₁.L_N (AutomorphicRepresentationsGL.cjE σ.toRingEquiv ((1, x.1) : GA L (Fin n))) u
  have h3 := b₁.cj ((1, x.1) : GA L (Fin n))
  have h4 := b₁.L_N ((1, x.1) : GA L (Fin n)) u
  rw [← h1] at h2 h3
  change _ = cp (b₁.w u) (b.θS x).1 at h2
  change _ = cp (b₁.w u) x.1 at h4
  rw [← h2, ← h4, h3]
theorem cm_nonempty_localData_of_unramified [IsTotallyReal F] [IsTotallyComplex L] [IsGalois F L] (hm : m = 1) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) (hn : 0 < n) (hW : IsInfinitePlaceMatching wI)
    (b : CMBaseChangeDatum σ m n T N wI) (u : Pl F) (hU : Unram L u) : Nonempty (PlacesAboveData n (m + 1) b.jS b.θS u) := by
  have hp : (m + 1).Prime := by rw [hm]; exact Nat.prime_two
  obtain ⟨-, -, -, -, hq, hbc⟩ := UnitaryWhittaker.R.lf F L σ m n wI hm hd ho hn hW
  by_cases hs : Splits L u
  · obtain ⟨b₁⟩ := hbc {u} ∅ (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hs) (by simp)
    let u₀ : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    exact ⟨pkT hn (b₁.ιT u₀) (fun k => (b₁.ιT_ext u₀ k).1) (fun k => (b₁.ιT_ext u₀ k).2.1) (fun y ι h => b₁.wT_all u₀ y ι h)
      (cjT b b₁ u₀) (fun g k => b.j_S g u _ _ (b₁.ιT_ext u₀ k).1)⟩
  · obtain ⟨b₁⟩ := hbc ∅ {u} (by simp) (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hs)
    let u₀ : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    have hq' : SymplecticTransfer.qv (b₁.w u₀) = SymplecticTransfer.qv u ^ (m + 1) := by
      have := hq _ u _ (b₁.le_ext u₀) hU
      rwa [if_neg hs] at this
    exact ⟨inertPlaceData (b₁.le u₀) hp hq' hn (b₁.le_ext u₀) (fun y ι h => b₁.w_uniq u₀ y ι h) (cjN b b₁ u₀)
      (fun g => b.j_S g u _ _ (b₁.le_ext u₀))⟩
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
include A
open SimpleTraceFormula.Unit.GluedBaseChangeData in
theorem om' (hAP : AdelicToriProperties) (hn : 0 < n) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n SL)) (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) :
    0 < μ.real (IntegralSubgroupAwayFromS n S) ∧ 0 < μ'.real (IntegralSubgroupAwayFromS n SL) ∧
      OrbitalIntegralsMatch jS θS d μ μ' (HasRegularRationalCharpoly _) (μ'.real (IntegralSubgroupAwayFromS n SL) / μ.real (IntegralSubgroupAwayFromS n S) : ℝ) (one SL) (one S) := by
  have := A.sF.lgS S
  have := A.sL.lgS SL
  have := A.sF.uhS S μ hμ
  have := A.sL.uhS SL μ' hμ'
  have hKc := isCompact_integralSubgroupAwayFromS A.sF S
  have hKo := isOpen_integralSubgroupAwayFromS A.sF S
  have hKc' := isCompact_integralSubgroupAwayFromS A.sL SL
  have hKo' := isOpen_integralSubgroupAwayFromS A.sL SL
  have pos : ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) [m.IsHaarMeasure]
      (K : Subgroup G), IsCompact (K : Set G) → IsOpen (K : Set G) → 0 < m.real K := fun m _ K h1 h2 =>
    ENNReal.toReal_pos (h2.measure_pos m ⟨1, one_mem K⟩).ne' h1.measure_lt_top.ne
  refine ⟨pos μ _ hKc hKo, pos μ' _ hKc' hKo', fun γ hγ => ⟨fun δ h1 h2 ν hν => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · obtain ⟨hS, hG, -, comm, hprp, commF⟩ := A.reg hAP hn hγ
    by_cases hY : ∃ g₀, g₀⁻¹ * γ * g₀ ∈ IntegralSubgroupAwayFromS n S
    · obtain ⟨g₀, hg₀⟩ := hY
      obtain ⟨d', e1, e2, e3⟩ := A.exist_d hg₀
      obtain ⟨-, tp2⟩ := A.tp hAP hn
      obtain ⟨-, cd, -⟩ := tp2 γ hγ d' e1 e2
      obtain ⟨k, hk1, hk2⟩ := A.hilbert90_twistedConj_of_norm_eq hn γ hS hG e1 e2 h1 h2
      have ck : ∀ t ∈ ElementCentralizer γ, Commute k (jS t) := fun t ht => comm _ (Subgroup.mem_centralizer_singleton_iff.2 hk1.eq) _
        (Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht]))
      have hB := SimpleTraceFormula.omB _ _ μ' jS A.θm (one SL) γ d' k ν A.inclusion_isClosedEmbedding θS.continuous A.θj_g (A.sL.one_locConstCompact SL).1.continuous
        (isClosed_Cz_of_t2Space γ) commF hν cd ck
      have hA := SimpleTraceFormula.omA _ _ μ μ' jS A.θm (IntegralSubgroupAwayFromS n S) (IntegralSubgroupAwayFromS n SL) (one S) (one SL) γ d' ν A.inclusion_isClosedEmbedding θS.continuous hKc hKo hKc' hKo' A.jS_mem_KS_iff
        A.θj_g one_eq one_eq (isClosed_Cz_of_t2Space γ) commF hν hprp cd (A.twisted_conj_integral_iff e2 e3)
      rw [hk2]
      exact hB.trans hA
    · have z1 : ∀ x : FiniteAdelicGLAwayFrom₂ n SL, one SL ((θS x)⁻¹ * δ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        intro hq
        have := A.norm_mem_integralSubgroupAwayFromS hq d
        rw [A.nrm_tw', h2] at this
        exact hY (A.conj_g γ x this)
      have z2 : ∀ x : FiniteAdelicGLAwayFrom₂ n S, one S ((id x)⁻¹ * γ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        exact fun h => hY ⟨x, h⟩
      simp only [TwistedOrbitalIntegral₂, z1, z2, integral_zero, mul_zero]
  · have hg' : g⁻¹ * γ * g ∈ IntegralSubgroupAwayFromS n S := by
      by_contra h
      exact hg (by rw [one_eq, if_neg h])
    obtain ⟨d', e1, e2, -⟩ := A.exist_d hg'
    exact ⟨d', e1, e2⟩
omit A in
theorem awayCompactVolume_eq_measureReal {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) : kS μ = μ.real (IntegralSubgroupAwayFromS n S) := by
  unfold kS
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, one_eq, SetLike.mem_coe]
  split_ifs with h <;> simp [h]
end
end UnitaryWhittaker.R.Unit
namespace UnitaryWhittaker.R
open SimpleTraceFormula.Unit UnitaryWhittaker.R.Unit
theorem unit : CMUnitFundamentalLemma := fun F L _ _ _ _ _ _ _ _ σ m n wI hm hd ho hn hW T N b hU => by
  obtain ⟨h1, h2, -, -, -, -⟩ := UnitaryWhittaker.R.lf F L σ m n wI hm hd ho hn hW
  let A : GluedBaseChangeData b.jS b.θS (m + 1) :=
    { sF := SimpleTraceFormula.soft F n
      sL := SimpleTraceFormula.soft L n
      pk := fun u hu => (cm_nonempty_localData_of_unramified hm hd ho hn hW b u (hU u hu)).some
      up := h1
      un := h2
      SLi := b.SL_iff
      jc := b.j_S }
  refine ⟨A.tp SimpleTraceFormula.AP_holds hn, fun μ μ' hμ hμ' => ?_⟩
  rw [awayCompactVolume_eq_measureReal, awayCompactVolume_eq_measureReal]
  obtain ⟨p1, p2, p3⟩ := om' A SimpleTraceFormula.AP_holds hn μ μ' hμ hμ'
  exact ⟨p1, p2, p3⟩
end UnitaryWhittaker.R
