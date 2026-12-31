import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.CompatibleDecompositions
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.FundamentalLemmaUnits
open scoped NumberField Topology Classical
open Matrix Filter Polynomial MeasureTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (GA RP CP)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.M.Unit
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext Good)
open SimpleTraceFormula.Desc (nrm_tw nrm_succ nrm_zero)
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
theorem cjT (b : QuadraticBaseChangeDatum₂ σ m n T N wI) {T₁ N₁ : Finset (Pl F)} (b₁ : QuadraticBaseChangeDatum₂ σ m n T₁ N₁ wI) (u : T₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) (k : Fin (m + 1)) :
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
theorem cjN (b : QuadraticBaseChangeDatum₂ σ m n T N wI) {T₁ N₁ : Finset (Pl F)} (b₁ : QuadraticBaseChangeDatum₂ σ m n T₁ N₁ wI) (u : N₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) :
    cp (b₁.w u) (b.θS x).1 = (b₁.le u).θ n (cp (b₁.w u) x.1) := by
  have h1 := b.θ_S x
  have h2 := b₁.L_N (AutomorphicRepresentationsGL.cjE σ.toRingEquiv ((1, x.1) : GA L (Fin n))) u
  have h3 := b₁.cj ((1, x.1) : GA L (Fin n))
  have h4 := b₁.L_N ((1, x.1) : GA L (Fin n)) u
  rw [← h1] at h2 h3
  change _ = cp (b₁.w u) (b.θS x).1 at h2
  change _ = cp (b₁.w u) x.1 at h4
  rw [← h2, ← h4, h3]
theorem quadratic_nonempty_localData_of_unramified [IsTotallyComplex L] [IsGalois F L] (hm : m = 1) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) (hn : 0 < n) (hW : IsArchimedeanInclusion wI)
    (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (u : Pl F) (hU : Unram L u) : Nonempty (PlacesAboveData n (m + 1) b.jS b.θS u) := by
  have hp : (m + 1).Prime := by rw [hm]; exact Nat.prime_two
  obtain ⟨-, -, -, -, hq, hbc⟩ := UnitaryWhittaker.M.lf F L σ m n wI hm hd ho hn hW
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
theorem kS_eq_measureReal {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) : kS μ = μ.real (IntegralSubgroupAwayFromS n S) := by
  unfold kS
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, SimpleTraceFormula.Unit.one_eq, SetLike.mem_coe]
  split_ifs with h <;> simp [h]
end UnitaryWhittaker.M.Unit
namespace UnitaryWhittaker.M
open SimpleTraceFormula.Unit UnitaryWhittaker.M.Unit
theorem unit : QuadraticUnitFundamentalLemma := fun F L _ _ _ _ _ _ _ σ m n wI hm hd ho hn hW T N b hU => by
  obtain ⟨h1, h2, -, -, -, -⟩ := UnitaryWhittaker.M.lf F L σ m n wI hm hd ho hn hW
  let A : GluedBaseChangeData b.jS b.θS (m + 1) :=
    { sF := SimpleTraceFormula.soft F n
      sL := SimpleTraceFormula.soft L n
      pk := fun u hu => (quadratic_nonempty_localData_of_unramified hm hd ho hn hW b u (hU u hu)).some
      up := h1
      un := h2
      SLi := b.SL_iff
      jc := b.j_S }
  refine ⟨A.tp SimpleTraceFormula.AP_holds hn, fun μ μ' hμ hμ' => ?_⟩
  rw [kS_eq_measureReal, kS_eq_measureReal]
  obtain ⟨p1, p2, p3⟩ := UnitaryWhittaker.R.Unit.om' A SimpleTraceFormula.AP_holds hn μ μ' hμ hμ'
  exact ⟨p1, p2, p3⟩
end UnitaryWhittaker.M
