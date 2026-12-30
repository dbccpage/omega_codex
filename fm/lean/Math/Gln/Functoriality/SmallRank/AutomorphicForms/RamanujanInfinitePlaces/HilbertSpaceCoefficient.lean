import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
section
open NumberField MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V
namespace GlobalToHilbertCoefficient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open RamanujanSelberg (GLFin GK L2e ipK)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem uniq (hU : InvariantProbMeasureUnique) (μ μ' : Measure (RamanujanSelberg.G K n ⧸ RamanujanSelberg.RationalTimesCentre K n)) (p : IsProbabilityMeasure μ)
    (p' : IsProbabilityMeasure μ') (i : SMulInvariantMeasure (RamanujanSelberg.G K n) _ μ)
    (i' : SMulInvariantMeasure (RamanujanSelberg.G K n) _ μ') : μ = μ' := by
  obtain ⟨e, -⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have : LocallyCompactSpace (RamanujanSelberg.G K n) := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : BorelSpace (RamanujanSelberg.G K n ⧸ RamanujanSelberg.RationalTimesCentre K n) := ⟨rfl⟩
  exact hU (RamanujanSelberg.G K n) (RamanujanSelberg.RationalTimesCentre K n) μ μ' p p' i i'

theorem rightTranslate_one₈ (φ : GK K n → ℂ) : rt (1 : GK K n) φ = φ := by
  funext g; simp [rt]

theorem almostSquareIntegrable_of_memLp {k : Type} [Field k] [TopologicalSpace k] {c c' : GL (Fin n) k → ℂ} (κ : ℂ) (h : ∀ x, c x = κ * c' x)
    (L : ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p →
      MemLp (fun x => c' x.1) (ENNReal.ofReal p) ν) : L2e c := by
  intro ν hν q hq
  have e : (fun x : (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker => c x.1) = fun x => κ * c' x.1 := funext fun x => h x.1
  rw [e]
  exact (L ν hν q hq).const_mul κ

theorem coe_gen (hU : InvariantProbMeasureUnique) (hM : Mem) {π : Cusp K (Fin n)} (n0 : 0 < n) (hu : π.Unitary) {ψ : RamanujanSelberg.G K n → ℂ}
    (c : RamanujanSelberg.IsCuspForm ψ) (s : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v ψ (RamanujanSelberg.satR π v)) (j₀ : GLFin n 𝕜 →* RamanujanSelberg.G K n)
    (j : GLFin n 𝕜 →* GK K n) (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (hj : ∀ h, e (j₀ h) = j h)
    (hL : RamanujanSelberg.HasAlmostSquareIntegrableCoefficient j₀ ψ) (D : ArchimedeanHilbertRepresentation π j) : ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ := by
  have mem : (fun g => ψ (e.symm g)) ∈ π.1 := hM K n π ψ e n0 hu he c s
  set φ : GK K n → ℂ := fun g => ψ (e.symm g) with hφ
  have φe : ∀ g, φ (e g) = ψ g := fun g => by simp [hφ]
  have φ0 : (⟨φ, mem⟩ : π.1) ≠ 0 := fun h => c.ne (by
    funext g
    have := congrArg (fun a : π.1 => a.1 (e g)) h
    simpa [φe] using this)
  have cb : RamanujanSelberg.Cb φ := RamanujanSelberg.isoC RamanujanSelberg.isoB K n e φ he (by
    have : (fun g => φ (e g)) = ψ := funext φe
    simpa [this] using c)
  obtain ⟨μ₁, Dm, hμ, hD, ip⟩ := D.ip
  obtain ⟨μ', κ, κ0, p', i', m'⟩ := RamanujanSelberg.quotientMeasurePeterssonProduct_holds RamanujanSelberg.isoB K n e μ₁ Dm n0 he hμ hD
  obtain ⟨μ, p, i, L⟩ := hL
  obtain rfl := uniq hU μ μ' p p' i i'
  refine ⟨D.i ⟨φ, mem⟩, fun h => φ0 (D.inj (by rw [h, map_zero])), almostSquareIntegrable_of_memLp (c' := fun g => ∫ y, ψ (y.out⁻¹ * j₀ g) * star (ψ y.out⁻¹) ∂μ) κ⁻¹ (fun h => ?_) L⟩
  have m := m' φ cb (j₀ h) 1
  simp only [φe, mul_one, map_one, rightTranslate_one₈, hj] at m
  rw [m, inv_mul_cancel_left₀ κ0, ← D.eqv, ip]
end GlobalToHilbertCoefficient
end CyclicBaseChange.V
end
end
section
open NumberField MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V
theorem coe : Coe := fun hU hM K _ _ π f h of => by
  obtain ⟨⟨m, p⟩, m0, u⟩ := π
  obtain ⟨n, pos, φ, c⟩ := f
  obtain rfl : n = m := h
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have B := RamanujanSelberg.isoB K n e he
  have sat : ∀ {ψ : RamanujanSelberg.G K n → ℂ}, (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ a) →
      ∀ᶠ v in cofinite, RamanujanSelberg.Sat v ψ (RamanujanSelberg.satR p v) := fun h => (h.and of.2).mono fun v x => x.1 _ x.2
  exact ⟨fun w hw ⟨ψ, c', s, l⟩ D => GlobalToHilbertCoefficient.coe_gen hU hM pos u c' (sat s) _ (AutomorphicRepresentationsGL.jR ⟨w, hw⟩) e he (B.2.2.1 ⟨w, hw⟩) l D,
    fun w hw ⟨ψ, c', s, l⟩ D => GlobalToHilbertCoefficient.coe_gen hU hM pos u c' (sat s) _ (AutomorphicRepresentationsGL.jC ⟨w, hw⟩) e he (B.2.2.2.1 ⟨w, hw⟩) l D⟩
namespace GlobalToHilbertCoefficient
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors RankinSelbergTheory.UnitaryExponents
open RamanujanSelberg (L2e)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem nu0 {𝕜 : Type} [RCLike 𝕜] (hv : SmallLowerBlockVolume 𝕜 ∧ Hold 𝕜 ∧ KFiniteCoefficientDecay 𝕜 ∧ LanglandsLimitAgainstDecay 𝕜 ∧ Zer 𝕜) {π : Cusp K (Fin n)} (n0 : 0 < n)
    {j : RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK K n} (D : ArchimedeanHilbertRepresentation π j) (h : ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ)
    {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ} {P S} (A : Adm χ ν P S) (s : sj n ν = 0) (m : Maps j P π.1) : ν = 0 := by
  obtain ⟨V, H, Ab, Lz, Z⟩ := hv
  obtain ⟨x, x0, l⟩ := h
  obtain ⟨x₀, a, d⟩ := H V n D.R x x0 l
  obtain ⟨u, u0, k, dd⟩ := Ab n D.R x₀ n0 D.auxiliaryProperty₄ a d
  exact Z Lz K n π j D u u0 k dd χ ν P S A s m

theorem expR (hv : SmallLowerBlockVolume ℝ ∧ Hold ℝ ∧ KFiniteCoefficientDecay ℝ ∧ LanglandsLimitAgainstDecay ℝ ∧ Zer ℝ) {π : Cusp K (Fin n)} (n0 : 0 < n) (hu : π.Unitary)
    (w : RP K) (D : ArchimedeanHilbertRepresentation π (jR w)) (h : ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ) :
    ∀ a ∈ π.parR w, a.2 = 0 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨β, a, ε, a0, a1, e, m⟩ := (((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).1 _).2 rfl
  obtain ⟨S, A⟩ := admissible_real ext Lr.inv n β a ε a0 a1
  have s0 := cen_sum A (jR w) (V := π.1) (fun z => (ω.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
    (fun φ h z g => by rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) m
  have z := nu0 hv n0 D h A s0 m
  intro y hy
  rw [e] at hy
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨c, rfl⟩ := β.surj i
  exact congrFun z c

theorem expC (hv : SmallLowerBlockVolume ℂ ∧ Hold ℂ ∧ KFiniteCoefficientDecay ℂ ∧ LanglandsLimitAgainstDecay ℂ ∧ Zer ℂ) {π : Cusp K (Fin n)} (n0 : 0 < n) (hu : π.Unitary)
    (w : CP K) (D : ArchimedeanHilbertRepresentation π (jC w)) (h : ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ) :
    ∀ a ∈ π.parC w, a.2.re = 0 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨a, a1, e, m⟩ := (((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).1 _).2 rfl
  rw [span_principalSeriesKFinite] at m
  have A := admissible_principalSeries_complex (fun i => (a i).1) (fun i => (a i).2) a1
  have s0 := cen_sum A (jC w) (V := π.1) (fun z => (ω.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
    (fun φ h z g => by rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) m
  have z := nu0 hv n0 D h A s0 m
  intro y hy
  rw [e] at hy
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
  exact congrFun z i

theorem halfR {π : Cusp K (Fin n)} {w : InfinitePlace K} (hw : w.IsReal) (h : ∀ a ∈ π.parR ⟨w, hw⟩, a.2 = 0) :
    ∀ z ∈ π.inf w.embedding, ∃ m : ℤ, 2 * z.re = m := by
  have hm : InfinitePlace.mk w.embedding = w := InfinitePlace.mk_embedding w
  have h' : (InfinitePlace.mk w.embedding).IsReal := by rw [hm]; exact hw
  have es : (⟨_, h'⟩ : RP K) = ⟨w, hw⟩ := Subtype.ext hm
  intro z hz
  rw [Cusp.inf, dif_pos h', es] at hz
  simp only [pz, restrictRealParameterToComplex, Multiset.mem_map, Multiset.mem_bind] at hz
  obtain ⟨b, ⟨⟨r, x⟩, ha, hb⟩, rfl⟩ := hz
  have a0 : x = 0 := h _ ha
  subst a0
  rcases r with c | c
  · simp at hb
    subst hb
    exact ⟨0, by simp⟩
  · simp at hb
    rcases hb with rfl | rfl
    · exact ⟨(c.1 : ℕ), by simp; ring⟩
    · exact ⟨-(c.1 : ℕ), by simp; ring⟩

theorem halfC {π : Cusp K (Fin n)} {w : InfinitePlace K} (hw : w.IsComplex) (h : ∀ a ∈ π.parC ⟨w, hw⟩, a.2.re = 0) :
    ∀ z ∈ π.inf w.embedding, ∃ m : ℤ, 2 * z.re = m := by
  have hm : InfinitePlace.mk w.embedding = w := InfinitePlace.mk_embedding w
  have h' : (InfinitePlace.mk w.embedding).IsComplex := by rw [hm]; exact hw
  have hn : ¬ (InfinitePlace.mk w.embedding).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 h'
  have es : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hn⟩ : CP K) = ⟨w, hw⟩ := Subtype.ext hm
  intro z hz
  rw [Cusp.inf, dif_neg hn, if_pos (by rw [hm]), es] at hz
  simp only [pz, Multiset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨a.1, by simp [h a ha]; ring⟩
end GlobalToHilbertCoefficient
theorem archimedeanTemperedConverse_holds (hv : ∀ (𝕜 : Type) [RCLike 𝕜], SmallLowerBlockVolume 𝕜 ∧ Hold 𝕜 ∧ KFiniteCoefficientDecay 𝕜 ∧ LanglandsLimitAgainstDecay 𝕜 ∧ Zer 𝕜) (hh : HilbertModelExists) (hu : InvariantProbMeasureUnique)
    (hm : Mem) : ArchimedeanTemperedConverse := fun K _ _ π f of => by
  have hc := coe hu hm K π f of.1 of
  obtain ⟨⟨m, p⟩, m0, u⟩ := π
  obtain ⟨hR, hC⟩ := hh K m p m0 u
  exact ⟨fun w hw t => have ⟨D⟩ := hR ⟨w, hw⟩; GlobalToHilbertCoefficient.expR (hv ℝ) m0 u ⟨w, hw⟩ D (hc.1 w hw t D),
    fun w hw t => have ⟨D⟩ := hC ⟨w, hw⟩; GlobalToHilbertCoefficient.expC (hv ℂ) m0 u ⟨w, hw⟩ D (hc.2 w hw t D)⟩
theorem cuspFormT4_of_convI_quarter_oneL2 (c : ArchimedeanTemperedConverse) (q : CyclicBaseChange.Quarter) (o : CyclicBaseChange.TemperedOfTemperedAtOnePlace) : CuspFormTheorems.T4 := fun F _ _ hF f hE => by
  refine ⟨o F hF f hE, ?_⟩
  intro ht v a hs z hz
  obtain ⟨π, n, s, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨f', n', s', i'⟩ := RamanujanSelberg.up F π
  have of : RamanujanSelberg.IsVectorOf₂ f π := ⟨n.symm, hE.mono fun v ⟨a, h⟩ => by rw [(s v a h).2]; exact h⟩
  have t : ∃ τ, CyclicBaseChange.IsTemperedAtInfinitePlace τ f'.φ := by
    rcases ht with ⟨w, hw, t⟩ | ⟨w, hw, t⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfR hw ((c F π f of).1 w hw t)⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfC hw ((c F π f of).2 w hw t)⟩
  have h' : RamanujanSelberg.Sat v f'.φ a := by
    obtain ⟨p, e⟩ := s v a hs
    rw [← e]; exact s' v p
  exact q F hF f' (.inr t) v a h' z hz
end CyclicBaseChange.V
end
end
