import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.SpectralPairing
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
section
open NumberField MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.SquareIntegrabilityConverse
open CyclicBaseChange.V
section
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

theorem rightTranslate_one_apply (φ : GK K n → ℂ) : rt (1 : GK K n) φ = φ := by
  funext g; simp [rt]

theorem l2e_of {k : Type} [Field k] [TopologicalSpace k] {c c' : GL (Fin n) k → ℂ} (κ : ℂ) (h : ∀ x, c x = κ * c' x)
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
  refine ⟨D.i ⟨φ, mem⟩, fun h => φ0 (D.inj (by rw [h, map_zero])), l2e_of (c' := fun g => ∫ y, ψ (y.out⁻¹ * j₀ g) * star (ψ y.out⁻¹) ∂μ) κ⁻¹ (fun h => ?_) L⟩
  have m := m' φ cb (j₀ h) 1
  simp only [φe, mul_one, map_one, rightTranslate_one_apply, hj] at m
  rw [m, inv_mul_cancel_left₀ κ0, ← D.eqv, ip]
end
theorem coe : Coe := fun hU hM K _ _ π f h of => by
  obtain ⟨⟨m, p⟩, m0, u⟩ := π
  obtain ⟨n, pos, φ, c⟩ := f
  obtain rfl : n = m := h
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have B := RamanujanSelberg.isoB K n e he
  have sat : ∀ {ψ : RamanujanSelberg.G K n → ℂ}, (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ a) →
      ∀ᶠ v in cofinite, RamanujanSelberg.Sat v ψ (RamanujanSelberg.satR p v) := fun h => (h.and of.2).mono fun v x => x.1 _ x.2
  exact ⟨fun w hw ⟨ψ, c', s, l⟩ D => coe_gen hU hM pos u c' (sat s) _ (AutomorphicRepresentationsGL.jR ⟨w, hw⟩) e he (B.2.2.1 ⟨w, hw⟩) l D,
    fun w hw ⟨ψ, c', s, l⟩ D => coe_gen hU hM pos u c' (sat s) _ (AutomorphicRepresentationsGL.jC ⟨w, hw⟩) e he (B.2.2.2.1 ⟨w, hw⟩) l D⟩
section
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

end
theorem convI_of (hv : ∀ (𝕜 : Type) [RCLike 𝕜], SmallLowerBlockVolume 𝕜 ∧ Hold 𝕜 ∧ KFiniteCoefficientDecay 𝕜 ∧ LanglandsLimitAgainstDecay 𝕜 ∧ Zer 𝕜) (hh : HilbertModelExists) (hu : InvariantProbMeasureUnique)
    (hm : Mem) : ArchimedeanTemperedConverse := fun K _ _ π f of => by
  have hc := coe hu hm K π f of.1 of
  obtain ⟨⟨m, p⟩, m0, u⟩ := π
  obtain ⟨hR, hC⟩ := hh K m p m0 u
  exact ⟨fun w hw t => have ⟨D⟩ := hR ⟨w, hw⟩; expR (hv ℝ) m0 u ⟨w, hw⟩ D (hc.1 w hw t D),
    fun w hw t => have ⟨D⟩ := hC ⟨w, hw⟩; expC (hv ℂ) m0 u ⟨w, hw⟩ D (hc.2 w hw t D)⟩
end ArchimedeanWeilGroup.SquareIntegrabilityConverse
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
theorem uniq {K : Type} [Field K] [NumberField K] {n : ℕ} (π π' : Cusp K (Fin n)) (n0 : 0 < n)
    (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
namespace CuspidalMembership
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open CuspFormSpectralPairing SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem claim (π : Cusp K (Fin n)) (ψ : G K n → ℂ) (e : G K n ≃ₜ* GK K n) (hn : 0 < n) (hU : π.Unitary) (he : IsAdelicModelComparison e)
    (hs : ∀ᶠ v in cofinite, Sat v ψ (satR π v)) (hφ : Cb fun g => ψ (e.symm g)) {s : ℂ} (s0 : s.re = 0)
    (hc : ∀ (t : ℝ) g, ψ (e.symm (scA (aI t) * g)) = Complex.exp (s * t) * ψ (e.symm g))
    {μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D} (hμ : μ.IsHaarMeasure) (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ)
    (cL : MemLp (res1 fun g => ψ (e.symm g)) 2 (μ.restrict D))
    {σ' : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)} (hσ : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ') {ψ₀} (m : ψ₀ ∈ σ')
    (ne : ∫ g in D, (res1 fun g => ψ (e.symm g)) g * conj (ψ₀ g) ∂μ ≠ 0) : σ'.map (CuspFormSpectralPairing.upS s) = π.1 := by
  obtain ⟨-, hjF, -, -, -, -⟩ := isoB K n e he
  obtain ⟨φ, hφd⟩ : ∃ φ : GK K n → ℂ, φ = fun g => ψ (e.symm g) := ⟨_, rfl⟩
  rw [← hφd] at hφ cL ne
  have hc' : (fun g => φ (e g)) = ψ := funext fun g => by rw [hφd]; exact congrArg ψ (e.symm_apply_apply g)
  have cen := centralExponent_map_twistedExtension (K := K) hn s σ'
  have hσ' : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D ((σ'.map (CuspFormSpectralPairing.upS s)).map res1) := (map_restrict_map_twistedExtension s σ').symm ▸ hσ
  let π' : Cusp K (Fin n) := ⟨σ'.map (CuspFormSpectralPairing.upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩
  have hPr : PairsWithCuspidal φ π' μ D := ⟨hμ, hD, hσ', s, s0, cen, fun f hf t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    simp only [Pi.smul_apply, smul_eq_mul, hφd, hc]; ring⟩
  obtain ⟨ψ₁, h₁, hne⟩ : ∃ ψ₁ ∈ π'.fin, ipK μ D φ ψ₁ ≠ 0 :=
    fin_ne (K := K) π' cen hμ hD hσ' cL (ψ₀ := CuspFormSpectralPairing.upS s ψ₀) ⟨_, m, rfl⟩ (by rw [CuspFormSpectralPairing.restrict_twistedExtension]; exact ne)
  have hL : ∀ u a, Sat u ψ a → satR π' u = a := by
    obtain ⟨B, hS, hB⟩ := spec2 K n _ π' μ D hn hφ hPr
    have hex : ∃ φ ∈ π'.fin, B _ φ ≠ 0 := ⟨ψ₁, h₁, by rw [hB ψ₁ h₁.1]; exact hne⟩
    refine fun u a ha => ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n ψ π' u ⟨fun v hv => ?_, fun τ l hI => ?_⟩).1 a ha).2
    · have key : ∀ k g, φ (e g * finitePlaceEmbeddingGL v k) = ψ (g * finitePlaceEmbedding v k) := fun k g => by
        rw [← hjF v k, ← map_mul]; exact congrFun hc' _
      have hset : {k | rt (finitePlaceEmbeddingGL v k) φ = φ} = {k | ∀ g, ψ (g * finitePlaceEmbedding v k) = ψ g} := by
        ext k
        constructor
        · intro h g
          exact (key k g).symm.trans ((congrFun h (e g)).trans (congrFun hc' g))
        · intro h
          funext x
          obtain ⟨g, rfl⟩ := e.surjective x
          exact (key k g).trans ((h g).trans (congrFun hc' g).symm)
      obtain ⟨y, hy, hA⟩ := finV K n _ π' B v hS hex (by rw [hset]; exact hv)
      refine ⟨y, hy, fun ι _ c g h => hA ι c g ?_⟩
      funext x
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Finset.sum_apply, Pi.zero_apply, ← h x]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (key (g i) x)
    · obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π' (jAll K n π') τ
      have hIA : HasInfCharProductModel τ φ l := (infE isoB K n e _ τ l he).1 (by rw [hc']; exact hI)
      exact (pairedInfCharTransfer_holds capCalc weak smFam smT K n _ π' B 𝕜 j l (π'.inf τ) hS hex hj ((hi _ _).1 hIA)
        fun ψ hψ => (hi _ _).1 (fin_inf K n π' ψ hψ τ)).symm
  have u : π' = π := ArchimedeanWeilGroup.uniq π' π hn (by
    filter_upwards [hs] with u h
    exact hL u _ h)
  exact congrArg Subtype.val u
end CuspidalMembership
open CyclicBaseChange
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa
theorem mem : CyclicBaseChange.V.Mem := fun K _ _ n π ψ e hn hU he hψ hs => by
  have hφ : RamanujanSelberg.Cb (fun g => ψ (e.symm g)) := RamanujanSelberg.isoC RamanujanSelberg.isoB K n e _ he (by
    have : (fun g => (fun g => ψ (e.symm g)) (e g)) = ψ := funext fun g => congrArg ψ (e.symm_apply_apply g)
    rw [this]; exact hψ)
  obtain ⟨s, s0, hc⟩ := RamanujanSelberg.CuspFormSpectralPairing.cen_s hφ
  obtain ⟨-, μ, D, hμ, hD, hπ⟩ := π.2
  have : μ.IsHaarMeasure := hμ
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  obtain ⟨φ, hφd⟩ : ∃ φ : RamanujanSelberg.GK K n → ℂ, φ = fun g => ψ (e.symm g) := ⟨_, rfl⟩
  have c1 : Continuous (res1 φ) := (hφd ▸ hφ).cont.comp continuous_subtype_val
  have cL : MemLp (res1 φ) 2 (μ.restrict D) := by
    obtain ⟨C, hC⟩ := (hφd ▸ hφ : RamanujanSelberg.Cb φ).bdd
    exact MemLp.of_bound c1.aestronglyMeasurable C (.of_forall fun g => hC g.1)
  have cA : res1 φ ∈ SymplecticTransfer.C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D := ⟨c1, fun γ hγ g => by
    obtain ⟨γ', e'⟩ := hγ
    show φ (γ.1 * g.1) = φ g.1
    rw [show γ.1 = rationalToAdelicGL₄ K _ γ' from e'.symm]; exact (hφd ▸ hφ : RamanujanSelberg.Cb φ).inv _ _, cL, (hφd ▸ hφ : RamanujanSelberg.Cb φ).cusp⟩
  have up : φ = RamanujanSelberg.CuspFormSpectralPairing.upS s (res1 φ) := funext fun g => by
    rw [RamanujanSelberg.CuspFormSpectralPairing.twistedExtension_apply]
    have := hc (AutomorphicRepresentationsGL.tG g) (AutomorphicRepresentationsGL.pj g).1
    rw [AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj] at this
    rw [hφd]; exact this
  have h0 : res1 φ ≠ 0 := fun e' => (hφd ▸ hφ : RamanujanSelberg.Cb φ).ne (by
    rw [up, e', map_zero])
  have cl := fun (σ' : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)) (hσ : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ') ψ₀ (m : ψ₀ ∈ σ') ne =>
    CuspidalMembership.claim π ψ e hn hU he hs hφ s0 hc hμ hD (hφd ▸ cL) hσ m (hφd ▸ ne)
  have mem : res1 φ ∈ π.1.map res1 := V.CuspidalRepresentationMembership.key hD Γ1_fin hf sm cA h0 fun σ' hσ nσ ψ₀ m => by
    by_contra ne
    exact nσ (by rw [← cl σ' hσ ψ₀ m ne, RamanujanSelberg.CuspFormSpectralPairing.map_restrict_map_twistedExtension])
  have e₂ := cl _ hπ (res1 φ) mem (V.CuspidalRepresentationMembership.integral_mul_conj_ne_zero hD cA h0)
  show (fun g => ψ (e.symm g)) ∈ π.1
  rw [← hφd, up, ← e₂]
  exact ⟨_, mem, rfl⟩
theorem convI : CyclicBaseChange.V.ArchimedeanTemperedConverse := SquareIntegrabilityConverse.convI_of (fun 𝕜 _ => ⟨CyclicBaseChange.V.smallLowerBlockVolume_holds 𝕜, CyclicBaseChange.V.hold 𝕜, CyclicBaseChange.V.kFiniteCoefficientDecay_holds 𝕜, CyclicBaseChange.V.langlandsLimitAgainstDecay_holds 𝕜, CyclicBaseChange.V.zer 𝕜⟩) CyclicBaseChange.V.hilEx CyclicBaseChange.V.invariantProbMeasureUnique_holds ArchimedeanWeilGroup.mem
end ArchimedeanWeilGroup
end
end
