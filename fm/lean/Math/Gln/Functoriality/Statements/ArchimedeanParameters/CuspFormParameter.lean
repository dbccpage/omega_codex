import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormWellDefined
import Gln.Functoriality.Statements.ArchimedeanExactness.UnitarySumLift
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Gln.Functoriality.Statements.ArchimedeanExactness.SymmetricPowerRecursion
import Gln.Functoriality.Statements.ArchimedeanParameters.CombinedStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.Converse
import Gln.Functoriality.Statements.ArchimedeanExactness.AlmostAllUnramified
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.StrongMultiplicityOne
section
open NumberField Matrix Complex Filter
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.CuspFormReciprocityLink
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepComparison (IsFiniteVectorModuleOf)
open RamanujanSelberg (GK GLFin IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex)
open ArchimedeanWeilGroup.ArchStandardModuleDictionary (ex_co)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem sat_uniq {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) :
    a = b := by
  obtain ⟨-, -, ⟨ϖ, hϖ⟩, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  refine RamanujanSelberg.HeckeCosetSatake.vieta (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have q0 : RamanujanSelberg.q v ≠ 0 := by
    simpa [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff] using v.ne_bot
  have q : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < RamanujanSelberg.q v := lt_of_le_of_ne (Nat.cast_nonneg _) q0.symm
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have e1 := mul_right_cancel₀ hg e
  have e2 := mul_left_cancel₀ (by exact pow_ne_zero _ q) e1
  exact e2

theorem sat_of {π : Cusp K (Fin n)} {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (he : IsAdelicModelComparison e) {ψ : GK K n → ℂ} (hψ : ψ ∈ π.fin) {v : RamanujanSelberg.Pl K}
    (hf : RamanujanSelberg.FiniteVectorLocalAveraging.IsFixedByIntegralGL v ψ) (hs : (π.loc v).Sph) {c : Multiset ℂ} (hc : c = RamanujanSelberg.satR π v) (hn : c.card = n) :
    RamanujanSelberg.Sat v (ψ ∘ e) c := by
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hsph.1 hs
  refine ⟨hn, fun k hk' g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (hf k (hK ▸ hk')) (e g)
  · have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ hf ϖ hϖ i hi (e g)
    rw [hc, hsat α hα]
    simp only [RamanujanSelberg.hecke, Function.comp, map_mul, hjF]
    exact h

theorem maps_iff (hM : CyclicBaseChange.V.Mem) (hF : AutomorphicRepresentation.FormLink) (hn : 0 < n) {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (he : IsAdelicModelComparison e) {ρ : AutomorphicRepresentation.Rep K n}
    {π : Cusp K (Fin n)} (hOf : IsFiniteVectorModuleOf e ρ π) (hc : ρ.Cuspidal) (hu : ρ.Unitary) {φ : RamanujanSelberg.G K n → ℂ} (h0 : φ ≠ 0)
    (hs : ∀ᶠ v in cofinite, ∃ c, RamanujanSelberg.Sat v φ c ∧ ρ.HasSatakeParameters v c) {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n)
    (hQ : ∀ Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop, AutomorphicRepComparison.AtI Q → Q 𝕜 (e.toMulEquiv.toMonoidHom.comp j))
    (P : Submodule ℂ (GLFin n 𝕜 → ℂ)) (hP : IsGK P) :
    ArchimedeanLanglandsParameter.Maps j (P : Set (GLFin n 𝕜 → ℂ)) (ArchimedeanLanglandsParameter.CuspidalRepresentationSpace φ) ↔ ρ.Receives j (P : Set (GLFin n 𝕜 → ℂ)) := by
  obtain ⟨-, hV, hUn, -, -, hSat, hRc⟩ := AutomorphicRepComparison.ofR K n e he hn ρ π hOf
  have hKU : ∀ k : GLFin n 𝕜, k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := AutomorphicRepComparison.e0 K n e he
    exact h 𝕜
  have hW := hc.2.1
  constructor
  · rintro ⟨T, ⟨f0, hf0, t0⟩, hT⟩
    refine (hRc 𝕜 j P hP hQ).2 ⟨LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T, fun f hf => ⟨?_, fun k hk => ?_, fun X g => ?_⟩, f0, hf0, ?_⟩
    · rcases (hT f hf).1 with z | ⟨hcf, hsf⟩
      · have : (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T) f = 0 := by
          simp [z]
        rw [this]; exact Submodule.zero_mem _
      · refine hM K n π (T f) e hn (hUn.1 hu) he hcf ?_
        filter_upwards [hs, hsf] with v ⟨c, c1, c2⟩ ⟨a, a1, a2⟩
        rw [((hSat v c).1 c2).2, ← sat_uniq h0 a1 c1]
        exact a2
    · funext g
      have := (hT f hf).2.1 k ((hKU k).2 hk) (e.symm g)
      show T (fun h => f (h * k)) (e.symm g) = T f (e.symm (g * e (j k)))
      rw [this, map_mul, e.symm_apply_apply]
    · have := (hT f hf).2.2 X (e.symm g)
      have c : (fun t : ℝ => (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T) f (g * e (j (matrixExpGL X t)))) =
          fun t : ℝ => T f (e.symm g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) := by
        funext t
        show T f (e.symm (g * e (j (matrixExpGL X t)))) = _
        rw [map_mul, e.symm_apply_apply]; rfl
      show HasDerivAt (fun t : ℝ => (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T) f (g * e (j (matrixExpGL X t)))) _ 0
      rw [c]
      exact this
    · intro z
      refine t0 (funext fun g => ?_)
      have := congrFun z (e g)
      simpa [LinearMap.funLeft] using this
  · rintro ⟨T, ⟨f0, hf0, t0⟩, hT⟩
    rw [hW] at t0 hT
    have hJ : RamanujanSelberg.JOk (e.toMulEquiv.toMonoidHom.comp j) π := by
      obtain ⟨ja, jb⟩ := RamanujanSelberg.jAll K n π
      exact hQ (fun 𝕜 _ j => RamanujanSelberg.JOk j π) ⟨ja, jb⟩
    have hform : ∀ f ∈ P, ∃ ψ ∈ π.fin, ψ ∘ e = T f := fun f hf => by
      have : T f ∈ (ρ.V : Set (AutomorphicRepresentation.AdelicFunction K n)) := (hT f hf).1
      rw [hV] at this
      obtain ⟨ψ, h1, h2⟩ := this
      exact ⟨ψ, h1, h2⟩
    refine ⟨T, ⟨f0, hf0, by simpa using t0⟩, fun f hf => ⟨?_, fun k hk g => ?_, fun X g => ?_⟩⟩
    · by_cases z : T f = 0
      · exact Or.inl z
      · refine Or.inr ⟨(hF K |>.1 n ρ hc hu).1 _ (hT f hf).1 z, ?_⟩
        obtain ⟨ψ, h1, h2⟩ := hform f hf
        filter_upwards [hs, RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π h1] with v ⟨c, c1, c2⟩ fx
        obtain ⟨sp, sr⟩ := (hSat v c).1 c2
        refine ⟨c, c1, ?_⟩
        rw [← h2]
        exact sat_of he h1 fx sp sr.symm c2.1
    · have := (hT f hf).2.1 k hk
      have := congrFun (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 this)) g
      exact this
    · have q := congrFun (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hT f hf).2.2 X))) g
      obtain ⟨ψ, h1, h2⟩ := hform f hf
      have d := AutomorphicRepComparison.IsFiniteVectorModuleOf.diff_of hJ h1 X (e g)
      have c : (fun t : ℝ => T f (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) =
          fun t : ℝ => ψ (e g * (e.toMulEquiv.toMonoidHom.comp j) (matrixExpGL X t)) := by
        funext t
        rw [← h2]
        show ψ (e _) = _
        rw [map_mul]; rfl
      rw [c]
      refine (d.hasDerivAt).congr_deriv ?_
      rw [← c]
      exact q.symm
theorem unr_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* RamanujanSelberg.G K n} {P : Set (GLFin n 𝕜 → ℂ)} {φ : RamanujanSelberg.G K n → ℂ}
    (h : ArchimedeanLanglandsParameter.Maps j P (ArchimedeanLanglandsParameter.CuspidalRepresentationSpace φ)) : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φ a := by
  obtain ⟨T, ⟨f, hf, t⟩, hT⟩ := h
  rcases (hT f hf).1 with z | ⟨-, z⟩
  · exact absurd z t
  · exact z.mono fun v ⟨a, h1, _⟩ => ⟨a, h1⟩
theorem rec_re {V : Type} [AddCommMonoid V] [Module ℂ V] (τ : K →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V) (φ : RamanujanSelberg.G K n → ℂ)
    (h : (InfinitePlace.mk τ).IsReal) :
    ArchimedeanLanglandsParameter.Rec τ φ a ↔ ArchimedeanLanglandsParameter.IsRealParameterOf (fun P => ArchimedeanLanglandsParameter.Maps (RamanujanSelberg.infinitePlaceEmbedding _ (ringEquivRealOfIsReal h)) P (ArchimedeanLanglandsParameter.CuspidalRepresentationSpace φ)) a := by
  refine ⟨fun H => H.1 _, fun H => ⟨fun E => ?_, fun E _ _ => (no_real_complex (ringEquivRealOfIsReal h) E).elim⟩⟩
  rwa [real_unique E (ringEquivRealOfIsReal h)]
theorem rec_co {V : Type} [AddCommMonoid V] [Module ℂ V] (τ : K →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V) (φ : RamanujanSelberg.G K n → ℂ)
    (E : (InfinitePlace.mk τ).Completion ≃+* ℂ) (cE : Continuous E) (hE : ∀ y : K, E (algebraMap K _ y) = τ y) :
    ArchimedeanLanglandsParameter.Rec τ φ a ↔ ArchimedeanLanglandsParameter.IsComplexParameterOf (fun P => ArchimedeanLanglandsParameter.Maps (RamanujanSelberg.infinitePlaceEmbedding _ E) P (ArchimedeanLanglandsParameter.CuspidalRepresentationSpace φ)) a := by
  refine ⟨fun H => H.2 _ cE hE, fun H => ⟨fun b => (no_real_complex b E).elim, fun b cb hb => ?_⟩⟩
  rwa [complex_unique _ b E cb cE (fun x => (hb x).trans (hE x).symm)]
theorem rec_iff (hM : CyclicBaseChange.V.Mem) (h : ArchimedeanWeilGroupFacts) (hF : AutomorphicRepresentation.FormLink) (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (h0 : φ ≠ 0) (ρ : AutomorphicRepresentation.Rep K n)
    (hc : ρ.Cuspidal) (hu : ρ.Unitary) (hs : ∀ᶠ v in cofinite, ∃ c, RamanujanSelberg.Sat v φ c ∧ ρ.HasSatakeParameters v c) (τ : K →+* ℂ)
    (a : ArchimedeanLanglandsParameter.Par τ n) : ArchimedeanLanglandsParameter.Rec τ φ a ↔ ρ.RecAt τ a := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨π, hOf⟩ := AutomorphicRepComparison.dnR K n e he ρ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA⟩ := AutomorphicRepComparison.e0 K n e he
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · rw [ArchimedeanWeilGroup.ArchStandardModuleDictionary.recAt_re _ _ _ hR, rec_re _ _ _ hR, (h.w3 K τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR),
      (h.w3 K τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR)]
    refine exists_congr fun φ' => and_congr_left fun _ => ?_
    refine exists_congr fun β => exists_congr fun a' => exists_congr fun ε => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    have gk : IsGK (realStandardModule β a' ε) := by rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
    exact maps_iff hM hF hn he hOf hc hu h0 hs _ (fun Q hQ => (((hA Q).2 hQ) _).1 _) _ gk
  · obtain ⟨E, cE, hE, -⟩ := ex_co (n := n) he τ hR
    have hR' : ¬ ComplexEmbedding.IsReal τ := fun q => hR (InfinitePlace.isReal_mk_iff.2 q)
    rw [ArchimedeanWeilGroup.ArchStandardModuleDictionary.recAt_co _ _ _ E cE hE, rec_co _ _ _ E cE hE, (h.w3 K τ _ a n).2 hR', (h.w3 K τ _ a n).2 hR']
    refine exists_congr fun φ' => and_congr_left fun _ => ?_
    refine exists_congr fun a' => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact maps_iff hM hF hn he hOf hc hu h0 hs _ (fun Q hQ => (((hA Q).2 hQ) _).2 _ cE) _ AutomorphicRepresentationsGL.Loc.isGK_span_prin
end ArchimedeanWeilGroup.CuspFormReciprocityLink
namespace ArchimedeanWeilGroup
open CuspFormReciprocityLink
theorem vLink (hM : CyclicBaseChange.V.Mem) (h : ArchimedeanWeilGroupFacts) (hF : AutomorphicRepresentation.FormLink) : CuspFormParameterEqRepParameter := by
  intro F _ _ f
  refine ⟨fun hu => ?_, fun τ a H => ?_, fun π hc hu hs τ a => rec_iff hM h hF f.pos f.cusp.ne π hc hu hs τ a⟩
  · obtain ⟨π, hc, hu', hs⟩ := (hF F).2 f
    exact ⟨π, hc, hu', hu.mono fun v ⟨a, ha⟩ => ⟨a, ha, hs v a ha⟩⟩
  · obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F f.n
    by_cases hR : (InfinitePlace.mk τ).IsReal
    · obtain ⟨b, l, u, ee, x, -, -, -, m⟩ := H.1 (ringEquivRealOfIsReal hR)
      exact unr_of m
    · obtain ⟨E, cE, hE, -⟩ := ArchimedeanWeilGroup.ArchStandardModuleDictionary.ex_co (n := f.n) he τ hR
      obtain ⟨b, l, u, -, m⟩ := H.2 E cE hE
      exact unr_of m
end ArchimedeanWeilGroup
end
end
section
open NumberField Complex Filter Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ReciprocityWellDefinedData
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepComparison (famC InfPar MatchI)
open AdmissibleField.In (atEm)
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (GK IsAdelicModelComparison)
open ArchimedeanWeilGroup.ReciprocityPlaceSetup
open ArchimedeanWeilGroup.ReciprocityRepEigenvalues
variable {F : Type} [Field F] [NumberField F]

theorem data (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (ht : TrS) (hv : CuspFormParameterEqRepParameter) (f : RamanujanSelberg.Form F) (hu : SolubleTowers.IsAlmostEverywhereUnramifiedForm f) (τ : F →+* ℂ) :
    ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (e : RamanujanSelberg.G F f.n ≃ₜ* GK F f.n) (π : Cusp F (Fin f.n)) (π' : Cusp k (Fin f.n)),
      IsAdelicModelComparison e ∧ π.Unitary ∧ (∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π v)) ∧
      (∀ a : ArchimedeanLanglandsParameter.Par τ f.n, ArchimedeanLanglandsParameter.Rec τ f.φ a ↔ InfPar (τ.comp σ.toRingHom) a (famC π')) ∧
      MatchI σ (famC π') π.parR π.parC ∧ atEm (famC π') (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ ∧
      (atEm (famC π') (τ.comp σ.toRingHom)).card = f.n := by
  obtain ⟨v1, -, v3⟩ := hv F f
  obtain ⟨ρ, c0, u0, s0⟩ := v1 hu
  obtain ⟨k, hk, σ, e, π, π', he, hU, hS, hR, hM, hC⟩ := setup hd hm ht ρ c0 u0
  refine ⟨k, hk, σ, e, π, π', he, hU, ?_, fun a => (v3 ρ c0 u0 s0 τ a).trans (hR τ a), hM, ?_, hC _⟩
  · filter_upwards [s0] with v ⟨c, c1, c2⟩
    rw [((hS v c).1 c2).2]
    exact c1
  · rw [hM.2 τ]
    exact cusp_parameter_at_embedding_eq_parE π τ

end ArchimedeanWeilGroup.ReciprocityWellDefinedData
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open ArchimedeanWeilGroup.ReciprocityWellDefinedData ArchimedeanWeilGroup.ReciprocityPlaceSetup ArchimedeanWeilGroup.ReciprocityRepEigenvalues
theorem wellDef (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (ht : TrS) (hc : CenInf) (hv : CuspFormParameterEqRepParameter) (hM : CyclicBaseChange.V.Mem) (hI : CyclicBaseChange.V.ArchimedeanTemperedConverse) :
    ArchimedeanLanglandsParameter.WellDef := by
  intro F _ _ f τ
  refine ⟨fun hu => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨k, hk, σ, e, π, π', he, hU, hs, hR, hX, hA, hN⟩ := data hd hm ht hv f hu τ
    have := hk
    obtain ⟨a, ha⟩ := (hd.ex k F τ (τ.comp σ.toRingHom) f.n (AutomorphicRepComparison.famC π') (real_iff σ τ)).1 hN
    refine ⟨⟨a, (hR a).2 ha⟩, fun hT => ?_⟩
    obtain ⟨-, hr, hx, -⟩ := hT
    have hc' := hI F ⟨⟨f.n, π⟩, f.pos, hU⟩ f ⟨rfl, hs⟩
    have hp := parE_re_eq_zero_of_parR_of_parC π (fun w => hc'.1 w.1 w.2 (hr w.1 w.2)) (fun w => hc'.2 w.1 w.2 (hx w.1 w.2)) τ
    have e2 := ((hd.ex k F τ (τ.comp σ.toRingHom) f.n (AutomorphicRepComparison.famC π') (real_iff σ τ)).2 a ha).2.1 0
    obtain ⟨b, l, s, hW, h0⟩ := e2.2 (by rw [hA]; exact hp)
    exact ⟨a, b, l, s, (hR a).2 ha, hW, h0⟩
  · have hu : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := (hv F f).2.1 τ ρ hρ
    obtain ⟨k, hk, σ, e, π, π', he, hU, hs, hR, hX, hA, hN⟩ := data hd hm ht hv f hu τ
    have := hk
    have ha := (hR ρ).1 hρ
    obtain ⟨x1, -, x3⟩ := (hd.ex k F τ (τ.comp σ.toRingHom) f.n (AutomorphicRepComparison.famC π') (real_iff σ τ)).2 ρ ha
    refine ⟨fun ρ' => (hR ρ').trans (x1 ρ'), fun b l u hW => ⟨fun a => ?_, fun m hi => ?_⟩, ?_, ?_⟩
    · have e3 := x3 b l u hW
      rw [hA] at e3
      exact par_small π f.pos hU τ (l a, u a) (by rw [e3]; exact Multiset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩)
    · have e3 := x3 b l u hW
      rw [hA] at e3
      rw [inf_of f π hs hi]
      exact inf_map π e3
    · intro E x y c hy hg
      have hr := isReal_of E
      have hτ : IsRealEmbedding τ := InfinitePlace.isReal_mk_iff.1 hr
      have hr' := (real_iff σ τ).1 hτ
      have e1 : (AutomorphicRepComparison.famC π').re ⟨_, hr'⟩ = π.parR ⟨_, hr⟩ := hX.1 ⟨_, hr⟩ ⟨_, hr'⟩ rfl
      have cl := ha.1 hr'
      rw [e1] at cl
      rw [(h.w4d F τ f.n ρ).1 hτ _ cl x]
      exact (det_R hc hM f he π hU hs E x.1 (ArchimedeanWeilGroup.WeilGroupStructure.cases τ x) y c hy hg).symm
    · intro E cE hE x y c hx hg
      have hr := not_real_of E
      have hτ : ¬ IsRealEmbedding τ := fun q => hr (InfinitePlace.isReal_mk_iff.2 q)
      have cl := ha.2 fun q => hτ ((real_iff σ τ).2 q)
      rw [hA] at cl
      rw [(h.w4d F τ f.n ρ).2 hτ _ cl x]
      exact (det_C hc hM f he π hU hs E cE hE x.1 y c hx hg).symm
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Complex Filter Representation
open scoped Classical DirectSum Quaternion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.DualArtinExactness
open ArchimedeanLanglandsParameter (W Rec IsParameterOfIsobaricSum UnitaryCuspidalSum)
open RamanujanSelberg (Form RealIsobaricSum)
open ArchimedeanWeilGroup.WeakRelationFormalLift
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

def contragredientGaloisRep (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ where
  toFun g := ⟨(r g⁻¹).valᵀ, (r g).valᵀ,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [Matrix.transpose_mul])

theorem contragredientGaloisRep_val (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (g) : (contragredientGaloisRep r g).val = (r g⁻¹).valᵀ := rfl

theorem continuous_contragredientGaloisRep {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (hr : Continuous r) : Continuous (contragredientGaloisRep r) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val.comp (hr.comp continuous_inv)).matrix_transpose
  · exact (Units.continuous_val.comp hr).matrix_transpose

variable {τ : F →+* ℂ}

theorem cls_of (d : W τ →* Gal(AlgebraicClosure F/F)) (hd : ∀ (x : W τ) (z : ℂ), x.1.val = z → d x = 1)
    (s : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (c : (Quaternion ℝ)ˣ → ℂ) (hc : ∀ x : W τ, Matrix.trace (s (d x)).val = c x.1) :
    Cls ((ArtinSatoTate.rep s).comp d) c := by
  refine ⟨⟨Fin N, inferInstance, Pi.basisFun ℂ _, 0, 0, fun x z a hx => ?_⟩, fun x => ?_⟩
  · have : ArtinSatoTate.rep s (d x) = 1 := by rw [hd x z hx, map_one]
    show ArtinSatoTate.rep s (d x) _ = _
    rw [this]
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  · rw [← hc]
    exact Matrix.trace_toLin'_eq _

variable (ι : AlgebraicClosure F →+* ℂ) (d : W (ι.comp (algebraMap F _)) →* Gal(AlgebraicClosure F/F))

theorem d_one (hd : ∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) (x : W (ι.comp (algebraMap F _))) (z : ℂ)
    (hx : x.1.val = z) : d x = 1 := by
  have z0 : z ≠ 0 := fun e => x.1.ne_zero (by rw [hx, e]; simp)
  refine AlgEquiv.ext fun y => ?_
  have h := hd x y
  rw [hx, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul] at h
  have h' : ι (d x y) * z = z * ι y := Complex.ext (congrArg (fun q : ℍ => q.re) h) (congrArg (fun q : ℍ => q.imI) h)
  rw [mul_comm z] at h'
  exact ι.injective (mul_right_cancel₀ z0 h')

theorem inC_mul_self {F : Type} [Field F] {τ : F →+* ℂ} (x : W τ) : InC (x * x).1 := by
  have e : (x * x).1.val = x.1.val * x.1.val := rfl
  rcases ArchimedeanWeilGroup.WeilGroupStructure.cases τ x with h | h
  · obtain ⟨h1, h2⟩ := h
    constructor <;> rw [e] <;> simp [h1, h2]
  · obtain ⟨h1, h2⟩ := h
    constructor <;> rw [e] <;> simp [h1, h2]

theorem d_sq (hd : ∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) (x : W (ι.comp (algebraMap F _))) : (d x)⁻¹ = d x := by
  obtain ⟨z, hz, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC (inC_mul_self x)
  have : d (x * x) = 1 := d_one ι d hd _ z (by simp [hz])
  rw [map_mul] at this
  exact inv_eq_of_mul_eq_one_left this

theorem dual_equiv (h : ArchimedeanWeilGroupFacts) (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ)
    (hd : ∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) :
    Nonempty (Representation.Equiv ((ArtinSatoTate.rep (contragredientGaloisRep r)).comp d) ((ArtinSatoTate.rep r).comp d)) := by
  let c : (Quaternion ℝ)ˣ → ℂ := fun y => if q : y ∈ W (ι.comp (algebraMap F _)) then Matrix.trace (r (d ⟨y, q⟩)).val else 0
  have hc : ∀ x : W (ι.comp (algebraMap F _)), Matrix.trace (r (d x)).val = c x.1 := fun x => by simp [c, x.2]
  refine h.w2 F _ _ _ _ _ c (cls_of d (d_one ι d hd) _ c fun x => ?_) (cls_of d (d_one ι d hd) _ c hc)
  rw [← hc, contragredientGaloisRep_val, Matrix.trace_transpose, d_sq ι d hd]

theorem unr_of {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} {f : Form F} (hW : ArchimedeanLanglandsParameter.IsWeakArtinLift r f) : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := by
  filter_upwards [hW] with v hv
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  exact ⟨_, hv Φ.P Φ.σ.1 Φ.prime Φ.lies.over.symm Φ.frob⟩

theorem art (h : ArchimedeanWeilGroupFacts) (hG : ArchimedeanLanglandsParameter.ExactGal F) (hv : CuspFormParameterEqRepParameter) (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (f : Form F)
    (hr : Continuous r) (hW : ArchimedeanLanglandsParameter.IsWeakArtinLift r f) : ArchimedeanLanglandsParameter.ArtinMatchesAtInfinity r f := by
  intro ι d hd
  obtain ⟨π, c1, c2, c3, c4⟩ := form_rep hv f (unr_of hW)
  let S : UnitaryCuspidalSum F := ⟨1, fun _ => f.n, fun _ => π, fun _ => ⟨c1, c2⟩⟩
  have hS : S.IsWeakMatchOfGaloisRep (contragredientGaloisRep r) := by
    filter_upwards [hW, c3] with v a b P g hP hu hf
    refine ⟨fun _ => _, fun _ => b _ (a P g hP hu hf), ?_⟩
    have e : (contragredientGaloisRep r g⁻¹).val = (r g).valᵀ := by rw [contragredientGaloisRep_val, inv_inv]
    rw [e, Matrix.charpoly_transpose]
    show _ = ∑ i : Fin 1, _
    simp
  obtain ⟨a, ha, ⟨e⟩⟩ := hG S N (contragredientGaloisRep r) (continuous_contragredientGaloisRep hr) hS ι d hd
  obtain ⟨E⟩ := dual_equiv ι d h r hd
  let a' : Fin 1 → Representation ℂ (W (ι.comp (algebraMap F _))) (Fin f.n → ℂ) := a
  have e' : Representation.Equiv ((ArtinSatoTate.rep (contragredientGaloisRep r)).comp d) (directSum (V := fun _ => Fin f.n → ℂ) a') := e
  exact rec_tr (((oneEquiv a').symm.trans e'.symm).trans E) ((c4 _ (a' 0)).2 (ha 0))
end ArchimedeanWeilGroup.DualArtinExactness
end
end
section
open NumberField Matrix Complex Filter Representation
open scoped Classical DirectSum Quaternion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.FunctorialExactness
open ArchimedeanLanglandsParameter (W Rec IsParameterOfIsobaricSum UnitaryCuspidalSum FormTemperedAtEmbedding WellDef)
open RamanujanSelberg (Form RealIsobaricSum)
open ArchimedeanWeilGroup.WeakRelationFormalLift ArchimedeanWeilGroup.DualArtinExactness
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem tensor_parameter_of_weak_tensor (hT : ArchimedeanLanglandsParameter.TensorExactAtInfinity F) (hv : CuspFormParameterEqRepParameter) (hw : WellDef) (f f' : Form F) (S : RealIsobaricSum F) (τ : F →+* ℂ) (hs : S.Unitary)
    (hW : ArchimedeanLanglandsParameter.IsWeakTensorProduct f f' S) (hb : FormTemperedAtEmbedding f τ ∨ FormTemperedAtEmbedding f' τ) : ArchimedeanLanglandsParameter.TensorMatchesAtInfinity f f' S τ := by
  intro ρ ρ' h1 h2
  have u1 : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := by
    filter_upwards [hW] with v hc
    obtain ⟨a, a', s, s', -⟩ := hc
    exact ⟨a, s⟩
  have u2 : SolubleTowers.IsAlmostEverywhereUnramifiedForm f' := by
    filter_upwards [hW] with v hc
    obtain ⟨a, a', s, s', -⟩ := hc
    exact ⟨a', s'⟩
  obtain ⟨π, c1, c2, c3, c4⟩ := form_rep hv f u1
  obtain ⟨π', d1, d2, d3, d4⟩ := form_rep hv f' u2
  obtain ⟨T, t1, t2⟩ := lift hv S hs (by
    filter_upwards [hW] with v hc
    obtain ⟨a, a', s, s', e⟩ := hc
    exact ⟨_, e⟩)
  refine t2 τ _ (hT T _ _ π π' τ ρ ρ' c1 d1 c2 d2 ?_ ((c4 τ ρ).1 h1) ((d4 τ ρ').1 h2) ?_)
  · filter_upwards [hW, c3, d3, t1] with v hc p3 q3 r3
    obtain ⟨a, a', s, s', e⟩ := hc
    exact ⟨a, a', p3 _ s, q3 _ s', r3 _ e⟩
  · exact hb.imp (pure_of hw f h1) (pure_of hw f' h2)

theorem sym (hT : ArchimedeanLanglandsParameter.ExactSym F) (hv : CuspFormParameterEqRepParameter) (hw : WellDef) (hC : RamanujanSelberg.SymmetricPowerLifts F) (k : ℕ) (f : Form F) (S : RealIsobaricSum F) (hn : f.n = 2)
    (hb : ∀ τ, FormTemperedAtEmbedding f τ) (hs : S.Unitary) (hW : ArchimedeanLanglandsParameter.IsWeakSymPowerOfForm k f S) : ArchimedeanLanglandsParameter.SymPowerMatchesAtInfinity k f S := by
  obtain ⟨n, p, φ, c⟩ := f
  dsimp only at hn
  subst hn
  intro τ ρ R h1 h2
  have u1 : SolubleTowers.IsAlmostEverywhereUnramifiedForm (⟨2, p, φ, c⟩ : Form F) := by
    filter_upwards [hW] with v hc
    obtain ⟨α, β, s, -⟩ := hc
    exact ⟨_, s⟩
  obtain ⟨π, c1, c2, c3, c4⟩ := form_rep hv ⟨2, p, φ, c⟩ u1
  obtain ⟨T, t1, t2⟩ := lift hv S hs (by
    filter_upwards [hW] with v hc
    obtain ⟨α, β, s, e⟩ := hc
    exact ⟨_, e⟩)
  have hj : ∀ j < k, ∃ S' : UnitaryCuspidalSum F, S'.IsWeakSymPowerOfRep j π := fun j _ => by
    obtain ⟨A, -, hA, hA', -⟩ := hC ⟨2, p, φ, c⟩ rfl j
    obtain ⟨T', s1, -⟩ := lift hv A hA (by
      filter_upwards [hW] with v hc
      obtain ⟨α, β, s, e⟩ := hc
      exact ⟨_, hA' v α β s⟩)
    refine ⟨T', ?_⟩
    filter_upwards [hW, c3, s1] with v hc p3 r3
    obtain ⟨α, β, s, e⟩ := hc
    exact ⟨α, β, p3 _ s, r3 _ (hA' v α β s)⟩
  refine t2 τ _ (hT T k π τ ρ R c1 c2 hj ?_ ((c4 τ ρ).1 h1) (pure_of hw _ h1 (hb τ)) h2)
  filter_upwards [hW, c3, t1] with v hc p3 r3
  obtain ⟨α, β, s, e⟩ := hc
  exact ⟨α, β, p3 _ s, r3 _ e⟩

theorem ind (hT : ArchimedeanLanglandsParameter.ExactInd F K) (hv : CuspFormParameterEqRepParameter) (f : Form K) (S : RealIsobaricSum F) (hs : S.Unitary) (hW : ArchimedeanLanglandsParameter.IsWeakInductionOfForm f S) : ArchimedeanLanglandsParameter.InductionMatchesAtInfinity f S := by
  intro τ t h ρ hρ
  obtain ⟨b, b1, b2⟩ := hW
  have u1 : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := by
    filter_upwards [b1] with w s
    exact ⟨_, s⟩
  obtain ⟨π, c1, c2, c3, c4⟩ := form_rep hv f u1
  obtain ⟨T, t1, t2⟩ := lift hv S hs (by
    filter_upwards [b2] with v e
    exact ⟨_, e⟩)
  refine t2 τ _ (hT T _ π c1 c2 ⟨b, ?_, ?_⟩ τ t h ρ fun w => ⟨(hρ w).1, (c4 _ _).1 (hρ w).2⟩)
  · filter_upwards [b1, c3] with w s p3
    exact p3 _ s
  · filter_upwards [b2, t1] with v e r3
    exact r3 _ e

theorem ind_ex (hv : CuspFormParameterEqRepParameter) (hF : AutomorphicRepresentation.FormLink) (hC : RamanujanSelberg.C1 F K) (χ : AutomorphicRepresentation.Rep K 1) (hc : χ.Cuspidal) (hu : χ.Unitary) :
    ∃ M : UnitaryCuspidalSum F, M.IsWeakInductionOfRep χ := by
  obtain ⟨h1, hae, f, hfV, hf0, hfs⟩ := (hF K).1 1 χ hc hu
  obtain ⟨S, -, hs, hS, -⟩ := hC ⟨1, one_pos, f, h1 f hfV hf0⟩
  let b : RamanujanSelberg.Pl K → Multiset ℂ := fun w => if q : ∃ a, χ.HasSatakeParameters w a then q.choose else 0
  have hb : ∀ᶠ w in cofinite, χ.HasSatakeParameters w (b w) := by
    filter_upwards [hae] with w q
    simp only [b, dif_pos q]
    exact q.choose_spec
  have hv' : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) := by
    filter_upwards [RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) (hb.and (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := F) (K := K)))] with v q
    exact hS v b fun w e => ⟨(q w e).2, hfs w _ (q w e).1⟩
  obtain ⟨T, t1, -⟩ := lift hv S hs (by
    filter_upwards [hv'] with v e
    exact ⟨_, e⟩)
  refine ⟨T, b, hb, ?_⟩
  filter_upwards [hv', t1] with v e r3
  exact r3 _ e

theorem res (hT : ArchimedeanLanglandsParameter.ExactRes F K) (hv : CuspFormParameterEqRepParameter) (hF : AutomorphicRepresentation.FormLink) (hC : RamanujanSelberg.C1 F K) (f : Form F) (S : RealIsobaricSum K) (hs : S.Unitary)
    (hW : ArchimedeanLanglandsParameter.IsWeakBaseChangeOfForm f S) : ArchimedeanLanglandsParameter.RestrictionMatchesAtInfinity f S := by
  intro τ ρ hρ
  obtain ⟨π, c1, c2, c3, c4⟩ := form_rep hv f ((hv F f).2.1 _ ρ hρ)
  obtain ⟨T, t1, t2⟩ := lift hv S hs (by
    filter_upwards [hW] with w hc
    obtain ⟨a, s, e⟩ := hc
    exact ⟨_, e⟩)
  refine t2 τ _ (hT (fun χ h1 h2 => ind_ex hv hF hC χ h1 h2) T _ π c1 c2 ?_ τ ρ ((c4 _ ρ).1 hρ))
  filter_upwards [hW, RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ (K := K) c3, t1] with w hc p3 r3
  obtain ⟨a, s, e⟩ := hc
  exact ⟨a, p3 _ s, r3 _ e⟩
end ArchimedeanWeilGroup.FunctorialExactness
namespace ArchimedeanWeilGroup
theorem exact (h : ArchimedeanWeilGroupFacts) (hx : ArchimedeanLanglandsParameter.ExactRep) (hv : CuspFormParameterEqRepParameter) (hF : AutomorphicRepresentation.FormLink) (hw : ArchimedeanLanglandsParameter.WellDef) : ArchimedeanLanglandsParameter.Exact := by
  intro F _ _
  obtain ⟨h1, h2, h3, h4⟩ := hx F
  refine ⟨fun f f' S τ hs hW hb => FunctorialExactness.tensor_parameter_of_weak_tensor h1 hv hw f f' S τ hs hW hb,
    fun N r f hr hW => DualArtinExactness.art h h3 hv r f hr hW,
    fun hC k f S hn hb hs hW => FunctorialExactness.sym h2 hv hw hC k f S hn hb hs hW, fun K _ _ _ => ?_⟩
  obtain ⟨h5, h6⟩ := h4 K
  exact ⟨fun f S hs hW => FunctorialExactness.ind h5 hv f S hs hW, fun hC f S hs hW => FunctorialExactness.res h6 hv hF hC f S hs hW⟩
end ArchimedeanWeilGroup
end
end
section
namespace ArchimedeanWeilGroup
theorem formLink : AutomorphicRepresentation.FormLink := (AutomorphicRepComparison.multiplicityOneImplication_holds AutomorphicRepComparison.e0 AutomorphicRepComparison.e1 AutomorphicRepComparison.e2 AutomorphicRepComparison.u1 AutomorphicRepComparison.upR AutomorphicRepComparison.dnR AutomorphicRepComparison.ofR).1
theorem wellDefAll : ArchimedeanLanglandsParameter.WellDef := wellDef wAll archimedeanDictionary_holds mods trS cenInf (vLink mem wAll formLink) mem convI
theorem exactAll : ArchimedeanLanglandsParameter.Exact := exact wAll exactRep (vLink mem wAll formLink) formLink wellDefAll
theorem mainForm : ArchimedeanLanglandsParameter.ArchimedeanReciprocityForForms := ⟨wellDefAll, exactAll⟩
theorem theoremCInfOf (h : RamanujanSelberg.TotallyRealFunctorialityTheorem) : ArchimedeanLanglandsParameter.TotallyRealTransfersAtInfinity := theoremCInf h exactAll wellDefAll
theorem admOf (h : AdmissibleField.TransfersOverAdmissibleFields) : ArchimedeanLanglandsParameter.Adm := adm h exactAll wellDefAll
end ArchimedeanWeilGroup
end
