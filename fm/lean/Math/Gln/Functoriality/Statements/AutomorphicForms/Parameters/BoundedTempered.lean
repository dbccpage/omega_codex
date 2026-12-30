import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison)
open CharactersWithLocalConditions (Fld Gal)
open SymplecticTransfer (rt)
open AdmissibleField.In (atEm)
namespace BoundedParameterTempered
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem core (π : Cusp K (Fin n)) (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (hn : 0 < n) (hU : π.Unitary) (hE : IsAdelicModelComparison e)
    {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* RamanujanSelberg.G K n)
    (hj : ∀ φ' B, RamanujanSelberg.PeterssonProductProperties φ' π B → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ RamanujanSelberg.L2e fun h => B (rt (e (j h)) ψ) ψ) :
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ RamanujanSelberg.HasAlmostSquareIntegrableCoefficient j fun g => ψ (e g) := by
  obtain ⟨-, μ₁, D, hμ, hD, hc⟩ := π.2
  obtain ⟨ψ₀, h₀, h₀'⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have c₀ := RamanujanSelberg.bdd K n π hn hU ψ₀ h₀ h₀'
  obtain ⟨s, s0, hs⟩ := hU
  have p₀ : RamanujanSelberg.PairsWithCuspidal ψ₀ π μ₁ D := ⟨hμ, hD, hc, s, s0, hs, fun a ha t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs ψ₀ h₀.1 t g, mul_left_comm]⟩
  obtain ⟨B, hB, hi⟩ := RamanujanSelberg.FlathPullbackForm.exists_peterssonProductProperties_eq_inner c₀ p₀
  obtain ⟨ψ, hψ, h0, hl⟩ := hj ψ₀ B hB
  have cψ := RamanujanSelberg.bdd K n π hn ⟨s, s0, hs⟩ ψ hψ h0
  obtain ⟨μ, κ, κ0, pm, im, hf⟩ := RamanujanSelberg.quotientMeasurePeterssonProduct_holds RamanujanSelberg.isoB K n e μ₁ D hn hE hμ hD
  have mV : ψ ∈ RamanujanSelberg.TranslateSpanSup ψ₀ π := Submodule.mem_sup_right hψ.1
  have mR : ∀ x, rt x ψ ∈ RamanujanSelberg.TranslateSpanSup ψ₀ π := fun x => Submodule.mem_sup_right (π.rinv x ψ hψ.1)
  refine ⟨ψ, hψ, h0, μ, pm, im, fun ν hν p hp => ?_⟩
  have key : (fun h : (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker =>
      ∫ y, ψ (e (y.out⁻¹ * j h.1)) * star (ψ (e y.out⁻¹)) ∂μ) = fun h => κ * B (rt (e (j h.1)) ψ) ψ := by
    funext h
    have t := hf ψ cψ (j h.1) 1
    have r1 : rt (e 1) ψ = ψ := by ext g; simp [rt]
    simp only [mul_one] at t
    rw [t, r1, hi _ (mR _) _ mV]
  rw [key]
  exact (hl ν hν p hp).const_mul κ
theorem atEm_re {k : Fld} [NumberField k] {φ : TotallyRealAndCMFunctoriality.Fam k} (h : IsTemperedFamily φ) (t : k →+* ℂ) : ∀ p ∈ atEm φ t, p.2.re = 0 := by
  intro p hp
  unfold atEm at hp
  split_ifs at hp with h1 h2
  · obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hp
    have a0 := h.2.1 _ a ha
    obtain ⟨c, x⟩ := a
    simp only at a0
    subst a0
    rcases c with c | c
    · simp at hb
      subst hb
      simp
    · simp at hb
      rcases hb with rfl | rfl <;> simp
  · exact h.2.2 _ p hp
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    exact h.2.2 _ a ha
theorem jb_loc_of_isTemperedFamily {k : Fld} [NumberField k] {σ : k ≃+* K} (jb : RamanujanSelberg.JacquetTemperedCasselmanBound) {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)}
    (hn : 0 < n) (hU : π'.Unitary) (hc : IsConj σ π' π) (t : IsTemperedFamily (famC π')) (v : Pl K) : RamanujanSelberg.CasselmanExponentBound₂ (π.loc v) := by
  have h1 : RamanujanSelberg.CasselmanExponentBound₂ (π'.loc (plE σ v)) := jb k ⟨⟨n, π'⟩, hn, hU⟩ (plE σ v) (t.1 _)
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v hc (over_placeTransport σ v)
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  exact (RamanujanSelberg.CompletionIsometryTransport.both (fun _ _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_of_iso) (fun _ _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_of_iso) (fun _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_pullback tp)
    (fun _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_pullback tp.symm) I).1 h1
theorem realParameter_eq_zero_of_tempered {k : Fld} [NumberField k] {σ : k ≃+* K} {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)}
    (hm : MatchI σ (famC π') π.parR π.parC) (t : IsTemperedFamily (famC π')) (w : RP K) : ∀ a ∈ π.parR w, a.2 = 0 := by
  have r : (w.1.comap σ.toRingHom).IsReal := (InfinitePlace.isReal_comap_iff σ).2 w.2
  rw [← hm.1 w ⟨_, r⟩ rfl]
  exact t.2.1 _
theorem complexParameter_re_eq_zero_of_tempered {k : Fld} [NumberField k] {σ : k ≃+* K} {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)}
    (hm : MatchI σ (famC π') π.parR π.parC) (t : IsTemperedFamily (famC π')) (w : CP K) : ∀ a ∈ π.parC w, a.2.re = 0 := by
  have e : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding _
  have hc : (InfinitePlace.mk w.1.embedding).IsComplex := by rw [e]; exact w.2
  have hr : ¬ (InfinitePlace.mk w.1.embedding).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hc
  have h := atEm_re t (w.1.embedding.comp σ.toRingHom)
  rw [hm.2, atK, dif_neg hr, if_pos (by rw [e])] at h
  have e' : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ : CP K) = w := Subtype.ext e
  rwa [e'] at h
theorem real_iff {k : Fld} [NumberField k] (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [← InfinitePlace.comap_mk, ← InfinitePlace.isReal_mk_iff]
  exact (InfinitePlace.isReal_comap_iff σ).symm
end BoundedParameterTempered
open BoundedParameterTempered
theorem ramL : RamanujanAlmostSquareIntegrableOfBounded := by
  intro kit a ε rec hL k _ K _ _ σ n ρ π' lk hU' tmp
  obtain ⟨e, π, hE, hOf, hc⟩ := lk.of
  have hn : 0 < n := lk.cusp.1
  obtain ⟨-, hV, hUn, -⟩ := kit.of K n e hE hn ρ π hOf
  have hU : π.Unitary := hUn.1 (lk.uni.2 hU')
  have hm := (kit.di.tr k K σ n π' π hc).1
  obtain ⟨-, hjF, hjR, hjC, -⟩ := RamanujanSelberg.isoB K n e hE
  have up : ∀ {k' : Type} [Field k'] [TopologicalSpace k'] (j : GL (Fin n) k' →* RamanujanSelberg.G K n),
      (∀ φ' B, RamanujanSelberg.PeterssonProductProperties φ' π B → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ RamanujanSelberg.L2e fun h => B (rt (e (j h)) ψ) ψ) → ρ.IsTemperedAlong j := by
    intro k' _ _ j hj
    obtain ⟨ψ, h, h0, hl⟩ := core π e hn hU hE j hj
    refine ⟨fun g => ψ (e g), ?_, fun z => h0 ?_, hl⟩
    · have : (fun g => ψ (e g)) ∈ (ρ.V : Set (AdelicFunction K n)) := by
        rw [hV]
        exact ⟨ψ, h, rfl⟩
      exact this
    · funext g
      simpa using congrFun z (e.symm g)
  refine ⟨⟨fun v => up _ fun φ' B hS => ?_, fun w hw => up _ fun φ' B hS => ?_, fun w hw => up _ fun φ' B hS => ?_⟩,
    fun φ hφ => ⟨fun v => ?_, fun τ => ?_⟩⟩
  · simp only [hjF]
    exact RamanujanSelberg.l2G RamanujanSelberg.l2F RamanujanSelberg.satakeLocalComponentProperties_holds K n φ' π B v hS (jb_loc_of_isTemperedFamily kit.jacB hn hU' hc tmp v)
  · have := (RamanujanSelberg.l2I K n φ' π B hS).1 ⟨w, hw⟩ (realParameter_eq_zero_of_tempered hm tmp _)
    simpa only [← hjR ⟨w, hw⟩] using this
  · have := (RamanujanSelberg.l2I K n φ' π B hS).2 ⟨w, hw⟩ (complexParameter_re_eq_zero_of_tempered hm tmp _)
    simpa only [← hjC ⟨w, hw⟩] using this
  · exact ((kit.df.lc k K σ v).2.2.2 n (φ.fin v) _ (hφ.1 v)).1.2 (tmp.1 _)
  · exact (((kit.di.ex k K τ (τ.comp σ.toRingHom) n (famC π') (real_iff σ τ)).2 (φ.inf τ) (hφ.2 τ)).2.1 0).2
      (atEm_re tmp _)
end AutomorphicRepComparison
