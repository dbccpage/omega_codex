import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanParameters.SumsTensorsSymmetricPowers
import Gln.Functoriality.Statements.ArchimedeanParameters.Restriction
import Gln.Functoriality.Statements.ArchimedeanParameters.Induction
import Gln.Functoriality.Statements.ArchimedeanParameters.GaloisRepresentations
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
namespace ArchParameterExistence
theorem wt_ex {Γ : Subgroup (Quaternion ℝ)ˣ} {n : ℕ} {a : Representation ℂ Γ (Fin n → ℂ)} (h : Diag a) :
    ∃ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s := by
  obtain ⟨ι, _, b, l, u, hb⟩ := h
  have c : Fintype.card ι = n := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq c).symm
  let f : Fin n → ℝ := fun i => -(u (e i)).re
  let p := Tuple.sort f
  have hm : Monotone (f ∘ p) := Tuple.monotone_sort f
  refine ⟨b.reindex (p.trans e).symm, fun i => l (e (p i)), fun i => u (e (p i)), fun x z i hx => ?_, fun i j hij => ?_⟩
  · simpa using hb x z (e (p i)) hx
  · have := hm hij
    simp only [Function.comp, f] at this
    linarith
end ArchParameterExistence
open AdmissibleField.In (atEm)
theorem iEx (h : ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.IEx := by
  intro k _ K _ τ t n φ hr
  have E := h.w3e.2.2.1 K τ n
  have Wc := h.w3e.2.2.2 K τ (Fin n → ℂ)
  have card := h.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun hc => ?_, fun a ha => ?_⟩
  · by_cases r : (InfinitePlace.mk t).IsReal
    · rw [atEm, dif_pos r, card] at hc
      obtain ⟨a, ha⟩ := E.1 (hr.2 r) _ hc
      exact ⟨a, fun _ => ha, fun h' => absurd r h'⟩
    · obtain ⟨a, ha⟩ := E.2 (fun h' => r (hr.1 h')) _ hc
      exact ⟨a, fun h' => absurd h' r, fun _ => ha⟩
  ·
    obtain ⟨c, hc, hcb⟩ : ∃ c, Cls a c ∧ ∀ b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), AutomorphicRepComparison.InfPar t b φ ↔ Cls b c := by
      by_cases r : (InfinitePlace.mk t).IsReal
      · exact ⟨_, ha.1 r, fun b => ⟨fun hb => hb.1 r, fun hb => ⟨fun _ => hb, fun h' => absurd r h'⟩⟩⟩
      · exact ⟨_, ha.2 r, fun b => ⟨fun hb => hb.2 r, fun hb => ⟨fun h' => absurd h' r, fun _ => hb⟩⟩⟩
    have hw : ∀ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s → atEm φ t = Finset.univ.val.map fun i => (l i, s i) := fun b l s hb => by
      have := Wc a n b l s hb
      by_cases r : (InfinitePlace.mk t).IsReal
      · rw [atEm, dif_pos r]
        exact this.1 _ (ha.1 r)
      · exact this.2 _ (ha.2 r)
    refine ⟨fun b => ?_, fun x => ⟨?_, fun hx => ?_⟩, hw⟩
    · rw [hcb]
      exact ⟨fun hb => h.w2 K τ _ a _ b c hc hb, fun e => ((h.w4a K τ _ a c hc).2.2.2.2 _ b).1 e⟩
    · rintro ⟨b, l, s, hb, hs⟩ p hp
      rw [hw b l s hb] at hp
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
      exact hs i
    · obtain ⟨b, l, s, hb⟩ := ArchParameterExistence.wt_ex hc.1
      refine ⟨b, l, s, hb, fun i => hx (l i, s i) ?_⟩
      rw [hw b l s hb]
      exact Multiset.mem_map.2 ⟨i, by simp, rfl⟩
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace ArchParameterTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (embeddingParam_complex embeddingParam_conj_complex emb_cases embeddingParam_real res_card)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ}
theorem card_embeddingParameter₂ (π : Cusp K (Fin n)) (τ : K →+* ℂ) : (π.parameterAtEmbedding τ).card = n := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  have C : ∀ w, (π.parC w).card = n := fun w => by
    obtain ⟨a, -, e, -⟩ := (((I K n π).2 w).1 _).2 rfl
    simp [e]
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h]; exact res_card ((LocalHarmonicAnalysis.parR_iff π _ _).2 rfl)
  · simp [embeddingParam_complex, C]
  · simp [embeddingParam_conj_complex, C]
theorem parR_tr {π : Cusp K (Fin n)} {π' : Cusp k (Fin n)} (e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)))
    (w : RP K) : π'.parR (rpE σ w) = π.parR w := by
  let Θ := (cjE σ : GA k (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ π'.1 := fun φ h => e.ge ⟨φ, h, rfl⟩
  have m : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GA K (Fin n)} {j' : GL (Fin n) 𝕜 →* GA k (Fin n)} {P},
      (∀ g, Θ (j' g) = j g) → Maps j P π.1 → Maps j' P π'.1 := fun h => Loc.maps_aut (MonoidHom.id _) (fun _ => rfl)
    (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective h hV (fun _ h => h) fun _ h => h
  obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  refine ((LocalHarmonicAnalysis.parR_iff π' (rpE σ w) _).1 ⟨β, a, ε, a1, a2, a3, m (fun g => ?_) a4⟩).symm
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
    (map_one (GeneralLinearGroup.map (afH σ)))
  show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ w) g (rpE σ w') =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) w g w'
  simp [Pi.mulSingle_apply]
end ArchParameterTransport
theorem iTr : AutomorphicRepComparison.ITr := by
  intro k _ K _ _ σ n π' π hc
  have e := (AutomorphicRepresentationsGL.isConj_iff σ).1 hc
  refine ⟨⟨fun w w' hw => ?_, fun τ => ?_⟩, fun t => ArchParameterTransport.card_embeddingParameter₂ π' t⟩
  · obtain rfl : w' = AutomorphicRepresentationsGL.rpE σ w := Subtype.ext hw.symm
    exact ArchParameterTransport.parR_tr σ e w
  · exact RamanujanSelberg.CompletionIsometryTransport.archimedeanParameter_transport σ e τ
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ArchReciprocityDictionary
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin cj IsAdelicModelComparison)
open ArchimedeanWeilGroup.ArchStandardModuleDictionary
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev OfC (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (ρ : AutomorphicRepresentation.Rep K n) (π : Cusp K (Fin n)) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) (P : Submodule ℂ (GLFin n 𝕜 → ℂ)), IsGK P →
    (∀ Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop, AutomorphicRepComparison.AtI Q → Q 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) →
    (ρ.Receives j P ↔ Maps (e.toMulEquiv.toMonoidHom.comp j) P π.1)
theorem standardReal_receives_iff {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {ρ : AutomorphicRepresentation.Rep K n} {π : Cusp K (Fin n)} (hO : OfC e ρ π) (w : RP K)
    (j : GLFin n ℝ →* RamanujanSelberg.G K n) (hj : ∀ x, e (j x) = jR w x) (φ : RealParameter₃) : IsStandardRealParameter (ρ.Receives j) φ ↔ φ = π.parR w := by
  have c : e.toMulEquiv.toMonoidHom.comp j = jR w := MonoidHom.ext hj
  rw [← LocalHarmonicAnalysis.parR_iff]
  refine exists_congr fun β => exists_congr fun a => exists_congr fun ε => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have gk : IsGK (realStandardModule β a ε) := by rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
  have := hO ℝ j _ gk fun Q hQ => c ▸ hQ.1 w
  rwa [c] at this
theorem standardComplex_receives_iff {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {ρ : AutomorphicRepresentation.Rep K n} {π : Cusp K (Fin n)} (hO : OfC e ρ π)
    (j : GLFin n ℂ →* RamanujanSelberg.G K n) (j' : GLFin n ℂ →* GK K n) (hj : ∀ x, e (j x) = j' x)
    (hQ : ∀ Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop, AutomorphicRepComparison.AtI Q → Q ℂ j') (φ : ComplexParameter₄) :
    IsStandardComplexParameter (ρ.Receives j) φ ↔ HasComplexParameter j' π.1 φ := by
  have c : e.toMulEquiv.toMonoidHom.comp j = j' := MonoidHom.ext hj
  refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ?_
  have := hO ℂ j (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) AutomorphicRepresentationsGL.Loc.isGK_span_prin fun Q h => c ▸ hQ Q h
  rwa [c] at this
theorem complexParameter_conj_iff (π : Cusp K (Fin n)) (w : CP K) (φ : ComplexParameter₄) :
    HasComplexParameter ((jC w).comp (cj n)) π.1 φ ↔ φ = cjC (π.parC w) := by
  have id' : Function.Surjective (MonoidHom.id (GA K (Fin n))) := Function.surjective_id
  constructor
  · intro h
    have := AutomorphicRepresentationsGL.Loc.complexParameter_conj (j := (jC w).comp (cj n)) (j' := jC w) (MonoidHom.id _) id'
      (fun g => congrArg (jC w) (AutomorphicRepresentationsGL.Loc.conjGL_conjGL₃ g).symm) (fun φ h => h) h
    have e := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).1 this
    show φ = (π.parC w).map _
    rw [← e, Multiset.map_map]
    simp
  · rintro rfl
    exact AutomorphicRepresentationsGL.Loc.complexParameter_conj (j := jC w) (j' := (jC w).comp (cj n)) (MonoidHom.id _) id' (fun g => rfl) (fun φ h => h)
      ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl)
end ArchimedeanWeilGroup.ArchReciprocityDictionary
namespace ArchimedeanWeilGroup
open ArchReciprocityDictionary ArchStandardModuleDictionary
theorem iRec (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (ht : AutomorphicRepComparison.ITr) : AutomorphicRepComparison.IRec := by
  intro h0 h2 hO k _ K _ _ σ n e ρ π π' τ a hn he hOf hC
  have hm := (ht k K σ n π' π hC).1
  have hr : OfC e ρ π := (hO K n e he hn ρ π hOf).2.2.2.2.2.2
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · have hR' := (real_comp σ τ).2 hR
    have eq := hm.1 ⟨_, hR⟩ ⟨_, hR'⟩ (InfinitePlace.comap_mk _ _)
    rw [recAt_re _ _ _ hR, (h.w3 K τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR)]
    constructor
    · rintro ⟨φ, s, c⟩
      rw [(standardReal_receives_iff hr ⟨_, hR⟩ _ (RamanujanSelberg.AdelicModelIsomorphism.e_re he ⟨_, hR⟩) φ).1 s] at c
      refine ⟨fun hh => ?_, fun q => absurd hR' q⟩
      rw [eq]; exact c
    · intro hI
      refine ⟨_, (standardReal_receives_iff hr ⟨_, hR⟩ _ (RamanujanSelberg.AdelicModelIsomorphism.e_re he ⟨_, hR⟩) _).2 rfl, ?_⟩
      rw [← eq]; exact hI.1 hR'
  · have hR' := fun q => hR ((real_comp σ τ).1 q)
    have eq := hm.2 τ
    have c := InfinitePlace.not_isReal_iff_isComplex.1 hR
    obtain ⟨E, cE, hE, q⟩ := ex_co (n := n) he τ hR
    rw [recAt_co _ _ _ E cE hE, (h.w3 K τ _ a n).2 (fun q => hR (InfinitePlace.isReal_mk_iff.2 q))]
    have key : ∀ φ, IsStandardComplexParameter (ρ.Receives (RamanujanSelberg.infinitePlaceEmbedding _ E)) φ ↔ φ = AutomorphicRepComparison.atK π.parR π.parC τ := fun φ => by
      rw [AutomorphicRepComparison.atK, dif_neg hR]
      obtain ⟨t, hj⟩ | ⟨t, hj⟩ := q
      · rw [if_pos t, standardComplex_receives_iff hr _ _ hj (fun Q hQ => (hQ.2 ⟨_, c⟩).1), LocalHarmonicAnalysis.parC_jC_iff_eq]
      · rw [if_neg t, standardComplex_receives_iff hr _ _ hj (fun Q hQ => (hQ.2 ⟨_, c⟩).2), complexParameter_conj_iff]
        rfl
    constructor
    · rintro ⟨φ, s, c'⟩
      rw [(key φ).1 s, ← eq] at c'
      exact ⟨fun hh => absurd hh hR', fun _ => c'⟩
    · intro hI
      refine ⟨_, (key _).2 rfl, ?_⟩
      rw [← eq]; exact hI.2 hR'
end ArchimedeanWeilGroup
end
end
section
namespace ArchimedeanWeilGroup
theorem archimedeanDictionary_holds : AutomorphicRepComparison.ArchimedeanDictionary :=
  ⟨iEx wAll, iTr, iStd wAll, iRec wAll iTr, iLoc wAll, iRes wAll, iInd wAll, iGal wAll⟩
end ArchimedeanWeilGroup
end
