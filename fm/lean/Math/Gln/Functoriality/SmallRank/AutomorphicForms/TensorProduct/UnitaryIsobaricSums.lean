import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildSupportCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.MaassBaseChange
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.BernsteinComponent
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.FactorsAtCentre
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.InducedTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NoSelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.ExactnessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.TamePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildClassPair
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalDataStatements
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SatakeForm
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open TensorLocalData
section loc
variable {x y : Pt}
def principalSeriesTensorSupport (S T : Multiset (Cl x)) : Multiset (Cl x) := S.bind fun c => T.map (tw (cc c))
theorem ps_pull {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) {S : Multiset (Cl x)} (hS : PS S) : PS (S.map (pull c.toRingHom)) := by
  intro a m
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
  rw [rank_pull_class h]; exact hS b hb
set_option maxHeartbeats 1000000 in
theorem pull_tw_cc {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) {a : Cl x} (ha : 0 < dm a) (e : Cl x) :
    pull c.toRingHom (tw (cc a) e) = tw (cc (pull c.toRingHom a)) (pull c.toRingHom e) := by
  rw [pull_twist_char, cc_pull h ha]
theorem dD_map_map_eq_map (p : Cl x → Cl y) {S : Multiset (Cl x)} (T : Multiset (Cl x))
    (hp : ∀ a ∈ S, ∀ e, p (tw (cc a) e) = tw (cc (p a)) (p e)) : principalSeriesTensorSupport (S.map p) (T.map p) = (principalSeriesTensorSupport S T).map p := by
  unfold principalSeriesTensorSupport
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a m => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun e _ => (hp a m e).symm
theorem map_gv_dD_eq_tens {S T : Multiset (Cl x)} (hc : ∀ c ∈ S, Continuous (cc c)) (hT : PS T) :
    (principalSeriesTensorSupport S T).map (gv x) = tens (S.map (gv x)) (T.map (gv x)) := by
  simp only [principalSeriesTensorSupport, tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun c m => Multiset.map_congr rfl fun e h => ?_
  exact gv_tw_cc_eq_mul (hc c m) (hT e h)
theorem rank_dD_eq_card_mul_card {S T : Multiset (Cl x)} (hc : ∀ c ∈ S, Continuous (cc c)) (hT : PS T) :
    rk (principalSeriesTensorSupport S T) = Multiset.card S * Multiset.card T := by
  have p : ∀ a ∈ principalSeriesTensorSupport S T, dm a = 1 := fun a m => by
    obtain ⟨c, hcm, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 m
    have h1 := rank_class_twist (hc c hcm) e
    have h2 := hT e he
    omega
  rw [← card_eq_rk p]
  simp [principalSeriesTensorSupport, Multiset.card_bind]
end loc
section
variable {k : Fld} [NumberField k]
theorem sph_add {X Z : Isob k} {v : Pl k} : SphI (X + Z) v ↔ SphI X v ∧ SphI Z v := by
  simp only [SphI, Multiset.mem_add]
  exact ⟨fun h => ⟨fun π m => h π (Or.inl m), fun π m => h π (Or.inr m)⟩, fun h π m => m.elim (h.1 π) (h.2 π)⟩
end
theorem t1_step (I : In) (F : Fl) (ts : T1s) {k : Fld} [NumberField k] [IsCMField k] {X Z : Isob k} (hb : Base k)
    (uX : Unit X) (uZ : Unit Z) (B : Finset (Pl k)) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ σ₁ η₁ : _) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (A₁ : Isob k₁),
      IsUnramifiedCMField k₁ ∧ (∀ᶠ w in cofinite, satI A₁ w =
        (tens (satI X (und C₁.le w)) (satI Z (und C₁.le w))).map (· ^ fd C₁.le w)) ∧
      ∀ v ∈ B, PS (isobaricSupport X v) → PS (isobaricSupport Z v) → SplitIn C₁.le v ∧ ∀ w e, IsSplitCompletionIso (incl C₁.le) v w e →
        isobaricSupport A₁ w = (principalSeriesTensorSupport (isobaricSupport X v) (isobaricSupport Z v)).map (pull e.symm.toRingHom) ∧
        (SphI (X + Z) v → SphI (X + Z) (cv v) → SphI A₁ w) := by
  have fin : {v : Pl k | ¬ SphI (X + Z) v}.Finite := sph_ev I (X + Z)
  have hk := hb.1
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, C, hok, -, hB, hU⟩ := F.quad k k fin.toFinset B hk inferInstance gk
  have hu₁ : IsUnramifiedCMField k₁ := hok.1
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ C (Tower.refl k) Nat.prime_two hu₁ fun v =>
    (hok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  have b₁ : Base k₁ := (F.tower _ k k₁ T0).2.2.2.2 hb
  obtain ⟨X₁, uX₁, wX₁, eX₁⟩ := I.bc k k₁ 2 s σ ξ C Nat.prime_two hk hu₁ X uX
  obtain ⟨Z₁, uZ₁, wZ₁, eZ₁⟩ := I.bc k k₁ 2 s σ ξ C Nat.prime_two hk hu₁ Z uZ
  have lX := ((I.locS k k₁ 2 s σ ξ C Nat.prime_two hk hu₁ X X₁ uX uX₁).2 wX₁).2
  have lZ := ((I.locS k k₁ 2 s σ ξ C Nat.prime_two hk hu₁ Z Z₁ uZ uZ₁).2 wZ₁).2
  have sp : ∀ w, SphI (X + Z) (und C.le w) → SphI (X₁ + Z₁) w := fun w h =>
    sph_add.2 ⟨((lX w).1 (sph_add.1 h).1).1, ((lZ w).1 (sph_add.1 h).2).1⟩
  obtain ⟨A₁, -, sat₁, sup₁⟩ := ts k₁ X₁ Z₁ b₁ uX₁ uZ₁ fun w => by
    by_cases h : SphI (X + Z) (und C.le w)
    · exact Or.inr (sp w h)
    · exact Or.inl ((hB _ (fin.mem_toFinset.2 h)).2 w rfl)
  have ev : ∀ᶠ w in cofinite, SphI (X₁ + Z₁) w := sph_ev I _
  have cvv : ∀ w : Pl k₁, cv (cv w) = w := fun w => (((F.split k₁ k₁ k₁ le_rfl le_rfl).2.2.2.2).1 w).1
  have ev' : ∀ᶠ w in cofinite, SphI (X₁ + Z₁) (cv w) :=
    Filter.eventually_cofinite.2 ((Filter.eventually_cofinite.1 ev).preimage (f := cv)
      (Function.LeftInverse.injective cvv).injOn)
  refine ⟨k₁, inferInstance, inferInstance, s, σ, ξ, C, A₁, hu₁, ?_, fun v hv pX pZ => ⟨hU v hv, fun w e he => ?_⟩⟩
  · filter_upwards [ev, ev', wX₁, wZ₁] with w a b c d
    rw [(sat₁ w b (sph_add.1 a).1 (sph_add.1 a).2).2, map_pow_tens, c, d]
  · have hw := placeUnder_eq_of_splE he
    have tp := (TP_of_split_place F.places C Nat.prime_two hw (hU v hv) he).symm
    have xe := eX₁ v w e he
    have ze := eZ₁ v w e he
    refine ⟨?_, fun h1 h2 => ?_⟩
    · have := sup₁ w (xe ▸ ps_pull tp pX) (ze ▸ ps_pull tp pZ)
      rw [xe, ze] at this
      exact this.trans (dD_map_map_eq_map _ _ fun a m e => pull_tw_cc tp (by rw [pX a m]; exact one_pos) e)
    · have h1' : SphI (X + Z) (und C.le w) := by rw [hw]; exact h1
      have h2' : SphI (X + Z) (und C.le (cv w)) := by rw [placeBelow_conjPlace, hw]; exact h2
      have s1 := sp w h1'
      exact (sat₁ w (sp _ h2') (sph_add.1 s1).1 (sph_add.1 s1).2).1
theorem t1 (I : In) (F : Fl) (ts : T1s) (pn : PatchN) : T1 := by
  intro k _ _ X Z hb uX uZ
  obtain ⟨A, hA⟩ := pn k hb.1 {v | PS (isobaricSupport X v) ∧ PS (isobaricSupport Z v)} {v | SphI (X + Z) v ∧ SphI (X + Z) (cv v)}
    (fun v => principalSeriesTensorSupport (isobaricSupport X v) (isobaricSupport Z v)) (fun v => tens (satI X v) (satI Z v)) fun B => by
      obtain ⟨k₁, i1, i2, s, σ, ξ, C, A₁, u, e, h⟩ := t1_step I F ts hb uX uZ B
      exact ⟨k₁, i1, i2, s, σ, ξ, C, A₁, u, e, fun v hv hG => ⟨(h v hv hG.1 hG.2).1, fun w e he =>
        ⟨((h v hv hG.1 hG.2).2 w e he).1, fun hS => ((h v hv hG.1 hG.2).2 w e he).2 hS.1 hS.2⟩⟩⟩
  have cX : ∀ v, ∀ c ∈ isobaricSupport X v, Continuous (cc c) := fun v c m => cc_cont (cuspidal_of_mem_isobaric_support I m).pos
  refine ⟨A, ?_, fun v hc hx hz => ?_, fun v px pz => (hA v ⟨px, pz⟩).1⟩
  · obtain ⟨v, a, b⟩ := ((sph_ev I X).and (sph_ev I Z)).exists
    have pz := dm_eq_one_of_mem_supI_of_sphI I b
    rw [← TensorLocalData.rk_isobaricSupport_eq_rank I A v, (hA v ⟨dm_eq_one_of_mem_supI_of_sphI I a, pz⟩).1, rank_dD_eq_card_mul_card (cX v) pz, card_isobaricSupport_of_spherical I a, card_isobaricSupport_of_spherical I b]
  · have pz := dm_eq_one_of_mem_supI_of_sphI I hz
    obtain ⟨e, s⟩ := hA v ⟨dm_eq_one_of_mem_supI_of_sphI I hx, pz⟩
    have sA := s ⟨sph_add.2 ⟨hx, hz⟩, hc⟩
    refine ⟨sA, ?_⟩
    rw [isobaric_satake_eq_map_support I A v sA, e, isobaric_satake_eq_map_support I X v hx, isobaric_satake_eq_map_support I Z v hz]
    exact map_gv_dD_eq_tens (cX v) pz
end AutomorphicTensorProduct
end
end
section
namespace AutomorphicTensorProduct
theorem supercuspidalGlobalisation_holds₂ : SupercuspidalGlobalisation₂ := globalisation_bernstein_component SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) (SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft)) SimpleTraceFormula.supercuspidalCoefficients_holds
theorem own (C : Core) : TensorProductIngredients :=
  have I := C.gl
  have F := fl
  { fl := F, gb := supercuspidalGlobalisation_holds₂, tens := tens_ I segment_first_statement_holds segment_pole_count_holds segment_irreducible_product_holds (segment_global_statement_of_inputs I), g2 := g2 I F, te := exists_type_of_induced_type I F, b70 := b70 I, b7 := b7 I, b7u := b7u I,
    ct := cuspt I F, rk := conjugate_selfTwist_rank_of_hypotheses I, cs := conj_place_selfTwist I, bct := bct I F, term := term I F,
    hilbertNinetyTame₂ := hilbertNinetyTame_of_principalSeries I (bct I F) (term I F) (hilbertNinetyPrincipalSeries_holds I F), hilbertNinetyPrincipalSeries₂ := hilbertNinetyPrincipalSeries_holds I F, keep := keep I F (bct I F),
    dw := dropW I F (bct I F) (conjugate_selfTwist_rank_of_hypotheses I), sel := fun w h p r => selk I w h p r (b7 I) (tempered_places I F) C.nv }
theorem tensorPrimeRankInducedType_of_core (C : Core) (O : TensorProductIngredients) : TensorPrimeRankInducedType := tensorPrimeRankInducedType_of_hilbertNinety C.gl (w2' C O) (hilbertNinetyBaseFields_holds C O) O.tens O.ct
  (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)
theorem tensorProductSatakeForm_of_cuspQ (C : Core) (O : TensorProductIngredients) (cq : TensorCuspidalOfNoSelfTwist) : TensorProductSatakeForm := fun k _ _ π₁ π₂ B u₁ u₂ s =>
  (exists_weak_tensor_of_split_or_spherical C.gl (w2' C O) (hilbertNinetyBaseFields_holds C O) O.tens types cq (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)
    k π₁ π₂ B u₁ u₂ s).imp fun _ h => ⟨h.1, h.2, fun _ => ps_sup C.gl (unit_one.2 u₁) (unit_one.2 u₂) h.2⟩
theorem tensorCuspidalOfNoSelfTwist_of_core (C : Core) : TensorCuspidalOfNoSelfTwist := cuspQ_of_tenQ_of_quad2 C.gl fl (tensorPrimeRankInducedType_of_core C (own C)) (quadratic_step_prescribed_character places splitF)
theorem final : Final := fun C => head' C (own C)
theorem final2 : Final2 := fun C => tensorMaassType_holds C (own C)
theorem finalM2 (C : Core) : RankinProductGL2xGL2 := rankinProductGL2xGL2_of_core C (own C)
theorem finalG (C : Core) : TensorProductSatakeForm := tensorProductSatakeForm_of_cuspQ C (own C) (tensorCuspidalOfNoSelfTwist_of_core C)
theorem finalT1 (C : Core) : T1 := t1 C.gl fl (t1s C.gl (w2' C (own C)) (hilbertNinetyBaseFields_holds C (own C)) (tensor_product_spherical_at_finset C.gl) types (tensorCuspidalOfNoSelfTwist_of_core C)
  (strongMultiplicityOneNonunitary_holds C.gl) (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)) (quadratic_descents_patch C.gl fl (strongMultiplicityOneNonunitary_holds C.gl))
end AutomorphicTensorProduct
end
