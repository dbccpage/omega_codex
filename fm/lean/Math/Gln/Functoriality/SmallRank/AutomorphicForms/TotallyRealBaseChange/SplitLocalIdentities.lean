import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GammaFactors
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.SplitLocalIdentities
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CyclicBaseChange₃ BaseChangeAndInduction.CompositumBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
namespace CompletelySplitPlaces₂
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem localDatum_gen' (gl : Glob) {h : k ≤ k'} (a : CF k) (w : AutomorphicTensorProduct.Pl k') (hw : SplitIn h (und h w)) :
    ∀ c ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w, 0 < dm c ∧ IsGenericClass (ψv w) c := by
  obtain ⟨-, -, -, hdm, hgp, -⟩ := gl k a.rk a.f (und h w) a.2
  by_cases hs : (a.f.loc (und h w)).Sph
  · rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos hs]
    intro c hc
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨by rw [dim_charClass (nu_cont z)]; exact one_pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass (nu_cont z))⟩
  · have hh : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := (residueDegree_eq_one_and_exists_iso_of_splitIn hw rfl).2
    rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_neg hs, dif_pos hh]
    have hT := (splE_incl hh.choose_spec (residueDegree_eq_one_and_exists_iso_of_splitIn hw rfl).1).symm
    have p0 : 0 < dm (localComponentClass a.f (und h w)) := by rw [hdm]; exact a.2
    intro c hc
    rw [Multiset.mem_singleton.1 hc]
    refine ⟨by rw [rank_pull_class hT]; exact p0, ?_⟩
    have := generic_pull_class hT hgp
    rwa [psi_pull_eq hh.choose_spec] at this
theorem exists_cl {x : Pt} {ψ} {D : Multiset (Cl x)} (h : AllClassesGenericPosDim ψ D) (i : IrrM ψ D) (ne : D ≠ 0) :
    ∃ g : Cl x, 0 < dm g ∧ IsGenericClass ψ g ∧ supp g = D.bind supp := by
  obtain ⟨g, hg⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product (L := D.toList) fun b m => (h b (Multiset.mem_toList.1 m)).1
  refine ⟨g, ?_, i D.toList (Multiset.coe_toList D) g hg.sq, ?_⟩
  · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ne
    have hb' := Multiset.mem_toList.2 hb
    rw [(LocalHarmonicAnalysis.LinkedSegments.ClassProductRelation.dim hg).1]
    exact (h b hb).1.trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem hb'))
  · rw [LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp hg.sq]
    conv_rhs => rw [← Multiset.coe_toList D]
    rw [Multiset.bind, Multiset.map_coe, Multiset.join, Multiset.sum_coe]
theorem loc_split (gl : Glob) (ex : LocalExponentBounds) {h : k ≤ k'} (τ : CF k') (A : Isob k) (uτ : τ.f.Unitary) (uA : AutomorphicTensorProduct.Unit A) (a : CF k)
    (ua : a.f.Unitary) (u : AutomorphicTensorProduct.Pl k) (hX : ExactInductionAtSplit h {τ} A) (hu : SplitIn h u)
    (P Pd : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ[X]) (ε : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ → ℂ)
    (Q Qd : CF k → ℂ[X]) (ε' : CF k → ℂ → ℂ)
    (hL : ∀ w ∈ ov h u, ∀ d ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) d.out.2 (ψv w) (P w d) (Pd w d) (ε w d))
    (hQ : ∀ σ ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc u) (a.f.loc u) (ψv u) (Q σ) (Qd σ) (ε' σ)) (z : ℂ) :
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (P w d) z).prod = (A.map fun σ => evq u (Q σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (Pd w d) z).prod = (A.map fun σ => evq u (Qd σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => ε w d z).prod = (A.map fun σ => ε' σ z).prod := by
  have hex : ∀ w ∈ ov h u, ∃ e, IsSplitCompletionIso (incl h) u w e := fun w m => (residueDegree_eq_one_and_exists_iso_of_splitIn hu (BaseChangeAndInduction.mem_placesOver₆.1 m)).2
  have hsup := localSupport_eq_sum_of_exactInductionAtSplit hX u hex
  simp only [isobaricSupport, Multiset.singleton_bind] at hsup
  have G : GoodPsi (ptV k u) (ψv u) := WeilDeligneTheory.F.psi_good _
  obtain ⟨ga, wa, -, da, pa, -⟩ := gl k a.rk a.f u a.2
  have hw : ∀ w ∈ ov h u, ∃ e : (ptV k u).K ≃+* (ptV k' w).K, IsSplitCompletionIso (incl h) u w e ∧ IsNormPreservingLocalIso e ∧
      pOf h u w = pull e.toRingHom ∧ pψ e (ψv w) = ψv u := fun w m => by
    obtain ⟨e, he⟩ := hex w m
    exact ⟨e, he, splE_incl he (residueDegree_eq_one_and_exists_iso_of_splitIn hu (BaseChangeAndInduction.mem_placesOver₆.1 m)).1, pOf_eq he, pull_addChar_of_split he⟩
  have hτ : ∀ w, 0 < dm (localComponentClass τ.f w) ∧ IsGenericClass (ψv w) (localComponentClass τ.f w) := fun w => by
    obtain ⟨-, -, -, dt, pt, -⟩ := gl k' τ.rk τ.f w τ.2
    exact ⟨by rw [dt]; exact τ.2, pt⟩
  let F : AutomorphicTensorProduct.Pl k' → Cl (ptV k u) := fun w => pOf h u w (localComponentClass τ.f w)
  let D1 : Multiset (Cl (ptV k u)) := (ov h u).val.map F
  let D2 : Multiset (Cl (ptV k u)) := A.map fun σ => localComponentClass σ.f u
  have hFn : ∀ w ∈ ov h u, 0 < dm (F w) ∧ IsGenericClass (ψv u) (F w) := fun w m => by
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    show 0 < dm (pOf h u w _) ∧ IsGenericClass _ (pOf h u w _)
    rw [hp]
    exact ⟨by rw [rank_pull_class hT]; exact (hτ w).1, hψ ▸ generic_pull_class hT (hτ w).2⟩
  have hn : AllClassesGenericPosDim (ψv u) D1 := fun b m => by
    obtain ⟨w, m', rfl⟩ := Multiset.mem_map.1 m
    exact hFn w m'
  have hn2 : AllClassesGenericPosDim (ψv u) D2 := fun b m => by
    obtain ⟨σ, m', rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨-, -, -, d, p, -⟩ := gl k σ.rk σ.f u σ.2
    exact ⟨by rw [d]; exact σ.2, p⟩
  have hi : IrrM (ψv u) D1 := irreducible_multiset_of_small_segments G hn fun b m => by
    obtain ⟨w, m', rfl⟩ := Multiset.mem_map.1 m
    have f := hFn w m'
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m'
    obtain ⟨Mw, s, sm⟩ := unitaryCuspSmallCentres_of_global gl ex k' τ w uτ
    show ∃ M, IsUnlinkedSegmentProduct (pOf h u w _) M ∧ Sm M
    change _ ∧ IsGenericClass _ (pOf h u w _) at f
    rw [hp] at f ⊢
    exact exists_small_segments_pull hT G (hτ w).1 f.2 s sm
  have hi2 : IrrM (ψv u) D2 := irreducible_multiset_of_small_segments G hn2 fun b m => by
    obtain ⟨σ, m', rfl⟩ := Multiset.mem_map.1 m
    exact unitaryCuspSmallCentres_of_global gl ex k σ u (uA σ m')
  have hsp : D2.bind supp = D1.bind supp := by
    rw [Multiset.bind_map, hsup, Multiset.bind, Multiset.map_map]
    show _ = ∑ w ∈ ov h u, supp (F w)
    refine Finset.sum_congr rfl fun w m => ?_
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    show _ = supp (pOf h u w _)
    rw [hp, supp_pull hT (hτ w).1]
  have ne : D1 ≠ 0 := by
    obtain ⟨w, m⟩ := BaseChangeAndInduction.placesOver_nonempty h u
    have m' : F w ∈ D1 := Multiset.mem_map_of_mem F m
    intro e
    rw [e] at m'
    exact Multiset.notMem_zero _ m'
  obtain ⟨g, g0, gg, gs⟩ := exists_cl hn hi ne
  have a0 : 0 < dm (localComponentClass a.f u) := by rw [da]; exact a.2
  obtain ⟨Q0, Qd0, η0, q0⟩ := exists_classRankinSelbergData G g0 a0 gg pa
  have ex1 : ∀ b ∈ D1 + D2, ∃ P' Pd' ε'', IsClassRankinSelbergData (ψv u) (localComponentClass a.f u) b P' Pd' ε'' := fun b m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact exists_classRankinSelbergData G a0 (hn b m).1 pa (hn b m).2
    · exact exists_classRankinSelbergData G a0 (hn2 b m).1 pa (hn2 b m).2
  choose! T Td ηT hT using ex1
  obtain ⟨e1, e2, e3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G hn hi gs (fun b m => hT b (Multiset.mem_add.2 (.inl m))) q0
  obtain ⟨f1, f2, f3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G hn2 hi2 (gs.trans hsp.symm) (fun b m => hT b (Multiset.mem_add.2 (.inr m))) q0
  have st : ∀ w ∈ ov h u, T (F w) = ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map (P w)).prod ∧ Td (F w) = ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map (Pd w)).prod ∧
      ηT (F w) = fun s => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun c => ε w c s).prod := fun w m => by
    obtain ⟨e, he, hT', hp, hψ⟩ := hw w m
    have hq := hT (F w) (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem F m)))
    have hF : F w = pull e.toRingHom (localComponentClass τ.f w) := congrFun hp _
    obtain ⟨i1, i2⟩ := irreducible_and_support_eq_bind gl ex a ua (split_datum_pull_eq_ite_spherical gl a (BaseChangeAndInduction.mem_placesOver₆.1 m) he hT')
    have gen := localDatum_gen' gl (h := h) a w (by rw [BaseChangeAndInduction.mem_placesOver₆.1 m]; exact hu)
    rw [hF] at hq ⊢
    rw [← hψ] at hq i1
    exact lEpsilon_pull_eq_prod hT' (hψ.symm ▸ G) i1 i2 (fun c' m' => GD_localComponentClass_of_LE gl τ w c' (gen c' m').1 (gen c' m').2 (hL w m c' m')) hq
  have eq : ∀ w ∈ ov h u, ∀ R : ℂ[X], evq w R z = evq u R z := fun w m R => by
    obtain ⟨e, he, hT', hp, hψ⟩ := hw w m
    exact congrFun (congrFun (evq_eq_of_transport hT').symm R) z
  have fin : ∀ (T : Cl (ptV k u) → ℂ[X]) (R : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ[X]),
      (∀ w ∈ ov h u, T (F w) = ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map (R w)).prod) →
      ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun c => evq w (R w c) z).prod = evq u (D1.map T).prod z := fun T R h' => by
    rw [BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂, Multiset.map_map]
    show _ = ∏ w ∈ ov h u, evq u (T (F w)) z
    refine Finset.prod_congr rfl fun w m => ?_
    rw [h' w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => eq w m _)
  have uq : ∀ σ ∈ A, T (localComponentClass σ.f u) = Q σ ∧ Td (localComponentClass σ.f u) = Qd σ ∧ ηT (localComponentClass σ.f u) = ε' σ := fun σ m =>
    uniq_aux G (hT _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ m)))) (.inr (NonsplitLocalIdentities.gammaData_localComponentClass_pair gl σ a u (hQ σ m)))
  have fn2 : ∀ (S : CF k → ℂ[X]) (T : Cl (ptV k u) → ℂ[X]), (∀ σ ∈ A, T (localComponentClass σ.f u) = S σ) →
      evq u (D2.map T).prod z = (A.map fun σ => evq u (S σ) z).prod := fun S T h' => by
    rw [BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun σ m => by simp only [Function.comp, h' σ m])
  refine ⟨?_, ?_, ?_⟩
  · rw [fin T P fun w m => (st w m).1, ← e1, f1]; exact fn2 Q T fun σ m => (uq σ m).1
  · rw [fin Td Pd fun w m => (st w m).2.1, ← e2, f2]; exact fn2 Qd Td fun σ m => (uq σ m).2.1
  · have g1 : ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => ε w d z).prod = (D1.map fun b => ηT b z).prod := by
      rw [Multiset.map_map]
      show _ = ∏ w ∈ ov h u, ηT (F w) z
      exact Finset.prod_congr rfl fun w m => by rw [(st w m).2.2]
    have g2 : (D2.map fun b => ηT b z).prod = (A.map fun σ => ε' σ z).prod := by
      rw [Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun σ m => by simp only [Function.comp, (uq σ m).2.2])
    rw [g1, ← g2]
    exact (congrFun e3 z).symm.trans (congrFun f3 z)
end CompletelySplitPlaces₂
theorem local_identities_at_split_place (hIn : AutomorphicTensorProduct.In) : BaseChangeLocalFactors := by
  intro F K _ _ h τ A c a hG ua u hu P Pd ε Q Qd ε' hL hQ z
  obtain ⟨uτ, uA, W, X, c0, c1, cs, c2, c3⟩ := hG
  by_cases hs : SplitIn h u
  · rw [cs u hs, one_pow, one_mul]
    exact CompletelySplitPlaces₂.loc_split hIn.glob hIn.exp τ A uτ uA a ua u X hs P Pd ε Q Qd ε' hL hQ z
  · exact CompletelySplitPlaces₂.loc_sph hIn.glob hIn.exp τ A (c u) (c0 u) uτ uA a ua u (hu.resolve_left hs) (c2 u) P Pd ε Q Qd ε' hL hQ z
end TotallyRealFunctoriality
