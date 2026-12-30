import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RamifiedGammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
section loc
variable {x y : Pt} {c : y.K ≃+* x.K} {a b : Cl x} {M : Multiset (Cl x × ℕ)} {t : ℝ}
theorem hasCentralExponent_pull (h : IsNormPreservingLocalIso c) (ha : 0 < dm a) (e : Ex a t) : Ex (pull c.toRingHom a) t := fun u => by
  rw [cc_pull h ha, rank_pull_class h]
  show ‖(cc a (Units.map c.toRingHom.toMonoidHom u) : ℂ)‖ = _
  have e3 : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = ‖(u : y.K)‖ := h.nrm u
  rw [e, e3]
theorem segment_string_pull (h : IsNormPreservingLocalIso c) (p : Cl x × ℕ) :
    str (pull c.toRingHom p.1, p.2) = (str p).map (pull c.toRingHom) := by
  simp only [str, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun i _ => by rw [tw_pull, nu_pull h]
theorem exists_small_segments_pull (h : IsNormPreservingLocalIso c) {ψ' : AddChar y.K Circle} (G' : GoodPsi y ψ') (a0 : 0 < dm a) (gp : IsGenericClass ψ' (pull c.toRingHom a))
    (s : IsUnlinkedSegmentProduct a M) (m : Sm M) : ∃ M', IsUnlinkedSegmentProduct (pull c.toRingHom a) M' ∧ Sm M' := by
  have sm : Sm (M.map fun p => (pull c.toRingHom p.1, p.2)) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨cq, t, et, lt⟩ := m q hq
    exact ⟨cuspidal_pull_class h cq, t, hasCentralExponent_pull h cq.pos et, lt⟩
  refine ⟨_, (isUnlinkedSegmentProduct_iff_supp_eq G').2 ⟨gp, sm.cu, sm.unl, ?_⟩, sm⟩
  rw [supp_pull h a0, s.supp, Multiset.map_bind]
  simp only [Multiset.bind, Multiset.map_map, Function.comp_def, segment_string_pull h]
theorem lEpsilon_pull_eq_prod (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} (G' : GoodPsi y (pψ c ψ)) {Dd : Multiset (Cl x)}
    (hi : IrrM (pψ c ψ) (Dd.map (pull c.toRingHom))) {g : Cl y} (hs : supp g = (Dd.map (pull c.toRingHom)).bind supp)
    {P Pd : Cl x → ℂ[X]} {ε : Cl x → ℂ → ℂ} (hd : ∀ a ∈ Dd, IsClassRankinSelbergData ψ b a (P a) (Pd a) (ε a)) {Q Qd : ℂ[X]} {η : ℂ → ℂ}
    (q : IsClassRankinSelbergData (pψ c ψ) g (pull c.toRingHom b) Q Qd η) :
    Q = (Dd.map P).prod ∧ Qd = (Dd.map Pd).prod ∧ η = fun s => (Dd.map fun a => ε a s).prod := by
  have hp : ∀ a ∈ Dd, IsClassRankinSelbergData (pψ c ψ) (pull c.toRingHom b) (pull c.toRingHom a) (P a) (Pd a) (ε a) := fun a m => BaseChangeAndInduction.QuadraticBaseChangeDatum.gammaData_pull h (hd a m)
  have hn : ∀ a' ∈ Dd.map (pull c.toRingHom), 0 < dm a' ∧ IsGenericClass (pψ c ψ) a' := fun a' m => by
    obtain ⟨a, m', rfl⟩ := Multiset.mem_map.1 m
    exact (hp a m').pos.2
  have := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G' hn hi hs (P := fun a' => P (pull c.symm.toRingHom a')) (Pd := fun a' => Pd (pull c.symm.toRingHom a'))
    (ε := fun a' => ε (pull c.symm.toRingHom a')) (fun a' m => by
      obtain ⟨a, m', rfl⟩ := Multiset.mem_map.1 m
      simpa only [pull_symm] using hp a m') q
  simpa only [Multiset.map_map, Function.comp_def, pull_symm] using this
end loc
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem pull_addChar_of_split {h : k ≤ k'} {v : Pl k} {w : Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : pψ e (ψv w) = ψv v := by
  ext y
  show ((ψv w (e y) : Circle) : ℂ) = _
  rw [addChar_isSplitCompletionIso_incl hs y]
theorem GD_localComponentClass_of_LE (hG : Glob) (π : CF k') (v : Pl k') (c : Cl (ptV k' v)) (c0 : 0 < dm c) (gc : IsGenericClass (ψv v) c) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) c.out.2 (ψv v) P Pd ε) : IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) c P Pd ε := by
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k' π.rk π.f v π.2
  have e : cl c.out.2 = c := cl_out _
  exact ⟨_, _, _, _, irreducibleGeneric_of_generic_class (by rw [hdm]; exact π.2) hgp, irreducibleGeneric_of_generic_class (by rw [e]; exact c0) (by rw [e]; exact gc), rfl, e, L⟩
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CyclicBaseChange₃ BaseChangeAndInduction.CompositumBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem split_datum_pull_eq_ite_spherical (hG : Glob) {h : k ≤ k'} (a : CF k) {u : Pl k} {w : Pl k'} {e : (ptV k u).K ≃+* (ptV k' w).K} (hw : und h w = u)
    (hs : IsSplitCompletionIso (incl h) u w e) (hT : IsNormPreservingLocalIso e) :
    (BaseChangeLocalDatum h a w).map (pull e.toRingHom) = if (a.f.loc u).Sph then supp (localComponentClass a.f u) else {localComponentClass a.f u} := by
  subst hw
  by_cases hsph : (a.f.loc (und h w)).Sph
  · rw [BaseChangeLocalDatum, if_pos hsph, if_pos hsph, (formUnramifiedExponents_spec hG a _ hsph).2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by
      show pull _ (ch _) = ch _
      rw [pull_character_class, nu_pull hT]
  · have hh : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := ⟨e, hs⟩
    rw [BaseChangeLocalDatum, if_neg hsph, dif_pos hh, if_neg hsph, Multiset.map_singleton, isSplitCompletionIso_unique hh.choose_spec hs, pull_symm']
theorem irreducible_and_support_eq_bind (hG : Glob) (hE : LocalExponentBounds) (a : CF k) (ua : a.f.Unitary) {u : Pl k} {D : Multiset (Cl (ptV k u))}
    (hD : D = if (a.f.loc u).Sph then supp (localComponentClass a.f u) else {localComponentClass a.f u}) : IrrM (ψv u) D ∧ supp (localComponentClass a.f u) = D.bind supp := by
  obtain ⟨g, wg, G, hdm, hgp, -⟩ := hG k a.rk a.f u a.2
  by_cases hsph : (a.f.loc u).Sph
  · rw [if_pos hsph] at hD
    subst hD
    refine ⟨irr_of_sph G a.2 g wg hsph, ?_⟩
    have e : ∀ b ∈ supp (localComponentClass a.f u), supp b = {b} := fun b hb => by
      rw [(formUnramifiedExponents_spec hG a _ hsph).2] at hb
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hb
      exact (cuspidal_charClass (nu_cont z)).supp
    rw [Multiset.bind_congr e, Multiset.bind_singleton, Multiset.map_id']
  · rw [if_neg hsph] at hD
    subst hD
    refine ⟨irreducible_multiset_of_small_segments G (generic_singleton (by rw [hdm]; exact a.2) hgp) fun b m => ?_, by simp⟩
    rw [Multiset.mem_singleton.1 m]
    exact unitaryCuspSmallCentres_of_global hG hE k a u ua
theorem local_factor_identities_split (hG : Glob) (hE : LocalExponentBounds) (hP : Places) : LocIdS := by
  intro k k' _ _ d s σ η C hd τ Sg a uτ uS ua hW hX u hu P Pd ε PK PdK εK hL hK z
  have hex : ∀ w ∈ ov C.le u, ∃ e, IsSplitCompletionIso (incl C.le) u w e := fun w hw => exists_isSplitCompletionIso_of_splitIn hP C hd (mem_placesOver₅.1 hw) hu
  have hsup := localSupport_eq_sum_of_exactInductionAtSplit hX u hex
  simp only [isobaricSupport, Multiset.singleton_bind] at hsup
  obtain ⟨gS, wS, G, dS, pS, -⟩ := hG k Sg.rk Sg.f u Sg.2
  obtain ⟨ga, wa, -, da, pa, -⟩ := hG k a.rk a.f u a.2
  have hw : ∀ w ∈ ov C.le u, ∃ e : (ptV k u).K ≃+* (ptV k' w).K, IsSplitCompletionIso (incl C.le) u w e ∧ IsNormPreservingLocalIso e ∧
      pOf C.le u w = pull e.toRingHom ∧ pψ e (ψv w) = ψv u := fun w m => by
    obtain ⟨e, he⟩ := hex w m
    exact ⟨e, he, splE_incl he (fd_split hP C hd (mem_placesOver₅.1 m) hu), pOf_eq he, pull_addChar_of_split he⟩
  have hτ : ∀ w, 0 < dm (localComponentClass τ.f w) ∧ IsGenericClass (ψv w) (localComponentClass τ.f w) := fun w => by
    obtain ⟨-, -, -, dt, pt, -⟩ := hG k' τ.rk τ.f w τ.2
    exact ⟨by rw [dt]; exact τ.2, pt⟩
  let F : Pl k' → Cl (ptV k u) := fun w => pOf C.le u w (localComponentClass τ.f w)
  let D1 : Multiset (Cl (ptV k u)) := (ov C.le u).val.map F
  have hFn : ∀ w ∈ ov C.le u, 0 < dm (F w) ∧ IsGenericClass (ψv u) (F w) := fun w m => by
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    show 0 < dm (pOf C.le u w _) ∧ IsGenericClass _ (pOf C.le u w _)
    rw [hp]
    exact ⟨by rw [rank_pull_class hT]; exact (hτ w).1, hψ ▸ generic_pull_class hT (hτ w).2⟩
  have hn : AllClassesGenericPosDim (ψv u) D1 := fun b m => by
    obtain ⟨w, m', rfl⟩ := Multiset.mem_map.1 m
    exact hFn w m'
  have hi : IrrM (ψv u) D1 := irreducible_multiset_of_small_segments G hn fun b m => by
    obtain ⟨w, m', rfl⟩ := Multiset.mem_map.1 m
    have f := hFn w m'
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m'
    obtain ⟨Mw, s, sm⟩ := unitaryCuspSmallCentres_of_global hG hE k' τ w uτ
    show ∃ M, IsUnlinkedSegmentProduct (pOf C.le u w _) M ∧ Sm M
    change _ ∧ IsGenericClass _ (pOf C.le u w _) at f
    rw [hp] at f ⊢
    exact exists_small_segments_pull hT G (hτ w).1 f.2 s sm
  have hsp : supp (localComponentClass Sg.f u) = D1.bind supp := by
    rw [hsup, Multiset.bind, Multiset.map_map]
    show _ = ∑ w ∈ ov C.le u, supp (F w)
    refine Finset.sum_congr rfl fun w m => ?_
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    show _ = supp (pOf C.le u w _)
    rw [hp, supp_pull hT (hτ w).1]
  have a0 : 0 < dm (localComponentClass a.f u) := by rw [da]; exact a.2
  have qK : IsClassRankinSelbergData (ψv u) (localComponentClass Sg.f u) (localComponentClass a.f u) PK PdK εK :=
    ⟨_, _, _, _, irreducibleGeneric_of_generic_class (by rw [dS]; exact Sg.2) pS, irreducibleGeneric_of_generic_class a0 pa, rfl, rfl, hK⟩
  choose! Q Qd ηq hQ using fun b (m : b ∈ D1) => exists_classRankinSelbergData G a0 (hn b m).1 pa (hn b m).2
  obtain ⟨e1, e2, e3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G hn hi hsp hQ qK
  have st : ∀ w ∈ ov C.le u, Q (F w) = ((BaseChangeLocalDatum C.le a w).map (P w)).prod ∧ Qd (F w) = ((BaseChangeLocalDatum C.le a w).map (Pd w)).prod ∧
      ηq (F w) = fun s => ((BaseChangeLocalDatum C.le a w).map fun c => ε w c s).prod := fun w m => by
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    have hq := hQ (F w) (Multiset.mem_map_of_mem F m)
    have hF : F w = pull e.toRingHom (localComponentClass τ.f w) := congrFun hp _
    obtain ⟨i1, i2⟩ := irreducible_and_support_eq_bind hG hE a ua (split_datum_pull_eq_ite_spherical hG a (mem_placesOver₅.1 m) he hT)
    have gen := (baseChangeLocalDatum_generic_and_rank hG hP C hd a w (Or.inr (by rw [mem_placesOver₅.1 m]; exact hu))).1
    rw [hF] at hq ⊢
    rw [← hψ] at hq i1
    exact lEpsilon_pull_eq_prod hT (hψ.symm ▸ G) i1 i2 (fun c' m' => GD_localComponentClass_of_LE hG τ w c' (gen c' m').1 (gen c' m').2 (hL w m c' m')) hq
  have eq : ∀ w ∈ ov C.le u, ∀ R : ℂ[X], evq w R z = evq u R z := fun w m R => by
    obtain ⟨e, he, hT, hp, hψ⟩ := hw w m
    exact congrFun (congrFun (evq_eq_of_transport hT).symm R) z
  have fin : ∀ (T : Cl (ptV k u) → ℂ[X]) (R : ∀ w : Pl k', Cl (ptV k' w) → ℂ[X]),
      (∀ w ∈ ov C.le u, T (F w) = ((BaseChangeLocalDatum C.le a w).map (R w)).prod) →
      ∏ w ∈ ov C.le u, ((BaseChangeLocalDatum C.le a w).map fun c => evq w (R w c) z).prod = evq u (D1.map T).prod z := fun T R h => by
    rw [BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂, Multiset.map_map]
    show _ = ∏ w ∈ ov C.le u, evq u (T (F w)) z
    refine Finset.prod_congr rfl fun w m => ?_
    rw [h w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => eq w m _)
  refine ⟨by rw [e1]; exact fin Q P fun w m => (st w m).1, by rw [e2]; exact fin Qd Pd fun w m => (st w m).2.1, ?_⟩
  rw [e3]
  show _ = (D1.map fun a => ηq a z).prod
  rw [Multiset.map_map]
  show _ = ∏ w ∈ ov C.le u, ηq (F w) z
  exact Finset.prod_congr rfl fun w m => by rw [(st w m).2.2]
end AutomorphicTensorProduct
end
end
