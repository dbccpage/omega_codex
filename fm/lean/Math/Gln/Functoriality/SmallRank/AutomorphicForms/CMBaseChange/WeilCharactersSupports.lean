import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.CharacterInduction LocalLanglandsCorrespondence.iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K}
theorem wc_injective_on_cuspidal (A : GaloisWeilCharacterProperties) (Z : SupercuspidalCorrespondenceExists) {x : Pt} {a b : Cl x} (ha : Cu a) (hb : Cu b) (e : wc x a = wc x b) : a = b := by
  obtain ⟨s, hs⟩ := Z x
  obtain ⟨n, σ, c, rfl⟩ := id ha
  obtain ⟨m, τ, d, rfl⟩ := id hb
  have n1 := dim_eq_apply_one_of_properties A (ic_of_irC_of_galA A (continuous_galois_character_reciprocity.irC_wc Z hs ha))
  have n2 := dim_eq_apply_one_of_properties A (ic_of_irC_of_galA A (continuous_galois_character_reciprocity.irC_wc Z hs hb))
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card c.2.1, Fintype.card_fin] at n1
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card d.2.1, Fintype.card_fin] at n2
  obtain rfl : n = m := by
    have := n1.symm.trans ((congrFun e 1).trans n2)
    exact_mod_cast this
  have i := (hs.inj _ _ _ c d).2 (by rw [← continuous_galois_character_reciprocity.wc_cl_eq_ch Z hs c, ← continuous_galois_character_reciprocity.wc_cl_eq_ch Z hs d]; exact e)
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i
theorem weilCharacter_injective (A : GaloisWeilCharacterProperties) (Z : SupercuspidalCorrespondenceExists) {x : Pt} {S T : Multiset (Cl x)} (cS : AllCuspidal S) (cT : AllCuspidal T)
    (e : continuous_galois_character_reciprocity.SupportCharacterSum x S = continuous_galois_character_reciprocity.SupportCharacterSum x T) : S = T := by
  obtain ⟨s, hs⟩ := Z x
  have cnt : ∀ (U : Multiset (Cl x)), AllCuspidal U → ∀ a, Cu a →
      m1 x (continuous_galois_character_reciprocity.SupportCharacterSum x U * dv (wc x a)) = (U.map (wc x)).count (wc x a) := fun U cU a ha => by
    have := (virtualInductionSum_of_inputs.m1_count A (continuous_galois_character_reciprocity.irC_wc Z hs ha) (U.map fun b => (dm b, wc x b)) (fun p m => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      exact continuous_galois_character_reciprocity.irC_wc Z hs (cU b hb))).2
    have e0 : (U.map fun b => (dm b, wc x b)).map Prod.snd = U.map (wc x) := by rw [Multiset.map_map]; rfl
    rw [e0] at this
    exact this
  have key : S.map (wc x) = T.map (wc x) := Multiset.ext.2 fun θ => by
    by_cases hm : θ ∈ S.map (wc x) ∨ θ ∈ T.map (wc x)
    · obtain ⟨a, ha, rfl⟩ : ∃ a, Cu a ∧ wc x a = θ := by
        rcases hm with m | m
        · obtain ⟨a, m, r⟩ := Multiset.mem_map.1 m
          exact ⟨a, cS a m, r⟩
        · obtain ⟨a, m, r⟩ := Multiset.mem_map.1 m
          exact ⟨a, cT a m, r⟩
      rw [← cnt S cS a ha, ← cnt T cT a ha, e]
    · rw [Multiset.count_eq_zero_of_notMem fun m => hm (Or.inl m), Multiset.count_eq_zero_of_notMem fun m => hm (Or.inr m)]
  have : Nonempty (Cl x) := ⟨ch 1⟩
  have io : Set.InjOn (wc x) {a | Cu a} := fun a ha b hb e => wc_injective_on_cuspidal A Z ha hb e
  have li := io.leftInvOn_invFunOn
  have back : ∀ U : Multiset (Cl x), AllCuspidal U → (U.map (wc x)).map (Function.invFunOn (wc x) {a | Cu a}) = U := fun U cU => by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun a m => li (cU a m)).trans (Multiset.map_id U)
  rw [← back S cS, ← back T cT, key]
theorem support_eq_map_pull_of_weilCharacter_eq (A : GaloisWeilCharacterProperties) (Z : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) {x y : Pt} (l : x.IsLocalExtension y) (hD : x.D = y.D) {e : x.K ≃+* y.K} (ex : x.IsExt y e.toRingHom)
    {S : Multiset (Cl x)} {S' : Multiset (Cl y)} (cS : AllCuspidal S) (cS' : AllCuspidal S') (E : continuous_galois_character_reciprocity.SupportCharacterSum x S = continuous_galois_character_reciprocity.SupportCharacterSum y S') :
    S' = S.map (pull e.symm.toRingHom) := by
  have he : tr.eqv l hD ex = e := RingEquiv.ext fun a => rfl
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := he ▸ tr.tp l hD ex
  have e1 : S = S'.map (pull e.toRingHom) := by
    refine weilCharacter_injective A Z cS (fun a m => ?_) (E.trans ?_)
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      exact cuspidal_pull_class tp (cS' b hb)
    · simp only [continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map, Function.comp_def]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun b m => ((T Z).1 x y _ l hD ex b (cS' b m)).symm)
  rw [e1, Multiset.map_map]
  exact ((Multiset.map_congr rfl fun a _ => pull_symm _ a).trans (Multiset.map_id _)).symm
theorem exact_baseChange_of_restriction (H : Hy) (T : ReciprocityTransport) {A : Isob k} {A' : Isob K} (B : ∀ v, ∀ w ∈ ov h v, BCw A A' v w) : IsExactAtSplitPlaces h A A' := by
  intro v w e he
  have m : w ∈ ov h v := AutomorphicTensorProduct.mem_placesOver₅.2 (placeUnder_eq_of_splE he)
  have o := pointOver_placeConjugator m
  have hD : o.mid.D = (ptV K w).D := ParameterRestrictionInduction₂.d_mid o he
  have hW : WW k (ptV K w).P = (ptV K w).W := ParameterRestrictionInduction₂.w_eq (x := o.mid) (y := ptV K w) o.mid_le hD
  have ex : o.mid.IsExt (ptV K w) e.toRingHom := (WeilDeligneTheory.F.isExt_iff o.mid_le.1).2 he
  have e1 : wI o.mid A = wV A' w := by
    rw [ParameterRestrictionInduction₂.wI_mid_eq_resC H.Z T o A, B v w m]
    exact congrArg (fun U => restrictConjCharacter U _ _) hW
  have r : wI o.mid A = continuous_galois_character_reciprocity.SupportCharacterSum o.mid (isobaricSupport A v) := rect.isobaricChar_eq_sum_isobaricSupport H.Z H.I.glob (recS H.A) o.mid A
  have c1 : AllCuspidal (isobaricSupport A v : Multiset (Cl o.mid)) := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob A v
  have e2 := support_eq_map_pull_of_weilCharacter_eq H.A H.Z T (x := o.mid) (y := ptV K w) o.mid_le hD ex c1 (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob A' w)
    (r.symm.trans (e1.trans (wV_eq_Wc_supI H A' w)))
  exact e2.trans (congrArg (fun p => Multiset.map p (isobaricSupport A v)) (funext fun a => rect.pull_pt (x := ptV K w) (y := ptV k v) e.symm.toRingHom a).symm)
end CMBaseChange
