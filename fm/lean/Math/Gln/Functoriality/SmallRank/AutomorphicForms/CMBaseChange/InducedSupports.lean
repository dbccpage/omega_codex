import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FrobeniusReciprocity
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
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
theorem cuspidal_support_eq_of_Wc_eq (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (Z : SupercuspidalCorrespondenceExists) {x : Pt} {S T : Multiset (Cl x)} (cS : AllCuspidal S) (cT : AllCuspidal T)
    (e : continuous_galois_character_reciprocity.SupportCharacterSum x S = continuous_galois_character_reciprocity.SupportCharacterSum x T) : S = T := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  have P := (recF A B (recS A) Z x ψ G).1
  have I := LocalLanglandsCorrespondence.iso A B x ψ (ReciprocityFamily x) P
  have mem : ∀ M : Multiset (Cl x), AllCuspidal M → Sp (ReciprocityFamily x) (M, continuous_galois_character_reciprocity.SupportCharacterSum x M) := fun M c => .base _ ⟨c, rfl⟩
  refine Multiset.ext.2 fun a => ?_
  by_cases ha : Cu a
  · have s1 := mem {a} (fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact ha)
    have eS := ((I _ s1).2.2 _ (mem S cS)).2
    have eT := ((I _ s1).2.2 _ (mem T cT)).2
    simp only [e] at eS
    have := eS.trans eT.symm
    simpa [scalarProduct_singleton_left] using this
  · rw [Multiset.count_eq_zero_of_notMem fun m => ha (cS a m), Multiset.count_eq_zero_of_notMem fun m => ha (cT a m)]
theorem Wc_finset_sum {x : Pt} {ι : Type} (s : Finset ι) (F : ι → Multiset (Cl x)) :
    continuous_galois_character_reciprocity.SupportCharacterSum x (∑ i ∈ s, F i) = ∑ i ∈ s, continuous_galois_character_reciprocity.SupportCharacterSum x (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_galois_character_reciprocity.SupportCharacterSum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [continuous_galois_character_reciprocity.SupportCharacterSum]
theorem wc_change_of_prime (Z : SupercuspidalCorrespondenceExists) (x : Pt) {s : G} {P' : Ideal Zb} (e : P' = s • x.P) (hP : P'.IsMaximal) (ho) (hs : s ∈ Gal x.k)
    {a : Cl x} (ha : Cu a) : wc (⟨x.k, x.fd, x.v, P', hP, ho⟩ : Pt) a = restrictConjCharacter (WW x.k P') s (wc x a) := by
  subst e
  unfold wc
  rw [rect.rec_P Z x hP ho hs _ (continuous_galois_character_reciprocity.sc_out ha).2.1]
  exact rect.paramChar_restrict_of_transport (x := x) (y := ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩) (s := s) rfl (rect.tr_self hs) _
theorem resC_add₂ (H : Subgroup G) (s : G) (θ φ : G → ℂ) : restrictConjCharacter H s (θ + φ) = restrictConjCharacter H s θ + restrictConjCharacter H s φ := funext fun g => by
  by_cases m : g ∈ H
  · simp only [Pi.add_apply, restrictConjCharacter_of_mem m]
  · simp only [Pi.add_apply, restrictConjCharacter_of_not_mem m, add_zero]
theorem resC_zero₂ (H : Subgroup G) (s : G) : restrictConjCharacter H s 0 = 0 := funext fun g => by
  by_cases m : g ∈ H
  · simp only [Pi.zero_apply, restrictConjCharacter_of_mem m]
  · simp only [Pi.zero_apply, restrictConjCharacter_of_not_mem m]
theorem sum_map_wc_change_of_prime (Z : SupercuspidalCorrespondenceExists) (x : Pt) {s : G} {P' : Ideal Zb} (e : P' = s • x.P) (hP : P'.IsMaximal) (ho) (hs : s ∈ Gal x.k)
    {M : Multiset (Cl x)} (c : AllCuspidal M) :
    ((M.map (wc (⟨x.k, x.fd, x.v, P', hP, ho⟩ : Pt))).sum) = restrictConjCharacter (WW x.k P') s (continuous_galois_character_reciprocity.SupportCharacterSum x M) := by
  induction M using Multiset.induction_on with
  | empty => simp [continuous_galois_character_reciprocity.SupportCharacterSum, resC_zero₂]
  | cons a M ih =>
    have := ih fun b m => c b (Multiset.mem_cons_of_mem m)
    simp only [continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_cons, Multiset.sum_cons] at this ⊢
    rw [resC_add₂, this, wc_change_of_prime Z x e hP ho hs (c a (Multiset.mem_cons_self a M))]
theorem res_back {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) {θ : G → ℂ} (hθ : ∀ g, g ∉ x.W → θ g = 0) :
    restrictConjCharacter x.W s⁻¹ (restrictConjCharacter (WW x.k y.P) s θ) = θ := funext fun g => by
  by_cases m : g ∈ x.W
  · have m' : s⁻¹⁻¹ * g * s⁻¹ ∈ WW x.k y.P := (o.memW weil).2 (by simpa [mul_assoc] using m)
    rw [restrictConjCharacter_of_mem m, restrictConjCharacter_of_mem m']
    simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem m, hθ g m]
theorem indC_self₂ {H : Subgroup G} {θ : G → ℂ} (c : ∀ u ∈ H, ∀ g, θ (u⁻¹ * g * u) = θ g) (z : ∀ g, g ∉ H → θ g = 0) :
    induceCharacter H H θ = θ := funext fun g => by
  by_cases m : g ∈ H
  · have r : Reps H H fun _ : Unit => (1 : G) := ⟨fun _ => one_mem _, fun s hs => ⟨(), by simpa using hs⟩, fun _ _ _ => rfl⟩
    rw [induceCharacter_eq_sum r θ (fun u hu _ g => c u hu g) m]
    simp
  · rw [z g m, induceCharacter, subgroupExtendByZero_of_not_mem _ m]
theorem weilChar_eq_sum_pull (RT : ReciprocityTransport) (Z : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (hD : o.mid.D = y.D) {f : x.K →+* y.K}
    (he : o.mid.IsExt y f) {M : Multiset (Cl y)} (c : AllCuspidal M) :
    continuous_galois_character_reciprocity.SupportCharacterSum y M = ((M.map (@pull y x f)).map (wc o.mid)).sum := by
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb =>
    ((RT Z).1 o.mid y f o.mid_le hD he b (c b hb)).symm)
theorem induced_weilCharacter_eq_map_pull (H : Hy) (RT : ReciprocityTransport) {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (hD : o.mid.D = y.D) {f : x.K →+* y.K}
    (he : o.mid.IsExt y f) {M : Multiset (Cl y)} (c : AllCuspidal M) (cM : AllCuspidal (M.map (@pull y x f))) :
    InducedCharacter₃ x y s (continuous_galois_character_reciprocity.SupportCharacterSum y M) = continuous_galois_character_reciprocity.SupportCharacterSum x (M.map (@pull y x f)) := by
  have hW : WW x.k y.P = y.W := ParameterRestrictionInduction₂.w_eq (x := o.mid) (y := y) o.mid_le hD
  obtain ⟨sy, hy⟩ := H.Z y
  obtain ⟨sx, hx⟩ := H.Z x
  have iy := continuous_galois_character_reciprocity.ic_rk_Wc H.A H.Z hy c
  have ix := continuous_galois_character_reciprocity.ic_rk_Wc H.A H.Z hx cM
  have e2 := sum_map_wc_change_of_prime H.Z x o.eq y.max o.mid.ov o.mem cM
  have e3 : induceCharacter (WW x.k y.P) y.W (continuous_galois_character_reciprocity.SupportCharacterSum y M) = continuous_galois_character_reciprocity.SupportCharacterSum y M := by
    rw [hW]
    exact indC_self₂ (fun u hu g => (isWeilCharacter_iff.1 iy).cls weil ((weil.le y).2 hu) g) (fun g hg => ((H.A _ _ 0 _ 0).1 iy).2.1 g hg)
  unfold InducedCharacter₃
  rw [e3, weilChar_eq_sum_pull RT H.Z o hD he c]
  exact (congrArg _ e2).trans (res_back o fun g hg => ((H.A _ _ 0 _ 0).1 ix).2.1 g hg)
theorem induction_degree_one_eq_Wc_map_pull (H : Hy) (RT : ReciprocityTransport) (m : w ∈ ov h v) {e : (ptV k v).K ≃+* (ptV K w).K} (he : IsSplitCompletionIso (incl h) v w e)
    {M : Multiset (Cl (ptV K w))} (c : AllCuspidal M) :
    AllCuspidal (M.map (pull e.toRingHom) : Multiset (Cl (ptV k v))) ∧
    InducedCharacter₃ (ptV k v) (ptV K w) (sw v w) (continuous_galois_character_reciprocity.SupportCharacterSum (ptV K w) M) = continuous_galois_character_reciprocity.SupportCharacterSum (ptV k v) (M.map (pull e.toRingHom)) := by
  have o := pointOver_placeConjugator m (h := h)
  have hD := ParameterRestrictionInduction₂.d_mid o he
  have q : SymplecticTransfer.qv (o.mid).v = SymplecticTransfer.qv (ptV K w).v := tr.residueCard_eq_of_decomposition_eq₂ o.mid_le hD
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := BaseChangeAndInduction.of_splE he q
  have cM : AllCuspidal (M.map (pull e.toRingHom) : Multiset (Cl (ptV k v))) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact BaseChangeAndInduction.cuspidal_pull_class tp (c b hb)
  exact ⟨cM, induced_weilCharacter_eq_map_pull H RT o hD ((WeilDeligneTheory.F.isExt_iff o.mid_le.1).2 he) c cM⟩
theorem support_eq_sum_of_degree_one (H : Hy) (RT : ReciprocityTransport) {B : Isob K} {A : Isob k} (p : ∀ w, Cl (ptV K w) → Cl (ptV k v))
    (hp : ∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e ∧ p w = pull e.toRingHom) (E : AIv h B A v) :
    isobaricSupport A v = ∑ w ∈ ov h v, (isobaricSupport B w).map (p w) := by
  have cB : ∀ w, AllCuspidal (isobaricSupport B w) := fun w => rect.supercuspidal_supI H.I.glob B w
  refine cuspidal_support_eq_of_Wc_eq H.A H.B H.Z (rect.supercuspidal_supI H.I.glob A v) (fun a ha => ?_) ?_
  · obtain ⟨w, m, ha⟩ := Multiset.mem_sum.1 ha
    obtain ⟨e, he, hw⟩ := hp w m
    rw [hw] at ha
    exact (induction_degree_one_eq_Wc_map_pull H RT m he (cB w)).1 a ha
  · rw [← wV_eq_Wc_supI H, E, Wc_finset_sum]
    refine Finset.sum_congr rfl fun w m => ?_
    obtain ⟨e, he, hw⟩ := hp w m
    rw [hw, wV_eq_Wc_supI H, (induction_degree_one_eq_Wc_map_pull H RT m he (cB w)).2]
end CMBaseChange
