import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildClassPair
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
def ovF (h : k ≤ k') (R : Finset (Pl k)) : Finset (Pl k') := R.biUnion (ov h)
theorem mem_placesOver_finset_iff {h : k ≤ k'} {R : Finset (Pl k)} {w} : w ∈ ovF h R ↔ und h w ∈ R := by simp [ovF, mem_placesOver₅]
theorem ovr_ovF_union_eq (h : k ≤ k') (R S : Finset (Pl k)) :
    ovr (↑(ovF h R ∪ ovF h S) : Set (Pl k')) = ovr (↑(R ∪ S) : Set (Pl k)) := by
  rw [← ovr_preimage_placeBelow h]; congr 1; ext w; simp [mem_placesOver_finset_iff]
theorem isobaric_support_add_eq (A B : Isob k) (v) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v := by simp [isobaricSupport]
theorem isobaric_support_mono {A B : Isob k} (h : A ≤ B) (v) : isobaricSupport A v ≤ isobaricSupport B v := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 h; rw [isobaric_support_add_eq]; exact Multiset.le_add_right _ _
theorem NoSelfTwist.mono {x : Pt} {D D' : Multiset (Cl x)} (h : D ≤ D') (n : NoSelfTwist D') : NoSelfTwist D := fun a m => n a (Multiset.mem_of_le h m)
theorem Unit.add {A B : Isob k} (a : Unit A) (b : Unit B) : Unit (A + B) := fun π m => (Multiset.mem_add.1 m).elim (a π) (b π)
theorem Unit.of_le {A B : Isob k} (h : A ≤ B) (b : Unit B) : Unit A := fun π m => b π (Multiset.mem_of_le h m)
theorem isWeakBaseChange_unique (I : In) {h : k ≤ k'} {A : Isob k} {B C : Isob k'} (b : Unit B) (c : Unit C) (e : WBC h A B) (e' : WBC h A C) :
    B = C := I.smo k' B C b c (by filter_upwards [e, e'] with w a a'; rw [a, a'])
variable [IsCMField k]
theorem exists_isWeakBaseChange_le (I : In) (bt : BaseChangeAlongTowers) (hk : IsUnramifiedCMField k) {B} {h : k ≤ k'} (t : Tower B k k') {A C : Isob k} {C' : Isob k'} (le : A ≤ C)
    (uC : Unit C) (uC' : Unit C') (e : WBC h C C') : ∃ A' ≤ C', Unit A' ∧ WBC h A A' := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 le
  obtain ⟨A', a1, a2⟩ := bt.1 k hk B k' h A t (uC.of_le le)
  obtain ⟨D', d1, d2⟩ := bt.1 k hk B k' h D t (uC.of_le (Multiset.le_add_left _ _))
  obtain rfl := isWeakBaseChange_unique I uC' (a1.add d1) e (((I.wops k k' h A D A' D').2 a2).1 d2)
  exact ⟨A', Multiset.le_add_right _ _, a1, a2⟩
variable [IsCMField k']
theorem conj_stable_placesOver {h : k ≤ k'} {S : Finset (Pl k)} (c : CSt S) : CSt (ovF h S) := fun w m => by
  rw [mem_placesOver_finset_iff] at m ⊢; rw [placeBelow_conjPlace]; exact c _ m
theorem up_trans (I : In) {R S : Finset (Pl k)} {X : Fld} {A : Isob k} {A' : Isob k'} {h : k ≤ k'} {P}
    (t : Tower (ovr (↑(R ∪ S) : Set (Pl k))) k k') (fX : FiniteDimensional ℚ X) (gX : GalOver k X) (d : LinearlyDisjointFromGalois k k' X)
    (s : ∀ v ∈ S, SplitIn h v) (e : WBC h A A') (u : Up (ovF h R) (ovF h S) (X ⊔ k') A' P) : Up R S X A P := by
  obtain ⟨k'', _, _, h', A'', a1, a2, a3, a4, a5, a6, a7⟩ := u
  rw [ovr_ovF_union_eq] at a2
  refine ⟨k'', inferInstance, inferInstance, h.trans h', A'', a1, (towerF _ k k' t).2.1 k'' a2,
    ((towerF _ k k' t).2.2.2.1 k'' X h' inferInstance fX gX d).2 a3, fun v m => splitIn_trans h h' v (s v m) fun w e =>
      a4 w (mem_placesOver_finset_iff.2 (e ▸ m)), a5, ((I.wops k k' h A A A' A').2 e).2.2.2.2.2 k'' h' A'' a6, fun w m => a7 w ?_⟩
  rw [mem_placesOver_finset_iff, ← placeUnder_trans]; exact m
omit [IsCMField k'] in
theorem up_refl {R S : Finset (Pl k)} {X : Fld} {A : Isob k} {P} (hk : IsUnramifiedCMField k) (u : Unit A) (e : WBC le_rfl A A)
    (p : ∀ v ∈ R, P k v (isobaricSupport A v)) : Up R S X A P :=
  ⟨k, inferInstance, inferInstance, le_rfl, A, hk, .refl k, fun g m => ⟨g, m, by simp [Subgroup.one_mem]⟩,
    fun v _ => splitIn_refl v, u, e, fun w m => p w (placeUnder_refl₃ w ▸ m)⟩
end AutomorphicTensorProduct
