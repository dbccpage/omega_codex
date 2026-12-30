import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity)
open AbsoluteGrothendieck.L0 (Qb)
theorem cuspidalFrameLemma_of (_ : G.TowerFrameLemma) (b0 : A.P.B0) (_ : ClassesWithTwoPoles₂) : CuspidalFrameLemma := by
  intro p hp Y T v D x hF na vc hx hD ζ γ r S C hζ mk
  have ot := oneBranchPlaceInDisc_of_hasFormWithZeros mk
  obtain ⟨-, g2, -, gd, og, ⟨c1, -⟩, -, -⟩ := id mk
  obtain ⟨⟨I, e, n, c⟩, cI, pI, lay⟩ := stabilizer_mem_inertia_and_layers_good_ordinary b0 hF na vc hx hD gd og ot
  have uI : ∀ i q, cu S i q ∈ I := fun i q => e.ge (cI ((C i).comap (T.af q⁻¹).toRingHom) _ (A.P.place_of_place_of_mem_iff (T.af q⁻¹) (T.lin.1 _) (fun _ => .rfl) (c1 i).1) fun a => by
    change T.af q⁻¹ _ ∈ C i ↔ T.af q⁻¹ _ ∈ C i
    rw [← gal_mul, cu, mul_assoc, inv_mul_cancel_left, gal_mul]
    exact ((c1 i).2 _).2 ⟨_, rfl⟩ _)
  obtain ⟨Y', π, T', ι, v', D', x', st⟩ := st_ex na vc hx mk
  have cnt := card_continuousHom_trivialOn_inertia_eq na vc hx hD st e c uI
  obtain ⟨t, t1, t2⟩ := exists_isRetractionOfRank_ker_eq Y γ (by omega) I n c cnt
  refine ⟨abv_action_eq_of_oneBranchPlaceInDisc b0 hF na vc hx hD gd ot, ⟨t, ⟨g2, t1, fun i q => t2.ge (uI i q), ?_⟩, by rw [t2, e]⟩, fun U h => (lay U h).1, pI⟩
  have h := cnt ⊤ le_top
  rw [show ((⊤ : OpenSubgroup Y.Q) : Subgroup Y.Q).index = 1 from Subgroup.index_top, one_mul, Nat.sub_add_cancel (by omega)] at h
  rw [← h, t2]
  refine Nat.card_eq_of_bijective (fun l => ⟨l.1.comp (Subgroup.subtype _), l.2.1.comp continuous_subtype_val, fun d hd => l.2.2 hd⟩) ⟨fun l m a => Subtype.ext (MonoidHom.ext fun q => ?_), fun l => ?_⟩
  · exact DFunLike.congr_fun (congrArg Subtype.val a) ⟨q, trivial⟩
  · exact ⟨⟨l.1.comp (Subgroup.topEquiv (G := Y.Q)).symm.toMonoidHom, l.2.1.comp (Continuous.subtype_mk continuous_id _), fun q hq => MonoidHom.mem_ker.2 (l.2.2 ⟨q, trivial⟩ hq)⟩, Subtype.ext (MonoidHom.ext fun _ => rfl)⟩
end ProPGrothendieck.CurveTowers.W
