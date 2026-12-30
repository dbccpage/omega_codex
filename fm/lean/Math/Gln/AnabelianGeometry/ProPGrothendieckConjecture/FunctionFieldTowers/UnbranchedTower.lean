import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.SurfaceGroupTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (T : BranchedGaloisCover k Q)

theorem mem_lev (h : T.IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    IsFunctionFieldOfGenus k (fx k T.af V) (V.index * (g - 1) + 1) := by
  obtain ⟨⟨i1, i2, i3, rfl⟩, hF⟩ := h
  obtain ⟨M', _, j1, j2, _, j3, j', i, S', h1, -, h2, h3⟩ := ProfiniteSurfaceGroupLocal.riemannHurwitzOpenSubgroup_holds k (fx k T.af ⊤) Q T.KK T.af (fx k T.af ⊤).val V ⊥ ∅
    T.lin (fun z => (tower_mem_fixedField_top_iff T z).symm.trans ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩) hV inferInstance bot_le
    (fun f hf => T.inj (hf.trans (map_one _).symm)) (fun O _ _ _ f hf => hF O f hf)
  obtain rfl : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by simpa using (h2 W).1 hW
  refine genus_fixedField_of_range_eq T.lin V j' (fun z => ⟨fun h => (h1 z).1 fun d => h d.1 d.2, fun h d hd => (h1 z).2 h ⟨d, hd⟩⟩) ⟨j1, j2, j3, ?_⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (le_trans one_le_two hg)
  rw [hn] at h3 ⊢
  simp only [Finset.card_empty, Nat.add_sub_cancel] at h3 ⊢
  push_cast at h3
  zify
  linarith

theorem mem_low (h : T.IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) : T.Low g :=
  ⟨⊤, isOpen_univ, fun V hV _ _ => ⟨_, le_rfl, mem_lev T h hg V hV⟩⟩

theorem mem_fam (h : T.IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) : T.Fam g (fun V => fx k T.af V.toSubgroup) := by
  refine ⟨fun V W hVW z hz => (tower_mem_fixedField_iff T _ z).2 fun d hd => (tower_mem_fixedField_iff T _ z).1 hz d (hVW hd), fun V => ⟨fun d z hz => ?_, fun d =>
    ⟨fun hd => ?_, fun hd z hz => (tower_mem_fixedField_iff T _ z).1 hz d hd⟩, _, le_rfl, mem_lev T h hg _ V.isOpen⟩⟩
  · refine (tower_mem_fixedField_iff T _ _).2 fun e he => ?_
    have h1 := (tower_mem_fixedField_iff T _ z).1 hz _ (V.isNormal'.conj_mem' e he d)
    conv_rhs => rw [← h1]
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group
  · obtain ⟨e, he, h1⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 V.toSubgroup V.isOpen).2.2 (T.af d) hd
    rw [T.inj h1]
    exact he

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem mem_sol (h : T.IsFreeOnPlacesWithGenus g) : T.Sol g ⊤ :=
  ⟨T, AlgHom.id k _, h, fun _ _ => rfl, top_le_iff.1 fun z _ => ⟨z, rfl⟩⟩

theorem mem_ext : T.Ext (RingHom.id k) T (RingHom.id _) :=
  ⟨fun _ => rfl, fun _ _ => rfl, top_le_iff.1 fun z _ => subset_adjoin _ _ ⟨z, rfl⟩⟩

theorem tower_lift_id_one_one (B : Finset T.KK) : T.LiesOverWithActionFixing id 1 1 B := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end ProPGrothendieck
