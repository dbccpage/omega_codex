import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.ClosedCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.ActionOnTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem hyperbolicCurveOneLevel_of (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (iff : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.HyperbolicCurveOneLevel := by
  rintro p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur _ _ 𝓘 κ l ⟨Ω₀, _, _, _, M, C, h, mc⟩ hκ kp
  have : CharZero K := (algebraMap K Ω).charZero
  have : T2Space Q := .of_injective_continuous ij cj
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have ι := (emb p Ω _ sF).1
  have ex : IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have act : ∀ l : ProPLevel p (⋃₀ 𝓘), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → IsStableUnderAction κ l.O ∧ ∃ α : E →* MulAut l.Y.Q, (∀ e, Continuous (α e)) ∧ (∀ e, l.In (κ e) (α e)) ∧ ∀ e c, InducesOnLevel j l e c ↔ c = α e := fun l c =>
    have ko : IsStableUnderAction κ l.O := fun e => c.2 _ (kc e)
    ⟨ko, (exists_action_on_level₂ l kc kp ko).imp fun α a => ⟨fun e => (a e).1, fun e => ((a e).2 _).2 rfl, fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)⟩⟩
  by_cases cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup
  swap
  · exact ⟨fun g => absurd g.1 cr, fun _ g => absurd g.1 cr, fun _ _ _ g => absurd g.1 cr⟩
  obtain ⟨ko, α, ac, ai, ad⟩ := act l cr
  obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ce⟩ := exists_marked_extension_of_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kp ko
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((ad _ _).1 ((inducesOnLevel_iff ij hκ _ _).2 (hm e).2))
  let G := ((Ge _).comap π).map α
  let G' := ((Ge _).comap π1).map κ1
  have le : G' ≤ G := by
    rintro _ ⟨e, a, rfl⟩
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨e, show π e ∈ Ge _ from (hm e).1 ▸ a, (km e).symm⟩
  have inn : MulAut.conj.range ≤ G' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨j1 y, show π1 (j1 y) ∈ Ge _ by rw [show π1 (j1 y) = 1 from ex1.2.2.2.2.1.ge ⟨y, rfl⟩]; exact one_mem _, MulEquiv.ext fun x => ex1.2.1 (by rw [ex1.2.2.2.2.2]; simp)⟩
  have ix : G'.relIndex G ≠ 0 := fun z => by
    rw [← Subgroup.relIndex_comap] at z
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have z' := Subgroup.relIndex_eq_zero_of_le_left (H := R.toSubgroup ⊓ (Ge _).comap π) (K := G'.comap α) (fun e a => ⟨m ⟨e, a.1⟩, show π1 _ ∈ Ge _ from (hm _).1 ▸ a.2, km _⟩) z
    rw [Subgroup.inf_relIndex_right] at z'
    exact Subgroup.FiniteIndex.index_ne_zero z'
  have iz : MulAut.conj.range.relIndex G = 0 ↔ MulAut.conj.range.relIndex G' = 0 := by
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ inn le, mul_eq_zero_iff_right ix]
  have eG : {c | ∃ e, π e ∈ Ge _ ∧ InducesOnLevel j l e c} = (↑) '' (G : Set (MulAut l.Y.Q)) := Set.ext fun c =>
    ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, ((ad e c).1 b).symm⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, (ad e _).2 rfl⟩⟩
  have H := fun hx : ∀ e c, InducesOnLevel j l e c → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
      om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m' => irreducibleOnCofinalLayers_of_relIndex_eq_zero iff sK A ι l.Y ex1 (by
    rintro s ⟨n, a, b⟩ -
    obtain ⟨e, c, d⟩ := ur n a s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    refine ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (ai e u u (by rw [o]; rfl)).symm))⟩) (ms.forall.2 fun e c a => by
      rw [(hm e).1]
      exact hx e c ((ad _ _).2 (funext fun y => ex1.2.1 (by rw [a, ← km, ex1.2.2.2.2.2])))) G' rfl
  simp only [IsIrreducibleCharacteristicLevel, hasInfiniteOuterImageOnLevel_iff π ad, eG]
  refine ⟨fun ⟨_, hx, g⟩ => ?_, fun gm ⟨_, z⟩ => ?_, fun l' le' cr' ⟨_, z⟩ => ?_⟩
  · obtain ⟨a, T, t1, t2⟩ := (H hx).1 (fi p l.Y.Q _ l.Y.a l.Y.b G hp (sg_tp_generators l.Y).2.1 l.Y.sf (inn.trans le) (by
      rintro _ ⟨e, a, rfl⟩
      refine ⟨ac e, fun u v c d => ?_⟩
      rw [hx e _ ((ad _ _).2 rfl) u v c d, CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) (1 : RingAut _) (π e).toRingEquiv fun c => ((mem_Ge_iff_fixes_algebraic _ _).1 a _ (mem_algebraicClosure_iff.1 c.2)).symm,
        map_one, Units.val_one, one_mul]) G' le inn ix g)
    refine ⟨⟨cr, iz.2 a⟩, T, t1, fun B => ?_⟩
    obtain ⟨U, hU⟩ := t2 B
    refine ⟨⟨(U.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage mc)⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨τ, a⟩ := hU _ he
    rw [(hm e).1] at a
    exact ⟨τ, _, a, (hm e).2⟩
  · obtain ⟨T, t1, t2⟩ := exists_tower_of_level_with_action p Ω Q hp ι _ E j π κ sF ex P 𝓘 l α hP gm ko ai
    obtain ⟨ζ, hζ⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
    have hx := fun e c (a : InducesOnLevel j l e c) => show ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
        om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m' by
      obtain ⟨τ, o⟩ := t2 e
      rw [(ad e c).1 a]
      exact (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T t1 hζ (σ := (π e).toRingEquiv) o)
    exact ⟨cr, hx, irreducibleOnCofinalLayers_mono (Set.image_mono le) ((H hx).2 T t1 (ms.forall.2 fun e => by rw [(hm e).1, km]; exact t2 e) (iz.1 z))⟩
  · obtain ⟨ko', α', -, ai', ad'⟩ := act l' cr'
    rw [← Subgroup.relIndex_comap] at z
    rw [hasInfiniteOuterImageOnLevel_iff π ad', ← Subgroup.relIndex_comap]
    exact ⟨cr', Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l l' le' ko' ai ai') z⟩
end ProPGrothendieck.IR
