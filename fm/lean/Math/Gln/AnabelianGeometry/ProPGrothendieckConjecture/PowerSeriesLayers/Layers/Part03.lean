import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.LayerChain
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {E : Type} [Group E] [TopologicalSpace E] {κ : E →* MulAut Y.Q}
theorem characteristicOpen_top : IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
theorem characteristicOpen_inf {U : Subgroup Y.Q} (a : IsOpenCharacteristicSubgroup O) (b : IsOpenCharacteristicSubgroup U) : IsOpenCharacteristicSubgroup (O ⊓ U) := ⟨a.1.inter b.1, fun k c y m => ⟨a.2 k c y m.1, b.2 k c y m.2⟩⟩
theorem normal_of_characteristicOpen (c : IsOpenCharacteristicSubgroup O) : O.Normal := ⟨fun y m q => c.2 _ (mem_homologyTrivialAutomorphisms_iff.1 (inner_le_homologyTrivialAutomorphisms_top ⟨q, rfl⟩)).1 y m⟩
theorem in_no {Q : Type} [Group Q] : (In Q).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
theorem exists_subset_of_iInter_subset_of_isOpen {T : Type} [TopologicalSpace T] [CompactSpace T] {K : ℕ → Set T} (c : ∀ n, IsClosed (K n)) (a : ∀ n, K (n + 1) ⊆ K n) {W : Set T} (o : IsOpen W) (h : ⋂ n, K n ⊆ W) : ∃ n, K n ⊆ W :=
  CompatibilityTheory.exists_subset_nhds_of_compactSpace (antitone_nat_of_succ_le a).directed_ge c fun _ m => o.mem_nhds (h m)
theorem exists_characteristicOpen_le {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : ∃ O ≤ U, IsOpenCharacteristicSubgroup O := by
  obtain ⟨L, -, h, b⟩ := exists_chain_of_layers (characteristicOpen_top (Y := Y))
  obtain ⟨n, l⟩ := exists_subset_of_iInter_subset_of_isOpen (fun n => (L n).isClosed_of_isOpen (h n).1.1) (fun n => (h n).2.1) o (by rw [← Subgroup.coe_iInf, b]; exact bot_le (a := U))
  exact ⟨_, l, (h n).1⟩
variable (O) in
def CongruenceAutSubgroup : Subgroup (MulAut Y.Q) where
  carrier := {k | ∀ y, (k y)⁻¹ * y ∈ O}
  mul_mem' {a b} u v y := by simpa [mul_assoc] using mul_mem (u (b y)) (v y)
  one_mem' y := by simp
  inv_mem' {a} u y := by simpa using inv_mem (u (a⁻¹ y))
theorem autNhd_eq_congruenceAutSubgroup_sup_inner : InnerModuloSubgroup O = CongruenceAutSubgroup O ⊔ In Y.Q := congrArg (· ⊔ _) (CongruenceAutSubgroup O).closure_eq
theorem mem_nb_iff_conj_mod {k} : k ∈ InnerModuloSubgroup O ↔ ∃ q, ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O := by
  have := in_no (Q := Y.Q)
  rw [autNhd_eq_congruenceAutSubgroup_sup_inner, Subgroup.mem_sup_of_normal_right]
  exact ⟨by rintro ⟨a, m, _, ⟨q, rfl⟩, rfl⟩; exact ⟨q, fun y => m _⟩, fun ⟨q, m⟩ => ⟨k * (MulAut.conj q)⁻¹, fun y => by simpa [mul_assoc] using m (q⁻¹ * y * q), _, ⟨q, rfl⟩, inv_mul_cancel_right _ _⟩⟩
theorem autNhd_mono {U : Subgroup Y.Q} (l : O ≤ U) : InnerModuloSubgroup O ≤ InnerModuloSubgroup U := fun _ m => mem_nb_iff_conj_mod.2 ((mem_nb_iff_conj_mod.1 m).imp fun _ h y => l (h y))
theorem conj_mem_autNhd (c : IsOpenCharacteristicSubgroup O) {g k : MulAut Y.Q} (cg : Continuous g) (m : k ∈ InnerModuloSubgroup O) : g * k * g⁻¹ ∈ InnerModuloSubgroup O :=
  let ⟨q, h⟩ := mem_nb_iff_conj_mod.1 m; mem_nb_iff_conj_mod.2 ⟨g q, fun y => by simpa using c.2 g cg _ (h (g⁻¹ y))⟩
theorem power_mem_aux {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) (y) : ∃ n : ℕ, n ≠ 0 ∧ y ^ n ∈ U :=
  have := U.quotient_finite_of_isOpen o
  (U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite y).imp fun _ h => ⟨h.1.ne', h.2.2⟩
theorem homologyTrivialAutomorphisms_mono {U : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) (le : U ≤ O) (cu : IsOpenCharacteristicSubgroup U) : HomologyTrivialAutomorphisms p U ≤ HomologyTrivialAutomorphisms p O := fun k m => mem_homologyTrivialAutomorphisms_iff.2 ⟨(mem_homologyTrivialAutomorphisms_iff.1 m).1, fun l o => funext fun y => by
  have o' := hom_comp_continuousMulAut c ⟨k, (mem_homologyTrivialAutomorphisms_iff.1 m).1⟩ o
  by_cases w : y ∈ O
  · obtain ⟨n, n0, h⟩ := power_mem_aux cu.1 y
    obtain ⟨t, t1, t2⟩ := IR.exists_extension_of_continuous_additive₂ cu.1 (f := fun y => l y) (o.1.comp continuous_subtype_val) fun a b => o.2.2 _ (le a.2) _ (le b.2)
    have := (t2 ⟨_, cu.2 k (mem_homologyTrivialAutomorphisms_iff.1 m).1 _ h⟩).symm.trans ((congrFun ((mem_homologyTrivialAutomorphisms_iff.1 m).2 t t1) _).trans (t2 ⟨_, h⟩))
    exact nsmul_right_injective n0 ((IR.tt_hp o' w n).symm.trans (this.trans (IR.tt_hp o w n)))
  · rw [o.2.1 y w]; exact o'.2.1 y w⟩
theorem conj_mem_homologyTrivialAutomorphisms (c : IsOpenCharacteristicSubgroup O) {g k : MulAut Y.Q} (cg : Continuous g) (m : k ∈ HomologyTrivialAutomorphisms p O) : g * k * g⁻¹ ∈ HomologyTrivialAutomorphisms p O := mem_homologyTrivialAutomorphisms_iff.2 ⟨mul_mem (s := ContinuousMulAut Y) (mul_mem (s := ContinuousMulAut Y) cg (mem_homologyTrivialAutomorphisms_iff.1 m).1) (inv_mem (s := ContinuousMulAut Y) cg), fun l o => funext fun y => by
  simpa using congrFun ((mem_homologyTrivialAutomorphisms_iff.1 m).2 _ (hom_comp_continuousMulAut c ⟨g, cg⟩ o)) (g⁻¹ y)⟩
theorem inner_le_and_le_continuousMulAut {G : Subgroup (MulAut Y.Q)} (g : IsClosedOuterAutomorphismGroup G) : In Y.Q ≤ G ∧ G ≤ ContinuousMulAut Y := by
  obtain ⟨E, _, _, _, _, κ, a, rfl⟩ := g
  exact ⟨a.2, by rintro _ ⟨e, rfl⟩; exact a.1.comp (Continuous.prodMk_right e)⟩
variable (a : Continuous fun z : E × Y.Q => κ z.1 z.2)
include a
theorem ac_y (y) : Continuous fun e => κ e y := a.comp (Continuous.prodMk_left y)
theorem isOpen_comap_congruenceAutSubgroup (o : IsOpen (O : Set Y.Q)) : IsOpen ((CongruenceAutSubgroup O).comap κ : Set E) := by
  rw [← isClosed_compl_iff]
  convert isClosedMap_fst_of_compactSpace _ (o.preimage (a.inv.mul continuous_snd)).isClosed_compl using 1
  exact Set.ext fun e => not_forall.trans ⟨fun ⟨y, m⟩ => ⟨(e, y), m, rfl⟩, by rintro ⟨z, m, rfl⟩; exact ⟨z.2, m⟩⟩
theorem in_cl : IsClosed ((In Y.Q).comap κ : Set E) := by
  convert isClosedMap_fst_of_compactSpace (⋂ y, {z : E × Y.Q | z.2 * y * z.2⁻¹ = κ z.1 y}) (isClosed_iInter fun y => isClosed_eq (by fun_prop) ((ac_y a y).comp continuous_fst)) using 1
  exact Set.ext fun e => ⟨fun ⟨q, m⟩ => ⟨(e, q), Set.mem_iInter.2 (DFunLike.congr_fun m), rfl⟩, by rintro ⟨z, m, rfl⟩; exact ⟨z.2, MulEquiv.ext (Set.mem_iInter.1 m)⟩⟩
theorem isClosed_comap_homologyTrivialAutomorphisms : IsClosed ((HomologyTrivialAutomorphisms p O).comap κ : Set E) := by
  convert isClosed_iInter fun l : LayerHomologySubmodule O => isClosed_iInter fun y => isClosed_eq (l.2.1.comp (ac_y a y)) (continuous_const (y := l.1 y)) using 1
  exact Set.ext fun e => mem_homologyTrivialAutomorphisms_iff.trans ⟨fun m => Set.mem_iInter₂.2 fun l => congrFun (m.2 l l.2), fun m => ⟨a.comp (Continuous.prodMk_right e), fun l o => funext (Set.mem_iInter₂.1 m ⟨l, o⟩)⟩⟩
variable [IsTopologicalGroup E] [CompactSpace E]
theorem isOpen_comap_nb (o : IsOpen (O : Set Y.Q)) : IsOpen ((InnerModuloSubgroup O).comap κ : Set E) := Subgroup.isOpen_mono (Subgroup.comap_mono (autNhd_eq_congruenceAutSubgroup_sup_inner.ge.trans' le_sup_left)) (isOpen_comap_congruenceAutSubgroup a o)
omit a in
theorem compact_map_sup_inner (a : IsContinuousActionWithInner κ) {H : Subgroup E} (c : IsClosed (H : Set E)) : IsClosedOuterAutomorphismGroup (H.map κ ⊔ In Y.Q) := by
  have := in_no (Q := Y.Q)
  have : CompactSpace (H ⊔ (In Y.Q).comap κ :) := isCompact_iff_compactSpace.1 (by rw [Subgroup.mul_normal]; exact c.isCompact.mul (in_cl a.1).isCompact)
  have e : H.map κ ⊔ In Y.Q = (κ.comp (H ⊔ (In Y.Q).comap κ).subtype).range := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup, Subgroup.map_comap_eq_self a.2]
  exact ⟨_, _, _, inferInstance, this, _, ⟨a.1.comp (continuous_subtype_val.prodMap continuous_id), e.le.trans' le_sup_right⟩, e⟩
omit a in
theorem _root_.ProPGrothendieck.PowerSeriesLayers.characteristicOpenBasis_holds : CharacteristicOpenBasis := by
  refine fun p _ Y => ⟨fun U => exists_characteristicOpen_le U.isOpen, ?_, fun O c => ⟨fun _ => mem_homologyTrivialAutomorphisms_iff, fun _ => mem_nb_iff_conj_mod, fun _ l => homologyTrivialAutomorphisms_mono c l, ?_⟩⟩ <;> rintro _ ⟨E, _, _, _, _, κ, a, rfl⟩
  · have a' : Continuous fun z : (E ⧸ κ.ker) × Y.Q => QuotientGroup.kerLift κ z.1 z.2 := (QuotientGroup.isOpenQuotientMap_mk.prodMap .id).continuous_comp_iff.1 a.1
    have inj := QuotientGroup.kerLift_injective κ
    have r : κ.range = (QuotientGroup.kerLift κ).range := le_antisymm (by rintro _ ⟨e, rfl⟩; exact ⟨e, rfl⟩) (by rintro _ ⟨⟨e⟩, rfl⟩; exact ⟨e, rfl⟩)
    have i : Function.Injective fun e y => QuotientGroup.kerLift κ e y := DFunLike.coe_injective.comp inj
    refine ⟨E ⧸ κ.ker, _, _, inferInstance, inferInstance, .of_injective_continuous i (continuous_pi (ac_y a')),
      ⟨isTotallyDisconnected_of_image (continuous_pi (ac_y a')).continuousOn i (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩, _, ⟨a', r ▸ a.2⟩, r, inj, fun W => ?_⟩
    obtain ⟨L, -, h, b⟩ := exists_chain_of_layers (characteristicOpen_top (Y := Y))
    obtain ⟨n, l⟩ := exists_subset_of_iInter_subset_of_isOpen (fun n => Subgroup.isClosed_of_isOpen _ (isOpen_comap_congruenceAutSubgroup a' (h n).1.1)) (fun n e m y => (h n).2.1 (m y)) W.isOpen fun e m => by
      rw [show e = 1 from inj (MulEquiv.ext fun y => by simpa [inv_mul_eq_one] using b.le (Subgroup.mem_iInf.2 fun n => Set.mem_iInter.1 m n y))]
      exact W.one_mem
    refine ⟨_, (h n).1, fun k m => ?_⟩
    have := in_no (Q := Y.Q)
    obtain ⟨s, u, t, v, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (autNhd_eq_congruenceAutSubgroup_sup_inner.le m.2)
    obtain ⟨e, rfl⟩ := r.le ((mul_mem_cancel_right (a.2 v)).1 m.1)
    exact Subgroup.mul_mem_sup ⟨e, l u, rfl⟩ v
  · have o := isOpen_comap_nb a.1 c.1
    have := Subgroup.quotient_finite_of_isOpen _ o
    refine ⟨?_, by rw [Subgroup.inf_relIndex_left, ← Subgroup.index_comap]; exact Subgroup.index_ne_zero_of_finite, Subgroup.map_comap_eq κ _ ▸ compact_map_sup_inner a (isClosed_comap_homologyTrivialAutomorphisms a.1)⟩
    have := compact_map_sup_inner a (Subgroup.isClosed_of_isOpen _ o)
    rwa [Subgroup.map_comap_eq, sup_eq_left.2 (le_inf a.2 (autNhd_eq_congruenceAutSubgroup_sup_inner.ge.trans' le_sup_right))] at this
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
