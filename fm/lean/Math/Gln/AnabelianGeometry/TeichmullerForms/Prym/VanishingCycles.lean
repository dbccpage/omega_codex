import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Prym.OpenSubgroups
import Gln.AnabelianGeometry.TeichmullerForms.Prym.VanishingCycles.DualGraph

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Nodal MulAction

structure IsDeep {k E G : Type} [Field k] [CommRing E] [Algebra k E] [IsFunctionRing k E] [Group G]
    [MulSemiringAction G E] [SMulCommClass G k E] (X : Gluing k E) (H : Subgroup G) (m : ℕ) : Prop where
  le_relIndex : ∀ b ∈ X.branches, m ≤ H.relIndex (stabilizer G b)
  smul_component_ne : ∀ b ∈ X.branches, ∀ γ ∈ H, γ • b.component ≠ (X.partner b).component
  exists_branches : ∀ b ∈ X.branches, ∃ s ⊆ X.branches, m ≤ s.card ∧ (∀ P ∈ s, P.component = b.component) ∧
    ∀ P ∈ s, ∀ γ ∈ H, γ • P ∈ s → γ • P = P

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

namespace VanishingCycles

theorem isDeep_of_tower [Rigidity.RiemannExistence] {k E G A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing E] [Algebra k E] [IsFunctionRing k E] [Group G] [Finite G] [MulSemiringAction G E]
    [SMulCommClass G k E] [CommGroup A] [Finite A] [Nontrivial A] {X : Gluing k E} (hX : X.IsAdmissible G)
    (stable : X.IsStable G g) {K : ℕ → Subgroup G} {m : ℕ} (step : ∀ i ≤ m, IsHomologyStep A g (K i) (K (i + 1))) :
    IsDeep X (K (m + 1)) m := by
  let S : SubMulAction G (Point k E) := ⟨X.branches, fun γ P => (smul_mem_branches hX γ P).2⟩
  let _ : MulAction G X.branches := S.mulAction
  let Γ := dualGraph stable.connected
  have : Γ.IsAction G := ⟨fun _ _ => rfl, fun γ b => Subtype.ext (hX.partner_smul γ b),
    fun γ b h => hX.smul_ne_partner b b.2 γ (congrArg Subtype.val h)⟩
  have h (K : Subgroup G) := exists_isStableCover (isAdmissible_subgroup hX K) A stable.connected
    stable.degree_pos fun _ _ => rfl
  have bound := Γ.le_of_tower h stable.sum_degree step
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · exact (bound ⟨b, hb⟩).1.trans_eq (congrArg _ (SubMulAction.stabilizer_of_subMul (p := S) ⟨b, hb⟩))
  · exact ((SerreGraph.IsStableCover.step (Γ := Γ) (K := K m) (h _).choose_spec stable.sum_degree
      (step m le_rfl)).2 ⟨b, hb⟩).1
  obtain ⟨s, le, bij⟩ := Set.exists_subset_bijOn {a | Γ.source a = b.component} (Quotient.mk (orbitRel (K (m + 1)) _))
  lift s to Finset X.branches using s.toFinite
  refine ⟨s.map (.subtype _), Finset.forall_mem_map.2 fun a _ => a.2, ?_, Finset.forall_mem_map.2 le,
    Finset.forall_mem_map.2 fun a ha γ hγ h => ?_⟩
  · rw [Finset.card_map, ← Set.ncard_coe_finset, bij.ncard_eq]
    exact (bound ⟨b, hb⟩).2.1
  · exact congrArg Subtype.val
      (bij.injOn ((Finset.mem_map' _ (a := γ • a)).1 h) ha (Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩))

theorem exists_isHomologyStep (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (H : OpenNormalSubgroup P) :
    ∃ H' ≤ H, ∀ N ≤ H', IsHomologyStep (Multiplicative (ZMod p)) g (H.toSubgroup.map (Deck.mk N))
      (H'.toSubgroup.map (Deck.mk N)) := by
  have := exists_homology_openSubgroup hg hP H.toOpenSubgroup 1
  rw [pow_one] at this
  obtain ⟨f, hf, onto⟩ := this
  obtain ⟨H', h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (H.isOpen.isOpenMap_subtype_val _ (hf.isOpen_fiber 1)) ⟨(1 : H.toSubgroup), f.map_one, rfl⟩
  have le : H' ≤ H := fun _ hx => let ⟨y, _, e⟩ := h hx; e ▸ y.2
  have kills (x : H.toSubgroup) (hx : x.1 ∈ H') : f x = 1 := Subtype.val_injective.mem_set_image.1 (h hx)
  refine ⟨H', le, fun N hN => ⟨Subgroup.map_mono le, ?_⟩⟩
  have ker : (Deck.mk N).ker ≤ H'.toSubgroup := (QuotientGroup.ker_mk' _).trans_le hN
  let π := (Deck.mk N).subgroupMap H.toSubgroup
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →* _, φ.comp π = f := ⟨π.liftOfSurjective (MonoidHom.subgroupMap_surjective _ _)
    ⟨f, fun x hx => kills x (ker (congrArg Subtype.val hx))⟩, MonoidHom.liftOfRightInverse_comp ..⟩
  refine ⟨_, .mk' (fun v => .mk' (fun γ => .ofAdd ((v · |>.toAdd) ⬝ᵥ (φ γ).toAdd)) (by simp)) fun v w => ?_,
    fun v w e => funext fun i => ?_, ?_, ?_⟩
  · exact MonoidHom.ext fun _ => congrArg Multiplicative.ofAdd (add_dotProduct ..)
  · obtain ⟨x, hx : φ (π x) = _⟩ := onto (.ofAdd (Pi.single i 1))
    simpa [hx] using DFunLike.congr_fun e (π x)
  · rw [Subgroup.index_map_eq _ (f := Deck.mk N) QuotientGroup.mk_surjective (ker.trans le)]
    push_cast [hg]
    ring
  · rintro v γ ⟨x, hx, e⟩
    have : φ γ = 1 := (congrArg φ (Subtype.ext e.symm)).trans (kills ⟨x, le hx⟩ hx)
    simp [this]

end VanishingCycles

theorem exists_isDeep [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (m : ℕ) :
    ∃ H : OpenNormalSubgroup P, ∀ N ≤ H, ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing E]
      [Algebra k E] [IsFunctionRing k E] [MulSemiringAction (Deck N) E] [SMulCommClass (Deck N) k E]
      (X : Gluing k E), X.IsAdmissible (Deck N) → X.IsStable (Deck N) g →
        IsDeep X (H.toSubgroup.map (Deck.mk N)) m := by
  choose next le step using VanishingCycles.exists_isHomologyStep (by omega) hP
  let H : ℕ → OpenNormalSubgroup P := Nat.rec ⟨⊤, Subgroup.normal_top⟩ fun _ => next
  have antitone : Antitone H := antitone_nat_of_succ_le fun _ => le _
  exact ⟨H (m + 1), fun N hN k E _ _ _ _ _ _ _ _ X hX stable =>
    VanishingCycles.isDeep_of_tower (K := fun i => (H i).toSubgroup.map (Deck.mk N)) hX stable fun i hi =>
      step _ N (hN.trans (antitone (Nat.succ_le_succ hi)))⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
