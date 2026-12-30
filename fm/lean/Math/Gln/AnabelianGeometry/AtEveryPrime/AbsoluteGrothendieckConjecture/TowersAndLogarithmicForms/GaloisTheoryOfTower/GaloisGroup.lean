import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisExtension

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem ga_closedInf_atEveryPrime (hV : IsOpen (V : Set X.F)) : IsClosed ((T.D ⊓ V : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_inf]
  exact T.D_closed.inter (V.isClosed_of_isOpen hV)

theorem compactSpace_inf_of_isOpen₃_atEveryPrime (hV : IsOpen (V : Set X.F)) : CompactSpace ↥(T.D ⊓ V) :=
  isCompact_iff_compactSpace.mp (ga_closedInf_atEveryPrime T V hV).isCompact

theorem ga_fixOpenSubgroup_atEveryPrime {n : ℕ} (s : Fin n → T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ d ∈ T.D ⊓ N, ∀ i, T.a d (s i) = s i := by
  choose N hN hfix using fun i => exists_open_forall_towerAction_eq_self_atEveryPrime T (s i)
  refine ⟨⨅ i, N i, ?_, fun d hd i => hfix i d ⟨hd.1, iInf_le N i hd.2⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hN

theorem continuous_towerGaloisHom_atEveryPrime : Continuous (towerGaloisHomAtEveryPrime T V) := by
  apply continuous_of_continuousAt_one (towerGaloisHomAtEveryPrime T V)
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).mp hU
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := T.M V) (M := E)
  obtain ⟨N, hN, hfix⟩ := ga_fixOpenSubgroup_atEveryPrime T (fun i => ((s i : E) : T.KK))
  have hO : IsOpen {d : ↥(T.D ⊓ V) | (d : X.F) ∈ N} := hN.preimage continuous_subtype_val
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds N.one_mem) fun d hd => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e : ((towerGaloisHomAtEveryPrime T V d).toLinearMap.comp E.val.toLinearMap : E →ₗ[T.M V] T.KK) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hs fun i => ?_
    show towerGaloisHomAtEveryPrime T V d ((s i : E) : T.KK) = ((s i : E) : T.KK)
    rw [towerGaloisHom_apply_atEveryPrime]
    exact hfix d ⟨d.2.1, hd⟩ i
  exact congrArg (fun f => f (⟨x, hx⟩ : E)) e

theorem towerGaloisHom_surjective_atEveryPrime (hV : IsOpen (V : Set X.F)) : Function.Surjective (towerGaloisHomAtEveryPrime T V) := by
  have : IsGalois (T.M V) T.KK := isGalois_fixedField_tower_atEveryPrime T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₃_atEveryPrime T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hc : IsClosed ((towerGaloisHomAtEveryPrime T V).range : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range (continuous_towerGaloisHom_atEveryPrime T V)).isClosed
  let H : ClosedSubgroup (T.KK ≃ₐ[T.M V] T.KK) := ⟨(towerGaloisHomAtEveryPrime T V).range, hc⟩
  have hb : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    refine mem_range_algebraMap_of_infSubgroupRingAction_fixed_atEveryPrime T V x fun d => ?_
    rw [infSubgroupRingAction_apply₂_atEveryPrime, ← towerGaloisHom_apply_atEveryPrime]
    exact hx _ ⟨d, rfl⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  intro σ
  have hσ : σ ∈ H.toSubgroup := h ▸ Subgroup.mem_top σ
  obtain ⟨d, hd⟩ := hσ
  exact ⟨d, hd⟩

theorem existsUnique_algEquiv_eq_towerAction₂_atEveryPrime (hV : IsOpen (V : Set X.F)) (γ : T.KK ≃ₐ[T.M V] T.KK) :
    ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z := by
  obtain ⟨d, rfl⟩ := towerGaloisHom_surjective_atEveryPrime T V hV γ
  refine ⟨d, ⟨d.2, fun z => towerGaloisHom_apply_atEveryPrime T V d z⟩, fun d' ⟨hd', h⟩ => ?_⟩
  have := towerGaloisHom_injective_atEveryPrime T V (a₁ := ⟨d', hd'⟩) (a₂ := d) (AlgEquiv.ext fun z => by
    rw [towerGaloisHom_apply_atEveryPrime, towerGaloisHom_apply_atEveryPrime, ← h, towerGaloisHom_apply_atEveryPrime])
  exact congrArg Subtype.val this

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
