import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CharZeroCountTheorem

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology

private theorem exists_sylow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {n : ℕ} (hn : n.Prime) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ¬ n ∣ H.index ∧ ∀ γ ∈ H, ∃ m : ℕ, γ ^ n ^ m ∈ U := by
  have := Fact.mk hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  obtain ⟨P⟩ : Nonempty (Sylow n (G ⧸ N.toSubgroup)) := inferInstance
  refine ⟨P.toSubgroup.comap (QuotientGroup.mk' N.toSubgroup),
    Subgroup.isOpen_mono (QuotientGroup.le_comap_mk' _ _) N.isOpen, ?_, fun γ hγ => ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact P.not_dvd_index
  · obtain ⟨m, hm⟩ := P.isPGroup' ⟨_, hγ⟩
    exact ⟨m, interior_subset (hN ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hm)))⟩

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

private theorem pow_apply_root {n : ℕ} (hn : n.Prime) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ n)
    (σ : AbsGalois p) (m : ℕ) : (σ ^ n ^ m) ζ = σ ζ := by
  have := Fact.mk hn
  rw [← hζ.autToPow_spec ℚ_[p], ← hζ.autToPow_spec ℚ_[p] σ, map_pow, Units.val_pow_eq_pow_val,
    ZMod.pow_card_pow]

theorem GaloisModel.exists_isUnipotent (M : GaloisModel Y) {n : ℕ} (hn : n.Prime) (r : ℕ) :
    ∃ (H : Subgroup (AbsGalois p)) (hle : H ≤ M.Γ) (hH : IsOpen (H : Set (AbsGalois p))),
      ¬ n ∣ H.relIndex M.Γ ∧ (M.restrict H hle hH).IsUnipotent n r := by
  have := Fact.mk hn
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  have hfin : (Tor Y (n ^ r)).Finite := Set.finite_of_ncard_pos <| by
    rw [AbsoluteGrothendieck.PicTorsionPairing.picZeroTorsionCountCharZero_holds _ Y _ _ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.2 (pow_ne_zero r hn.ne_zero))]
    exact pow_pos (pow_pos hn.pos r) _
  have hroot : ∀ᶠ γ : M.Γ in 𝓝 1, γ.1 ζ = ζ :=
    ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) ζ).preimage continuous_subtype_val).mem_nhds rfl
  have htor : ∀ᶠ γ : M.Γ in 𝓝 1, ∀ x ∈ Tor Y (n ^ r), aJ (M.ρ γ) x = x :=
    hfin.eventually_all.2 fun x _ =>
      ((M.isLocallyConstant_jacobianAction x).eventually_eq 1).mono fun _ h => h.trans (M.galoisAction_divisorClass_one x)
  obtain ⟨H, hH, hindex, hpow⟩ := exists_sylow hn (hroot.and htor)
  refine ⟨H.map M.Γ.subtype, Subgroup.map_subtype_le H, M.isOpen.isOpenMap_subtype_val _ hH, ?_,
    ⟨ζ, hζ, ?_⟩, ?_⟩
  · rwa [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective M.Γ.subtype_injective]
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨m, hm, -⟩ := hpow γ hγ
    exact (pow_apply_root hn hζ γ.1 m).symm.trans hm
  · rintro ⟨_, γ, hγ, rfl⟩
    obtain ⟨m, -, hm⟩ := hpow γ hγ
    exact ⟨m, hm⟩

end MainClauses.AnabelianReciprocity.PadicSection.Index
