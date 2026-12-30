import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

theorem fullTowerSolutionEqTop_of_genus_galois (hGN : GenusBasicProperties k) (hGA : TowerGaloisCorrespondence k Q) : FullTowerSolutionEqTop k Q := by
  rintro T n K1 h2 hT ⟨T1, θ, hT1, hθ, rfl⟩
  obtain ⟨m, g, -⟩ := hGA T
  obtain ⟨m1, g1, -⟩ := hGA T1
  have hle : ∀ V, (fx k T1.af V).map θ ≤ fx k T.af V := by
    rintro V _ ⟨z, hz, rfl⟩
    refine (m V _).2 fun d hd => ?_
    change T.af d (θ z) = θ z
    rw [← hθ d z, (m1 V z).1 hz d hd]
  let j : fx k T1.af ⊤ →ₐ[k] fx k T.af ⊤ :=
    (θ.comp (fx k T1.af ⊤).val).codRestrict (fx k T.af ⊤).toSubalgebra fun z => hle ⊤ ⟨z.1, z.2, rfl⟩
  have hj : j.fieldRange ≠ ⊥ := fun hb => by
    obtain ⟨_, _, _, -⟩ := hT1.1
    have hx : j (algebraMap (RatFunc k) _ RatFunc.X) ∈ (⊥ : IntermediateField k _) := hb ▸ ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := mem_bot.1 hx
    rw [← j.commutes, IsScalarTower.algebraMap_apply k (RatFunc k) (fx k T1.af ⊤)] at hc
    exact RatFunc.transcendental_X (K := k)
      ((algebraMap (RatFunc k) _).injective (j.injective hc) ▸ isAlgebraic_algebraMap c)
  obtain ⟨n', -, hn', hs⟩ := (hGN _ _ n hT.1).2 j hj
  have e : n' = n := ((hGN _ _ n hT1.1).1 (RingEquiv.refl k) (RingEquiv.refl _) (fun _ => rfl) n').1 hn'
  have htop : (fx k T1.af ⊤).map θ = fx k T.af ⊤ := le_antisymm (hle ⊤) fun z hz => by
    obtain ⟨w, hw⟩ := hs (e ▸ h2) e ⟨z, hz⟩
    exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
  refine eq_top_iff.2 fun z _ => ?_
  let V : Subgroup Q :=
    { carrier := {d | T.af d z = z}
      mul_mem' := fun {c d} hc hd => by
        change T.af (c * d) z = z
        rw [map_mul]
        change T.af c (T.af d z) = z
        rw [hd, hc]
      one_mem' := by
        change T.af 1 z = z
        rw [map_one]
        rfl
      inv_mem' := fun {c} hc => by
        change T.af c⁻¹ z = z
        rw [map_inv]
        exact (T.af c).symm_apply_eq.2 hc.symm }
  have hV : IsOpen (V : Set Q) := T.lin.2 z
  have hi : V.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen V hV
    exact Subgroup.index_ne_zero_of_finite
  have a0 : fx k T1.af ⊤ ≤ fx k T1.af V := fun w hw => (m1 V w).2 fun d _ => (m1 ⊤ w).1 hw d trivial
  have a1 := (g V hV).2.1
  have a2 := (g1 V hV).2.1
  rw [← relfinrank_map_map _ _ θ] at a2
  have a3 := relfinrank_mul_relfinrank (map_mono θ a0) (hle V)
  rw [a2, htop, a1] at a3
  have a4 := relfinrank_eq_one_iff.1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (a3.trans (mul_one _).symm))
  obtain ⟨w, -, hw⟩ := a4 ((m V z).2 fun d hd => hd)
  exact ⟨w, hw⟩

theorem exists_full_tower_trivial_group (n : ℕ) : ∃ T : BranchedGaloisCover k PUnit, T.IsFreeOnPlacesWithGenus n ∧ T.Sol n ⊤ := by
  obtain ⟨M, _, _, h, -⟩ := exists_function_field_of_genus k n
  have ht : fx k (1 : PUnit →* RingAut M) ⊤ = ⊤ := eq_top_iff.2 fun z _ => subset_adjoin _ _ fun _ _ => rfl
  have hg : IsFunctionFieldOfGenus k (fx k (1 : PUnit →* RingAut M) ⊤) n :=
    ((genusBasicProperties_holds k M _ n h).1 (RingEquiv.refl k) ((equivOfEq ht).trans topEquiv).symm.toRingEquiv
      (fun c => AlgEquiv.commutes _ c) n).2 rfl
  let T : BranchedGaloisCover k PUnit := ⟨M, 1, ⟨fun _ _ => rfl, fun _ => isOpen_discrete _⟩, fun _ _ _ => rfl, ⟨n, hg⟩,
    ∅, fun _ _ hd => absurd rfl hd⟩
  have hF : T.IsFreeOnPlacesWithGenus n := ⟨hg, fun _ _ _ => rfl⟩
  exact ⟨T, hF, T, AlgHom.id k M, hF, fun _ _ => rfl, eq_top_iff.2 fun z _ => ⟨z, rfl⟩⟩

end ProPGrothendieck
