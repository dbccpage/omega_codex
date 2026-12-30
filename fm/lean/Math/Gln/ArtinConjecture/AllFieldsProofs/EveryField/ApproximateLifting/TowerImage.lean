import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem Mono.above_mono {T T' : Finset ℕ} (h : T ⊆ T') : above p T ⊆ above p T' :=
  fun _ ⟨l, hl, e⟩ => ⟨l, h hl, e⟩

omit [Fact p.Prime] in
theorem Mono.isStable_above (H : Subgroup (𝔾 p)) (T : Finset ℕ) : IsStable H (above p T) :=
  fun _ _ _ ⟨l, hl, e⟩ => ⟨l, hl, by simpa using e⟩

omit [Fact p.Prime] in
theorem Mono.notMem_pPlaces {T : Finset ℕ} (h : p ∈ T) {w : Place p} (hw : w ∉ above p T) : w ∉ pPlaces p :=
  fun hp => hw ⟨p, h, hp⟩

theorem further_mono {D D' : Setting p} {T T' T'' : Finset ℕ} (h : T' ⊆ T'') (a : Further D T T'' D') : Further D T T' D' := by
  obtain ⟨F', hF, s, e⟩ := a
  refine ⟨F', hF, ?_, e⟩
  refine Relation.ReflTransGen.mono (fun F₁ F₂ t => ⟨t.galois, t.prime, t.split,
    let ⟨w, hw, u⟩ := t.ram
    ⟨w, fun m => hw (Mono.above_mono h m), u⟩⟩) _ _ s

theorem guards_mono {D : Setting p} {T T' T'' : Finset ℕ} (h : T' ⊆ T'') (G : Guards D T T') : Guards D T T'' :=
  ⟨G.notMem, h G.mem, fun w hw => G.unr w fun m => hw (Mono.above_mono h m)⟩

theorem Mono.ramKer_le_Γ {D : Setting p} {T T' : Finset ℕ} (G : Guards D T T') :
    ramKer D.F.toSubgroup (above p T') ≤ D.Γ :=
  (ramKer_le_iff (Mono.isStable_above _ T') D.isClosed_Γ).2 fun w hw _ hg =>
    D.mem_Γ.2 ⟨G.unr w hw hg, Place.eps_eq_one_of_mem_I (Mono.notMem_pPlaces G.mem hw) hg.1⟩

theorem Mono.eq_one_of_mem_ramKer {D : Setting p} {T T' : Finset ℕ} (G : Guards D T T') {M : Type} [Monoid M]
    {r : 𝔾 p → M} (mul : ∀ g ∈ D.K.G, ∀ h ∈ D.K.G, r (g * h) = r g * r h) (cl : IsClosed {g : D.K.G | r g = 1})
    (fx : ∀ g ∈ D.K.G, toAbsoluteGalois p g = 1 → r g = 1)
    (unr : ∀ w : Place p, w.IsFixed → w ∉ above p T' → ∀ g ∈ w.I ⊓ D.K.G, r g = 1)
    {n : 𝔾 p} (hn : n ∈ ramKer D.F.toSubgroup (above p T')) : r n = 1 := by
  have one : r 1 = 1 := fx 1 (one_mem _) (map_one _)
  let H : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ D.K.G ∧ r g = 1}
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [mul _ ha.1 _ hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e := mul _ ha.1 _ (inv_mem ha.1)
        rw [mul_inv_cancel, one, ha.2, one_mul] at e
        exact e.symm⟩ }
  have hH : IsClosed (H : Set (𝔾 p)) := by
    have e : (H : Set (𝔾 p)) = Subtype.val '' {g : D.K.G | r g = 1} := by
      ext g
      exact ⟨fun hg => ⟨⟨g, hg.1⟩, hg.2, rfl⟩, by rintro ⟨⟨x, hx⟩, hr, rfl⟩; exact ⟨hx, hr⟩⟩
    rw [e]
    exact D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl
  have le : ramKer D.F.toSubgroup (above p T') ≤ H := by
    refine (ramKer_le_iff (Mono.isStable_above _ T') hH).2 fun w hw g hg => ?_
    have hK : g ∈ D.K.G := D.Γ_le_K (Mono.ramKer_le_Γ G (I_le_ramKer _ hw hg))
    refine ⟨hK, ?_⟩
    by_cases hf : w.IsFixed
    · exact unr w hf hw g ⟨hg.1, hK⟩
    · exact fx g hK (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hf hg.1)
  exact (le hn).2

theorem image_keep {D D' : Setting p} {T T' : Finset ℕ} (G : Guards D T T') (a : Further D T T' D') {M : Type} [Monoid M] {r : 𝔾 p → M}
    (mul : ∀ g ∈ D.K.G, ∀ h ∈ D.K.G, r (g * h) = r g * r h) (cl : IsClosed {g : D.K.G | r g = 1})
    (fx : ∀ g ∈ D.K.G, toAbsoluteGalois p g = 1 → r g = 1)
    (unr : ∀ w : Place p, w.IsFixed → w ∉ above p T' → ∀ g ∈ w.I ⊓ D.K.G, r g = 1) : r '' D'.Γ = r '' D.Γ := by
  obtain ⟨F', hF, s, rfl⟩ := a
  refine Set.Subset.antisymm (Set.image_mono fun g hg => ⟨hg.1.1, hg.2⟩) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, hn⟩ := s.disjoint g (D.K_le_F (D.Γ_le_K hg))
  have hnΓ : x⁻¹ * g ∈ D.Γ := Mono.ramKer_le_Γ G hn
  have hxΓ : x ∈ D.Γ := by
    have e : g * (x⁻¹ * g)⁻¹ = x := by group
    exact e ▸ mul_mem hg (inv_mem hnΓ)
  refine ⟨x, ⟨⟨hxΓ.1, hx⟩, hxΓ.2⟩, ?_⟩
  have e := mul x (D.Γ_le_K hxΓ) _ (D.Γ_le_K hnΓ)
  rw [mul_inv_cancel_left, Mono.eq_one_of_mem_ramKer G mul cl fx unr hn, mul_one] at e
  exact e.symm

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
