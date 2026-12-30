import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}

theorem ringHom_eq_on_adjoin_simple {R : Type} [Field R] (f g : KK →+* R)
    (hs : ∀ s : Qb p, f (algebraMap (Qb p) KK s) = g (algebraMap (Qb p) KK s)) (ht : f t = g t) {z : KK}
    (hz : z ∈ (Qb p)⟮t⟯) : f z = g z := by
  have h : ((Qb p)⟮t⟯ : IntermediateField (Qb p) KK).toSubfield ≤ RingHom.eqLocusField f g := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨s, rfl⟩ | h)
    · exact hs s
    · rw [Set.mem_singleton_iff.1 h]; exact ht
  exact h hz

theorem action_fixes_adjoin_of_snd_eq_one (hT : IsGaloisFieldOverLine pr x p ι N ac t y) {g : Gam pr p ι} (hg : (g : E × padicAbsGaloisGroup p).2 = 1) {z : KK}
    (hz : z ∈ (Qb p)⟮t⟯) : ac g z = z :=
  ringHom_eq_on_adjoin_simple (t := t) (ac g).toRingHom (RingHom.id KK) (fun s ↦ by
    change ac g (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK s
    rw [hT.semi, hg]; rfl) (hT.act_fixes_t g) hz

theorem pr_fst_eq_one_of_snd_eq_one {g : Gam pr p ι} (hg : (g : E × padicAbsGaloisGroup p).2 = 1) : pr (g : E × padicAbsGaloisGroup p).1 = 1 := by
  ext z
  apply ι.injective
  rw [g.prop z, hg]
  rfl

theorem snd_eq_and_mk_fst_eq_of_action (hT : IsGaloisFieldOverLine pr x p ι N ac t y) {g g' : Gam pr p ι} (h : ∀ z : KK, ac g z = ac g' z) :
    (g : E × padicAbsGaloisGroup p).2 = (g' : E × padicAbsGaloisGroup p).2 ∧
      (((g : E × padicAbsGaloisGroup p).1 : E) : E ⧸ N) = (((g' : E × padicAbsGaloisGroup p).1 : E) : E ⧸ N) := by
  have hs : (g : E × padicAbsGaloisGroup p).2 = (g' : E × padicAbsGaloisGroup p).2 := AlgEquiv.ext fun s ↦
    (algebraMap (Qb p) KK).injective (by rw [← hT.semi, ← hT.semi, h])
  refine ⟨hs, ?_⟩
  have he : ac g = ac g' := RingEquiv.ext h
  have h1 : ac (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have h2 : ((g⁻¹ * g' : Gam pr p ι) : E × padicAbsGaloisGroup p).2 = 1 := by
    change (g : E × padicAbsGaloisGroup p).2⁻¹ * (g' : E × padicAbsGaloisGroup p).2 = 1
    rw [hs, inv_mul_cancel]
  have h3 := (hT.ker _ h2).1 h1
  rw [QuotientGroup.eq]
  exact h3

theorem isLocallyConstant_fieldAction (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (z : KK) : IsLocallyConstant (fun g : Gam pr p ι ↦ ac g z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h0 : g⁻¹ * g ∈ {g' : Gam pr p ι | ac g' z = z} := by
    show ac (g⁻¹ * g) z = z
    rw [inv_mul_cancel, map_one]; rfl
  have h1 : (fun g' : Gam pr p ι ↦ g⁻¹ * g') ⁻¹' {g' | ac g' z = z} ∈ nhds g :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ((hT.cont z).mem_nhds h0)
  filter_upwards [h1] with g' hg'
  have h2 : (ac g).symm (ac g' z) = z := by
    have h3 : ac (g⁻¹ * g') z = z := hg'
    rw [map_mul, map_inv] at h3
    exact h3
  calc ac g' z = ac g ((ac g).symm (ac g' z)) := ((ac g).apply_symm_apply _).symm
    _ = ac g z := by rw [h2]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
