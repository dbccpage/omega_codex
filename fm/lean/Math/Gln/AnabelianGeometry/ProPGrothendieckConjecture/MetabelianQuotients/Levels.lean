import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.TowerRestriction

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)

theorem exists_algHom_transport_intermediateField_eq {k A B : Type} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B] {L L' : IntermediateField k A} (h : L = L')
    (f : L →ₐ[k] B) : ∃ f' : L' →ₐ[k] B, ∀ (z : L) (z' : L'), z'.1 = z.1 → f' z' = f z := by
  subst h
  exact ⟨f, fun z z' e => congrArg f (Subtype.ext e)⟩

theorem exists_val_eq_of_intermediateField_eq {k A : Type} [Field k] [Field A] [Algebra k A] {L L' : IntermediateField k A} (h : L = L') (z : L) :
    ∃ z' : L', z'.1 = z.1 := ⟨⟨z.1, h ▸ z.2⟩, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {V : Subgroup G} (hV : IsOpen (V : Set G))
  (T T' : BranchedGaloisCover (Qb p) G) (f : fx (Qb p) T'.af V →ₐ[Qb p] T.KK)
  (f' : fx (Qb p) (T'.af.comp V.subtype) ⊤ →ₐ[Qb p] T.KK) (h : ∀ z z', z'.1 = z.1 → f' z' = f z)
include h

theorem inducesIdentityOnForms_towerRestrict (H : InducesIdentityOnForms p T T' V f) : InducesIdentityOnForms p (towerRestrict T V hV) (towerRestrict T' V hV) ⊤ f' := by
  classical
  obtain ⟨U, hU, hO, H⟩ := H
  refine ⟨U.comap V.subtype, le_top, hO.preimage continuous_subtype_val,
    fun Ω _ e e' γ hf d hd d' _ h1 h2 w hw => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w' : G → ℂ_[p], w = fun v : V => w' v.1 :=
    ⟨fun x => if hx : x ∈ V then w ⟨x, hx⟩ else 0, funext fun v => by simp only [dif_pos v.2]⟩
  subst hw'
  refine H Ω e e' γ (fun z => ?_) d.1 hd d'.1 d'.2 h1 h2 w' ((weight_iff_towerRestrict p hV T' w').2 hw)
  obtain ⟨z', hz⟩ := exists_val_eq_of_intermediateField_eq (fx_comp_subtype_top T'.af V).symm z
  exact (congrArg e' hz.symm).trans ((hf z').trans (congrArg e (h z z' hz)))

theorem inducesIdentityOnForms_of_towerRestrict (H : InducesIdentityOnForms p (towerRestrict T V hV) (towerRestrict T' V hV) ⊤ f') : InducesIdentityOnForms p T T' V f := by
  obtain ⟨U, -, hO, H⟩ := H
  refine ⟨U.map V.subtype, Subgroup.map_subtype_le _, hV.isOpenMap_subtype_val _ hO, fun Ω _ e e' γ hf => ?_⟩
  rintro _ ⟨d, hd, rfl⟩ d' hd' h1 h2 w hw
  refine H Ω e e' γ (fun z' => ?_) d hd ⟨d', hd'⟩ trivial h1 h2 _ ((weight_iff_towerRestrict p hV T' w).1 hw)
  obtain ⟨z, hz⟩ := exists_val_eq_of_intermediateField_eq (fx_comp_subtype_top T'.af V) z'
  exact (congrArg e' hz.symm).trans ((hf z).trans (congrArg e (h z z' hz.symm).symm))
end

theorem compactGroupEighthProperty_of_sixth_seventh : compactGroupSixthProperty → compactGroupSeventhProperty → compactGroupEighthProperty := by
  intro hQ hW p _ G _ _ _ _ _ _ T T' N V hM hS hN hV
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hM' := Met_towerRestrict_top hV p hM hN
  obtain ⟨f' : fx (Qb p) (T'.af.comp V.subtype) ⊤ →ₐ[Qb p] T.KK, hf⟩ := hQ p V _ _ hM' (st_towerRestrict hV p hS)
  obtain ⟨f, h⟩ := exists_algHom_transport_intermediateField_eq (fx_comp_subtype_top T'.af V) f'
  refine ⟨f, inducesIdentityOnForms_of_towerRestrict p hV T T' f f' (fun z z' e => (h z' z e.symm).symm) hf, fun g hg => ?_⟩
  obtain ⟨g', h'⟩ := exists_algHom_transport_intermediateField_eq (fx_comp_subtype_top T'.af V).symm g
  have e : g' = f' := hW p V _ _ hM' _ _ (inducesIdentityOnForms_towerRestrict p hV T T' g g' h' hg) hf
  refine AlgHom.ext fun z => ?_
  obtain ⟨z', hz⟩ := exists_val_eq_of_intermediateField_eq (fx_comp_subtype_top T'.af V).symm z
  rw [← h' z z' hz, e, h z' z hz.symm]
end ProPGrothendieck.MetabelianQuotients
