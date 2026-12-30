import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Irreducible
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Monsky

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Topology Module AnabelianReciprocityLaw Density

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p}
  {A V : Subgroup X.Δ} (le : A ≤ V) {t : Character p V} {Ψ : Automorphism p → MulAut X.Δ}

variable (t) in
def restriction : cohomology t →ₗ[PadicAlgCl p] cohomology (t.comp (Subgroup.inclusion le)) :=
  (LinearMap.funLeft _ _ (Subgroup.inclusion le)).restrict fun _ =>
    comp_mem_cohomology (Subgroup.inclusion le) (continuous_inclusion le) fun _ => rfl

theorem isOpen_ker_restrict (ht : IsOpen (t.ker : Set V)) : IsOpen ((t.comp (Subgroup.inclusion le)).ker : Set A) :=
  ht.preimage (continuous_inclusion le)

theorem IsPiece.eventually_isLocallyIrreducible (piece : IsPiece X ι A) (surface : IsProSurfaceGroup p g X.Δ)
    (hg : 1 ≤ g) (hV : IsOpen (V : Set X.Δ)) (extend : ∀ s : Character p A, IsOpen (s.ker : Set A) →
      ∃ t : Character p V, IsOpen (t.ker : Set V) ∧ t.comp (Subgroup.inclusion le) = s) :
    ∀ᶠ t in generic p V, IsLocallyIrreducible ι (t.comp (Subgroup.inclusion le)) := by
  have := compactSpace_of_isOpen hV
  obtain ⟨δ, iwasawa, ⟨s, hs, ne⟩, h⟩ := piece.exists_isIwasawa surface.1
  obtain ⟨t₀, h₀, rfl⟩ := extend s hs
  have restricted : IsIwasawa fun t : Character p V => δ (t.comp (Subgroup.inclusion le)) := isIwasawa_iff.2 fun U => by
    obtain ⟨μ, hμ⟩ := isIwasawa_iff.1 iwasawa
      ⟨U.toOpenSubgroup.comap (Subgroup.inclusion le) (continuous_inclusion le), U.isNormal'.comap _⟩
    refine ⟨μ.mapDomain (Subgroup.inclusion le), fun t ht => ?_⟩
    rw [Finsupp.linearCombination_mapDomain]
    exact hμ _ fun _ hy => ht hy
  filter_upwards [monsky (surface.of_isOpen hg hV) _ t₀ restricted h₀ ne, eventually_isOpen_ker] with t ne ht
  exact h _ (isOpen_ker_restrict le ht) ne

variable (t) in
structure Intertwines (α : MulAut V) (κ : MulAut A) : Prop where
  fixes : FixesCharacter (t.comp (Subgroup.inclusion le)) κ
  apply : ∀ f, restriction le t (pullback t t α f) = pullback _ _ κ (restriction le t f)

variable (induces : (Marking.id X).Induces ι (localGalois p) Ψ) (hV : IsOpen (V : Set X.Δ))
  (ht : IsOpen (t.ker : Set V))
include induces hV ht

theorem eventually_intertwines : ∃ U ∈ 𝓝 (1 : X.E), ∀ᶠ σ : Gal(PadicAlgCl p/ℚ_[p]) in 𝓝 1, ∀ e ∈ U, ∀ κ,
    ActsBy X ι A e σ κ → Intertwines le t (restrictAut V (Ψ σ.toRingEquiv)) κ := by
  have level := induces.restrict hV
  obtain ⟨N, hN⟩ := ((Marking.id X).restrict V hV).exists_openNormalSubgroup (ht.mem_nhds (one_mem _))
  refine ⟨_, N.toOpenSubgroup.mem_nhds_one, ?_⟩
  filter_upwards [eventually_map.1 ((level _ N.toOpenSubgroup.mem_nhds_one).and (level.tendsToOne.fixesCharacter ht))]
    with σ ⟨⟨e', he', above, conj⟩, fixes⟩ e he κ acts
  simp only [Function.comp_apply] at conj fixes
  generalize restrictAut V (Ψ σ.toRingEquiv) = α at conj fixes
  have same : X.proj e = X.proj e' := AlgEquiv.ext fun z => ι.injective ((acts.1 z).trans (above z).symm)
  obtain ⟨w, hw : t w = 1, eq⟩ := hN ⟨e * e'⁻¹, by simp [same]⟩ (N.toSubgroup.mul_mem he (N.toSubgroup.inv_mem he'))
  have inner (y : A) : Subgroup.inclusion le (κ y) = w * α (Subgroup.inclusion le y) * w⁻¹ := by
    have value : (α (Subgroup.inclusion le y)).1.1 = e' * y.1.1 * e'⁻¹ := conj _
    refine Subtype.ext (Subtype.ext (show (κ y).1.1 = w.1.1 * (α (Subgroup.inclusion le y)).1.1 * w.1.1⁻¹ from ?_))
    rw [acts.2, value, show w.1.1 = e * e'⁻¹ from congrArg Subtype.val eq]
    group
  have keeps : FixesCharacter (t.comp (Subgroup.inclusion le)) κ :=
    ⟨acts.continuous, fun y => by simp [inner, fixes.apply_eq]⟩
  refine ⟨keeps, fun f => Subtype.ext (funext fun y => ?_)⟩
  rw [keeps.coe_pullback]
  change (pullback t t α f).1 (Subgroup.inclusion le y) = f.1 (Subgroup.inclusion le (κ y))
  rw [fixes.coe_pullback, inner, f.2.2, hw]
  simp

theorem HasLifts.eventually {R : Gal(PadicAlgCl p/ℚ_[p]) → MulAut A → Prop} (lifts : HasLifts X ι A R) :
    ∀ᶠ σ in 𝓝 1, ∃ κ, R σ κ ∧ Intertwines le t (restrictAut V (Ψ σ.toRingEquiv)) κ := by
  obtain ⟨U, hU, h⟩ := eventually_intertwines le induces hV ht
  filter_upwards [h, lifts U hU] with σ h ⟨e, he, κ, acts, hκ⟩
  exact ⟨κ, hκ, h e he κ acts⟩

theorem IsLocallyIrreducible.map_restriction (h : IsLocallyIrreducible ι (t.comp (Subgroup.inclusion le)))
    (W : Submodule (PadicAlgCl p) (cohomology t))
    (stable : ∀ᶠ σ in localGalois p, ∀ f ∈ W, pullback t t (restrictAut V (Ψ σ)) f ∈ W) :
    W.map (restriction le t) = ⊥ ∨ W.map (restriction le t) = ⊤ := by
  obtain ⟨U, hU, near⟩ := eventually_intertwines le induces hV ht
  refine h.irreducible U hU _ (near.and (eventually_map.1 stable)) _ ?_
  rintro κ ⟨e, he, σ, hσ, acts⟩ _ ⟨f, hf, rfl⟩
  exact ⟨_, hσ.2 f hf, (hσ.1 e he κ acts).apply f⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
