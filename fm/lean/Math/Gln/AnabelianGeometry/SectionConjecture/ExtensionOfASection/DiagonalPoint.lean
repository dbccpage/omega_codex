import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.MarkedCurve

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

theorem restr_mod {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Normal F E] (c : ValuationSubring L) (e e' : E →+* L)
    (he : ∀ x, e x ∈ c) (he' : ∀ x, e' x ∈ c) (h : ∀ a, e (algebraMap F E a) - e' (algebraMap F E a) ∈ c.nonunits) :
    ∃ σ : E ≃ₐ[F] E, ∀ x, e (σ x) - e' x ∈ c.nonunits := by
  have key (x y : E) : (IsLocalRing.residue c).comp (e.codRestrict c he) x = (IsLocalRing.residue c).comp (e'.codRestrict c he') y ↔
      e x - e' y ∈ c.nonunits := by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  obtain ⟨σ, hσ⟩ := exists_restr (F := F) _ _ fun a => (key _ _).2 (h a)
  exact ⟨σ, fun x => (key _ _).1 (hσ x)⟩

theorem transcendental_range {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {t : L} (h : Transcendental Ω t) :
    Transcendental (algebraMap Ω L).fieldRange t :=
  h.ringHom_of_comp_eq (algebraMap Ω L).rangeRestrictField (RingHom.id L) (algebraMap Ω L).rangeRestrictField_bijective.2
    Function.injective_id rfl

variable {K F F₀ Φ L F₁ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
  [Algebra F₀ (unr K F ∅)] [IsScalarTower F F₀ (unr K F ∅)] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)] [Field Φ] [Algebra F Φ]
  [Field L] [Algebra Φ L] [Algebra F L] [IsScalarTower F Φ L] [Field F₁] [Algebra (AlgebraicClosure F) F₁] [Algebra Φ F₁] [Algebra F₁ L] [Algebra (AlgebraicClosure F) L]
  [IsScalarTower Φ F₁ L] [IsScalarTower (AlgebraicClosure F) F₁ L] [IsScalarTower F (AlgebraicClosure F) L]

structure Gen (ι : (AlgebraicClosure K) →ₐ[K] unr K F ∅) (i : F →+* Φ) (z₀ : Red F₀ (AlgebraicClosure F)) (η : ValuationSubring Φ) (L : Type) [Field L] [Algebra Φ L] [Algebra F₁ L]
    (i₁ : F₀ →+* F₁) (ηb : Place (AlgebraicClosure F) F₁) : Prop where
  curve : IsCurve K F
  curve₀ : IsCurve (AlgebraicClosure K) F₀
  card : #K ≤ 𝔠
  h₀ : IsConstExt K F (AlgebraicClosure K) F₀ (algebraMap F F₀)
  hι (a) : algebraMap F₀ (unr K F ∅) (algebraMap (AlgebraicClosure K) F₀ a) = ι a
  hΩ (a) : algebraMap (AlgebraicClosure K) (AlgebraicClosure F) a = ι a
  hi : IsConstExt K F F Φ i
  hz (y y') : z₀.Sends y y' ↔ (algebraMap F₀ (unr K F ∅) y : (AlgebraicClosure F)) = y'
  m : MarkedCurve₂ K i z₀ η L i₁ ηb

def e₁ (K F L : Type) [Field K] [Field F] [Algebra K F] [Field L] [Algebra (AlgebraicClosure F) L] : unr K F ∅ →+* L :=
  (algebraMap (AlgebraicClosure F) L).comp (algebraMap (unr K F ∅) (AlgebraicClosure F))

theorem e₁_apply (a : unr K F ∅) : e₁ K F L a = algebraMap (AlgebraicClosure F) L a := rfl

theorem e₁_algebraMap (a : F) : e₁ K F L (algebraMap F _ a) = algebraMap Φ L (algebraMap F Φ a) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L]; rfl

namespace Gen
variable {ι : (AlgebraicClosure K) →ₐ[K] unr K F ∅} {i : F →+* Φ} {z₀ : Red F₀ (AlgebraicClosure F)} {η : ValuationSubring Φ} {i₁ : F₀ →+* F₁} {ηb : Place (AlgebraicClosure F) F₁}
  (G : Gen ι i z₀ η L i₁ ηb)
include G

theorem eq_of_eta {a : F₀} {b : (AlgebraicClosure F)} (h : i₁ a - algebraMap (AlgebraicClosure F) F₁ b ∈ ηb.1.nonunits) : (algebraMap F₀ (unr K F ∅) a : (AlgebraicClosure F)) = b := by
  refine eq_of_sub ηb.1 (algebraMap (AlgebraicClosure F) F₁) ηb.2.mem ?_
  simpa using sub_mem h (G.m.sends a _ ((G.hz a _).2 rfl))

theorem cardΩ : #(AlgebraicClosure F) ≤ 𝔠 := card_alg (card_curve G.curve G.card)

omit G in
theorem const_mem {c : ValuationSubring L} (hc : c.comap (algebraMap F₁ L) = ηb.1) (b : (AlgebraicClosure F)) : algebraMap (AlgebraicClosure F) L b ∈ c := by
  rw [IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L, ← ValuationSubring.mem_comap, hc]
  exact ηb.2.mem b

theorem exists_e₂ (hU : U) : ∃ (e₂ : unr K F ∅ →+* L) (c : ValuationSubring L), c.comap (algebraMap F₁ L) = ηb.1 ∧
    (∀ a, e₂ a - e₁ K F L a ∈ c.nonunits) ∧ ∀ a : F₀, e₂ (algebraMap _ _ a) = algebraMap F₁ L (i₁ a) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨e, he⟩ := hU.map K F (unr K F ∅) F Φ L ∅ {η} i ⟨.refl⟩ G.m.unr fun w hw _ => by
    by_cases h : w.comap i = ⊤
    · exact .inl h
    · exact .inr ⟨⟨h, fun a => by rw [ValuationSubring.mem_comap, G.hi.comm]; exact hw.mem _⟩, fun h => h⟩
  replace he (a : F) : e (algebraMap F _ a) = algebraMap F₁ L (i₁ (algebraMap F F₀ a)) := by
    rw [G.m.comm, ← IsScalarTower.algebraMap_apply]; exact congr($he a)
  obtain ⟨c, hc⟩ := exists_comap_eq (E := L) ηb.1
  have h1 (x) : e₁ K F L x ∈ c := const_mem hc _
  have h2 (a : F) : e (algebraMap F _ a) - e₁ K F L (algebraMap F _ a) ∈ c.nonunits := by
    rw [he, e₁_apply, IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L, ← map_sub, ← comap_nonunits, hc]
    refine G.m.sends _ _ ((G.hz _ _).2 ?_)
    rw [← IsScalarTower.algebraMap_apply]
  have h3 := mem_of_alg (F := F) c e fun a => by simpa using add_mem (c.nonunits_subset (h2 a)) (h1 (algebraMap F _ a))
  obtain ⟨σ, hσ⟩ := restr_mod c e (e₁ K F L) h3 h1 h2
  have h4 (a : F) : e (σ (algebraMap F _ a)) = algebraMap F₁ L (i₁ (algebraMap F F₀ a)) := by rw [σ.commutes, he]
  refine ⟨e.comp (σ : unr K F ∅ →+* unr K F ∅), c, hc, hσ, fun a => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_restr (F := K) ((e₁ K F L).comp (ι : (AlgebraicClosure K) →+* unr K F ∅)) ((e.comp (σ : unr K F ∅ →+* unr K F ∅)).comp (ι : (AlgebraicClosure K) →+* unr K F ∅)) fun a => by
    change e₁ K F L (ι _) = e (σ (ι _))
    rw [ι.commutes, IsScalarTower.algebraMap_apply K F (unr K F ∅), h4, e₁_algebraMap (Φ := Φ), G.m.comm, G.hi.comm,
      ← IsScalarTower.algebraMap_apply Φ F₁ L]
  refine congr($(hom_ext G.h₀ ((e.comp (σ : unr K F ∅ →+* unr K F ∅)).comp (algebraMap F₀ _)) ((algebraMap F₁ L).comp i₁) (fun a => ?_) fun b => ?_) a)
  · change e (σ (algebraMap F₀ _ _)) = _
    rw [← IsScalarTower.algebraMap_apply, h4]; rfl
  · change e (σ (algebraMap F₀ _ _)) = algebraMap F₁ L (i₁ _)
    have h5 : e₁ K F L (ι (ρ b)) = e (σ (ι b)) := hρ b
    have h6 : ι (ρ b) = ι b := eq_of_sub c (e₁ K F L) h1 (h5 ▸ hσ _)
    rw [G.hι, ← h5, h6, G.m.ce.comm, ← IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L, G.hΩ, e₁_apply]

variable {e₂ : unr K F ∅ →+* L} (he : ∀ a : F₀, e₂ (algebraMap _ _ a) = algebraMap F₁ L (i₁ a))
include he

theorem e₂_algebraMap (a : F) : e₂ (algebraMap F _ a) = algebraMap Φ L (i a) := by
  rw [IsScalarTower.algebraMap_apply F F₀, he, G.m.comm, ← IsScalarTower.algebraMap_apply]

theorem e₂_ι (a) : e₂ (ι a) = e₁ K F L (ι a) := by
  rw [← G.hι, he, G.hι, G.m.ce.comm, ← IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L, G.hΩ, e₁_apply]

theorem exists_over (hC : ConstExt) (τ : FundamentalGroupOutside K F ∅) (hτ : ∀ a, τ (ι a) = ι a) : ∃ δ : L ≃ₐ[F₁] L, ∀ a, δ (e₂ a) = e₂ (τ a) := by
  have := G.m.galois₂
  let : Algebra (AlgebraicClosure K) (unr K F ∅) := (ι : (AlgebraicClosure K) →+* unr K F ∅).toAlgebra
  have : IsScalarTower (AlgebraicClosure K) F₀ (unr K F ∅) := .of_algebraMap_eq fun a => (G.hι a).symm
  have : Algebra.IsAlgebraic F₀ (unr K F ∅) := .tower_top (K := F) F₀
  have h0 (a : F₀) : τ (algebraMap _ _ a) = algebraMap _ _ a :=
    congr($(hom_ext G.h₀ ((τ : unr K F ∅ →+* unr K F ∅).comp (algebraMap F₀ _)) (algebraMap F₀ _) (fun a => by
      change τ _ = _
      rw [← IsScalarTower.algebraMap_apply, τ.commutes]) fun b => by
      change τ _ = _
      rw [G.hι, hτ]) a)
  let L' := IntermediateField.adjoin (AlgebraicClosure F) (Set.range e₂)
  let e : unr K F ∅ →+* L' := e₂.codRestrict L' fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := G.m.ce.free
  have ht' : Transcendental (AlgebraicClosure F) (e₂ (algebraMap F₀ _ t)) := by
    rw [he]; exact (transcendental_algebraMap_iff (algebraMap F₁ L).injective).2 ht
  have h1 (a : (AlgebraicClosure K)) : e₂ (ι a) = algebraMap (AlgebraicClosure F) L (algebraMap (AlgebraicClosure K) (AlgebraicClosure F) a) := by rw [G.e₂_ι he, G.hΩ, e₁_apply]
  have ce : IsConstExt (AlgebraicClosure K) (unr K F ∅) (AlgebraicClosure F) L' e := ⟨fun a => Subtype.ext (h1 a),
    ⟨algebraMap F₀ _ t, (transcendental_algebraMap_iff (algebraMap L' L).injective).1 ht'⟩, by
      apply IntermediateField.map_injective L'.val
      rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      rfl⟩
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := (hC.disjoint (AlgebraicClosure K) (unr K F ∅) (AlgebraicClosure F) L' e (trdeg_eq_one G.curve₀)
    (fun a ha => minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible (AlgebraicClosure K) (minpoly.irreducible ha.isIntegral))) ce).2.1
    L (e₂.comp (τ : unr K F ∅ →+* unr K F ∅)) (algebraMap (AlgebraicClosure F) L) (fun a => by
      change e₂ (τ (ι a)) = _
      rw [hτ, h1]) ⟨algebraMap F₀ _ t, by
      change Transcendental _ (e₂ (τ _))
      rw [h0]; exact transcendental_range ht'⟩
  have h2 (b : F₁) : algebraMap F₁ L b ∈ L' := by
    have : L'.comap (IsScalarTower.toAlgHom (AlgebraicClosure F) F₁ L) = ⊤ := by
      rw [eq_top_iff, ← G.m.ce.top, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨_, he a⟩
    exact this.ge (IntermediateField.mem_top (x := b))
  have h3 := hom_ext G.m.ce (u.comp ((algebraMap F₁ L).codRestrict L' h2)) (algebraMap F₁ L) (fun a => by
    have : u (e (algebraMap F₀ _ a)) = e₂ (τ _) := congr($hu (algebraMap F₀ _ a))
    rw [h0, he] at this
    exact (congrArg u (Subtype.ext (he a).symm)).trans this) fun b => by
    rw [← IsScalarTower.algebraMap_apply]
    exact (congrArg u (Subtype.ext (IsScalarTower.algebraMap_apply (AlgebraicClosure F) F₁ L b).symm)).trans congr($hu' b)
  obtain ⟨δ, hδ⟩ := exists_lift (F := F₁) (algebraMap L' L) u fun b => ⟨⟨_, h2 b⟩, rfl, congr($h3 b)⟩
  exact ⟨δ, fun a => (hδ (e a)).trans congr($hu a)⟩
end Gen

end SectionsAndComplements.FunctionField₂.SectionExtension₂
