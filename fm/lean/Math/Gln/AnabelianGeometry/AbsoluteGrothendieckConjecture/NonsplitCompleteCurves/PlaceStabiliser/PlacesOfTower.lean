import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.PlaceStabiliser.CrossedProductTopology

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem sk_place (k K : Type) [Field k] [Field K] [Algebra (RatFunc k) K] [Algebra k K]
    [IsScalarTower k (RatFunc k) K] : Nonempty (Place k K) := by
  let f : Polynomial k →+* K := (algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))
  have hf : Function.Injective f := (algebraMap (RatFunc k) K).injective.comp (RatFunc.algebraMap_injective k)
  let e : Polynomial k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let g : f.range →+* k := (Polynomial.evalRingHom 0).comp e.symm.toRingHom
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker g) (RingHom.ker_ne_top g)
  have hx : f Polynomial.X ∈ V.nonunits := h2 ⟨e Polynomial.X, by
    show g (e Polynomial.X) = 0
    simp [g], rfl⟩
  have hx0 : f Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (hf (h.trans (map_zero f).symm))
  refine ⟨⟨V, fun c => ?_, fun h => ?_⟩⟩
  · refine h1 ⟨Polynomial.C c, ?_⟩
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K, IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]
    rfl
  · rw [← inv_inv (f Polynomial.X)] at hx
    rcases V.inv_mem_nonunits_iff.1 hx with h3 | h3
    · exact hx0 (inv_eq_zero.1 h3)
    · exact h3 (h ▸ trivial)

variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : ClosedSurfaceGroupGalois.L0.Arith X}

theorem sk_fix_fin (T : Pre0 A) (S : Set T.KK) (hS : S.Finite) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : CrossedProduct A).left ∈ N → (((e : CrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → ∀ z ∈ S, T.act e z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, ⊤, by simp, by simp, fun _ _ _ z hz => hz.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨N, U, hN, hU, h⟩ := ih
    obtain ⟨N', U', hN', hU', h'⟩ := T.cont z
    refine ⟨N ⊓ N', U ⊓ U', hN.inter hN', hU.inter hU', fun e h1 h2 w hw => ?_⟩
    rcases hw with rfl | hw
    · exact h' e h1.2 h2.2
    · exact h e h1.1 h2.1 w hw

theorem sk_fix_place (hG : GaloisTheoryStatement p) (T : Pre0 A) (O : Place (Qb p) T.KK) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : CrossedProduct A).left ∈ N → (((e : CrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ T.act e z ∈ O.1 := by
  classical
  have hg := hG X A T ⊤ (by simp)
  have := hg.1
  obtain ⟨t, htM, ht0, htv, -⟩ := (hg.2.2.2.2.2.1 O).1
  have hs : t⁻¹ ∉ O.1 := fun h => by
    have h1 := (O.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))] at h1
    exact absurd htv (not_lt.2 h1)
  let t' : T.M ⊤ := ⟨t, htM⟩
  have ht' : t' ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hfin := AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.geo_fin_small (k := Qb p) (G := T.M ⊤)
    (fun _ hp hirr => finite_liesOver_thm (F := T.M ⊤) hp hirr) (finite_liesOverInfty_thm (F := T.M ⊤)) t' ht'
  let sep : Place (Qb p) (T.M ⊤) → T.KK := fun b =>
    if h : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) then (h.choose : T.M ⊤) else 0
  obtain ⟨N, U, hN, hU, h⟩ := sk_fix_fin T (insert t (sep '' _)) ((hfin.image sep).insert t)
  refine ⟨N, U, hN, hU, fun e h1 h2 => ?_⟩
  have het : T.act e t = t := h e h1 h2 t (Or.inl rfl)
  let V : ValuationSubring (T.M ⊤) := O.1.comap ((T.act e).toRingHom.comp (algebraMap (T.M ⊤) T.KK))
  have hV : ∀ z : T.M ⊤, z ∈ V ↔ T.act e z ∈ O.1 := fun z => Iff.rfl
  have hVt : t'⁻¹ ∉ V := by
    rw [hV]
    change T.act e t⁻¹ ∉ O.1
    rw [map_inv₀, het]; exact hs
  let b : Place (Qb p) (T.M ⊤) := ⟨V, fun c => by
    rw [hV]
    change T.act e (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [T.semi]; exact O.2.1 _, fun h => hVt (h ▸ trivial)⟩
  have hb : b.1.valuation t' < 1 := by
    refine not_le.1 fun h1 => hVt ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  by_contra hn
  have hex : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) := by
    by_contra hx
    exact hn fun z hz => not_not.1 fun h' => hx ⟨⟨z, hz⟩, h'⟩
  have h3 := h e h1 h2 (sep b) (Or.inr ⟨b, hb, rfl⟩)
  simp only [sep, dif_pos hex] at h3
  exact hex.choose_spec (by rw [show (hex.choose ∈ b.1) = (T.act e hex.choose ∈ O.1) from rfl, h3])

theorem sk_keeper (hG : GaloisTheoryStatement p) (T : Pre0 A) (O : Place (Qb p) T.KK) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E,
      (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) ∧ (((e : CrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = σ := by
  obtain ⟨N, U, hN, hU, hfix⟩ := sk_fix_place hG T O
  obtain ⟨U', hU', him⟩ := T.img N hN
  refine ⟨U ⊓ U', hU.inter hU', fun σ hσ => ?_⟩
  obtain ⟨e, h1, h2⟩ := him σ hσ.2
  have h3 := hfix e h1 (by rw [h2]; exact hσ.1)
  let O' : Place (Qb p) T.KK := ⟨O.1.comap (T.act e).toRingHom, fun s => by
      change T.act e _ ∈ O.1
      rw [T.semi]; exact O.2.1 _, fun h => O.2.2 (top_unique fun z _ => by
        have : (T.act e).symm z ∈ O.1.comap (T.act e).toRingHom := by rw [h]; exact ValuationSubring.mem_top _
        simpa using this)⟩
  obtain ⟨d, -, hd, hd'⟩ := ((hG X A T ⊤ isOpen_univ).2.2.2.2.2.2.1 O O').1 h3
  have hE : CrossedProduct.inl d ∈ T.E := hd
  refine ⟨e * ⟨_, hE⟩, fun z => ?_, by simp [h2]⟩
  rw [hd' z, map_mul]
  simp only [Pre0.a, dif_pos hE]
  exact Iff.rfl

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
