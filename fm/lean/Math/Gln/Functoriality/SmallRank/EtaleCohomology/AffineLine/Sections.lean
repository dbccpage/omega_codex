import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z S S' : SmallScheme₂}

theorem fn_comp_eq_fn_fn₂ (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp [fn]; rfl

theorem fn_sub₂ (a : X ⟶ Y) (x y : Γ(Y, ⊤)) : fn a (x - y) = fn a x - fn a y := by simp [fn]

theorem fn_id_eq_self (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]

theorem exists_projLineCartesianSquare_of_isPullback (Q : P1 S) {g : S' ⟶ S} {P' : SmallScheme₂} {p' : P' ⟶ S'} {g' : P' ⟶ Q.P}
    (sq : IsPullback g' p' Q.p g) : ∃ (Q' : P1 S') (e : Q'.P = P') (d : ProjLineCartesianSquare Q' Q g),
      d.G = eqToHom e ≫ g' ∧ Q'.p = eqToHom e ≫ p' ∧ fn d.a Q.t = Q'.t := by
  obtain ⟨Q', e, a, a', hp, h1, -, ht, -⟩ := Q.bc sq
  subst e
  simp only [eqToHom_refl, Category.id_comp] at hp h1 ⊢
  subst hp
  exact ⟨Q', rfl, ⟨g', a, Q'.j ≫ g', Q'.p ≫ g, rfl, h1.w, sq.w, rfl, h1.flip, sq⟩, rfl, rfl, ht⟩

theorem exists_section_sectionZeroSet_eq_range₂ {A : SmallScheme₂} {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) (s : Γ(S, ⊤)) :
    ∃ σ : S ⟶ A, σ ≫ f = 𝟙 S ∧ fn σ t = s ∧ SectionZeroSet (t - fn f s) = Set.range σ := by
  obtain ⟨σ, ⟨h1, h2⟩, -⟩ := h S (𝟙 S) fun _ => s
  have h2 : fn σ t = s := h2 ()
  have hz : fn σ (t - fn f s) = 0 := by
    rw [fn_sub₂, ← fn_comp_eq_fn_fn₂, h1, h2, fn_id_eq_self, sub_self]
  refine ⟨σ, h1, h2, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · let ix := A.fromSpecResidueField x
    have hb : (Spec (A.residueField x)).basicOpen (fn ix (t - fn f s)) = ⊥ := by
      rw [← Scheme.preimage_basicOpen_top]
      ext p
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, TopologicalSpace.Opens.coe_bot,
        Set.mem_empty_iff_false, iff_false]
      intro hp
      apply hx
      simpa [ix, Scheme.fromSpecResidueField_apply] using hp
    rw [basicOpen_eq_bot_iff, fn_sub₂, sub_eq_zero] at hb
    have hu := (h _ (ix ≫ f) fun _ => fn ix t).unique (y₁ := ix) (y₂ := ix ≫ f ≫ σ) ⟨rfl, fun _ => rfl⟩
      ⟨by rw [Category.assoc, Category.assoc, h1, Category.comp_id], fun _ => by
        rw [fn_comp_eq_fn_fn₂, fn_comp_eq_fn_fn₂, h2, hb]⟩
    obtain ⟨p⟩ : Nonempty (Spec (A.residueField x)) := inferInstance
    refine ⟨f.base (ix.base p), ?_⟩
    have e1 : ix.base p = x := Scheme.fromSpecResidueField_apply x p
    calc σ.base (f.base (ix.base p)) = (ix ≫ f ≫ σ).base p := rfl
      _ = ix.base p := by rw [← hu]
      _ = x := e1
  · rintro ⟨y, rfl⟩ hy
    have : y ∈ σ ⁻¹ᵁ A.basicOpen (t - fn f s) := hy
    rw [Scheme.preimage_basicOpen_top] at this
    change y ∈ S.basicOpen (fn σ (t - fn f s)) at this
    rw [hz, Scheme.basicOpen_zero] at this
    exact this

theorem isZero_iff_of_isCartesianOfDegree {K L : D Λ X} {u : DerivedArrowOver (𝟙 X) 0 K L} (hu : u.IsCartesianOfDegree) : IsZero K ↔ IsZero L := by
  have : IsIso u.hom := hu
  have e : L ≅ K := ((derivedPullbackIdIso Λ X).app L).symm ≪≫ asIso u.hom ≪≫ (shiftFunctorZero _ ℤ).app K
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

end EtaleCohomologyTheory
