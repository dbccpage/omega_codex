import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {κ : Type} [Field κ] {i : Lev D}

theorem card_torsion_eq_of_equivariant {X Y : AbS κ D.g} {ι : D.O →+* End X} {ι' : D.O →+* End Y} (l : Loc D w)
    (Φ : X.P κ ≃+ Y.P κ) (h : ∀ b x, Φ (orderActionOnPoints ι b x) = orderActionOnPoints ι' b (Φ x)) :
    Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = Nat.card {x : Y.P κ // Loc.Tor l ι' 1 x} := by
  refine Nat.card_congr (Equiv.subtypeEquiv Φ.toEquiv fun x => ?_)
  simp only [Loc.Tor, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← h, ← map_nsmul]
  simp only [EmbeddingLike.map_eq_zero_iff]

theorem card_tor_iso (l : Loc D w) (u u' : NaiveModuliObject₂ i κ) (h : u.Iso u') :
    Nat.card {x : u.X.P κ // Loc.Tor l u.ι 1 x} = Nat.card {x : u'.X.P κ // Loc.Tor l u'.ι 1 x} := by
  obtain ⟨θ, hI, hL, -⟩ := h
  have bij : Function.Bijective (Hom.app θ (spm (algebraMap κ κ))) := by
    refine ⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩
    · have := congrArg Subtype.val e
      simp only [Hom.app_val] at this
      exact (cancel_mono (Hom.m θ)).1 this
    · refine ⟨⟨y.1 ≫ inv (Hom.m θ), ?_⟩, Subtype.ext ?_⟩
      · rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Hom.over θ).symm, y.2]
      · simp
  refine card_torsion_eq_of_equivariant l (AddEquiv.ofBijective _ bij) fun b x => ?_
  exact IsogenyPointLifting.isOrderLinearHom_app hL b x

theorem card_torsion_baseChange (l : Loc D w) (σ : κ ≃+* κ) (u u' : NaiveModuliObject₂ i κ) (g : u'.X.A ⟶ u.X.A) (h : u.IsNaiveObjectBaseChange₂ σ.toRingHom u' g) :
    Nat.card {x : u'.X.P κ // Loc.Tor l u'.ι 1 x} = Nat.card {x : u.X.P κ // Loc.Tor l u.ι 1 x} := by
  obtain ⟨e, he⟩ := bcPt_holds κ κ σ.toRingHom D.g u.X u'.X g h.1 (Sp κ) (spm (algebraMap κ κ))
  have hh : ∀ a b : κ →+* κ, spm a ≫ spm b = spm (a.comp b) := fun a b => by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hs : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id κ := RingHom.ext fun x => σ.apply_symm_apply x
  have hs' : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id κ := RingHom.ext fun x => σ.symm_apply_apply x
  have hid : algebraMap κ κ = RingHom.id κ := rfl
  have hi : spm (RingHom.id κ) = 𝟙 (Sp κ) := by
    show Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  let t : Sp κ ⟶ Sp κ := spm (algebraMap κ κ)
  have h1 : spm σ.symm.toRingHom ≫ t ≫ spm σ.toRingHom = t := by
    simp only [t, hid, hh, RingHom.comp_id, RingHom.id_comp, hs']
  have h2 : spm σ.toRingHom ≫ t = t ≫ spm σ.toRingHom := by
    simp only [t, hid, hh, RingHom.comp_id, RingHom.id_comp]
  let Φ : u'.X.P κ ≃+ u.X.P κ := e.trans
    { toFun := Pt.res u.X (spm σ.symm.toRingHom) h1
      invFun := Pt.res u.X (spm σ.toRingHom) h2
      left_inv := fun x => Subtype.ext (by
        simp only [Pt.res_val]
        rw [← Category.assoc, hh, hs, hi, Category.id_comp])
      right_inv := fun x => Subtype.ext (by
        simp only [Pt.res_val]
        rw [← Category.assoc, hh, hs', hi, Category.id_comp])
      map_add' := map_add _ }
  refine card_torsion_eq_of_equivariant l Φ fun b x => Subtype.ext ?_
  change spm σ.symm.toRingHom ≫ (e (orderActionOnPoints u'.ι b x)).1 = (spm σ.symm.toRingHom ≫ (e x).1) ≫ Hom.m (End.h (u.ι b))
  rw [he, he, Category.assoc, Category.assoc]
  congr 1
  exact (Category.assoc _ _ _).trans (by rw [h.2.1 b])
end UnitaryShimuraModels.AffineOrdinaryLocusAux
