import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MappingCylinder
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {Γ Λ κ R : Type} [Group Γ] [CommGroup Λ] [Field κ] [CommRing R] (χ : κˣ →* R) {Y B : SimplicialGSet (Γ × κˣ)} {g : Γ} {ρ : Λ →* Γ}
  (hρ : ∀ t, Commute g (ρ t))

@[ext] structure FixedSimplex (hρ : ∀ t, Commute g (ρ t)) (Y : SimplicialGSet (Γ × κˣ)) (n : SimplexCategory) where
  x : Y.S n
  h : (g, (1 : κˣ)) • x = x

instance (n) : SMul (Λ × κˣ) (FixedSimplex hρ Y n) := ⟨fun t y => ⟨(ρ t.1, t.2) • y.x, by
  rw [smul_smul, (Commute.prod (x := (g, 1)) (y := (ρ t.1, t.2)) (hρ _) (.one_left _)).eq, mul_smul, y.h]⟩⟩

@[simp] lemma FixedSimplex.smul_x {n} (t : Λ × κˣ) (y : FixedSimplex hρ Y n) : (t • y).x = (ρ t.1, t.2) • y.x := rfl

instance (n) : MulAction (Λ × κˣ) (FixedSimplex hρ Y n) where
  one_smul y := by ext; simp [Prod.mk_one_one]
  mul_smul s t y := by ext; simp [smul_smul]

abbrev fx (Y : SimplicialGSet (Γ × κˣ)) : SimplicialGSet (Λ × κˣ) where
  S := FixedSimplex hρ Y
  face θ y := ⟨Y.face θ y.x, by rw [← Y.face_smul, y.h]⟩
  face_smul _ _ _ := by ext; simp

def HomologyWithAction (i : ℕ) : SimplicialGSet (Λ × κˣ) ⥤ SingleObj Λ ⥤ ModuleCat.{0} R := toK ⋙ spaces _ ⋙ each _ (Tr.Hmg χ i)

lemma fixedLocusHomology_iso (Y : SimplicialGSet (Γ × κˣ)) (i : ℕ) : Nonempty ((HomologyWithAction χ i).obj (fx hρ Y) ≅ fixedLocusHomology χ (toK.obj Y) g ρ i) := by
  have hc : ∀ t, Commute (act (toK.obj Y) g) ((act (toK.obj Y)).comp ρ t) := fun t => (hρ t).map _
  rw [fixedLocusHomology, fixDiag, dif_pos hc]
  have h (n) (a : κˣ) (y : Y.S n) : (ρ 1, a) • y = ((1 : Γ), a) • y := by rw [map_one]
  let e : (fx hρ Y).sp ≅ Tr.fix (act (toK.obj Y) g) :=
    ⟨Tr.homMk (fun _ y => ⟨y.x, y.h⟩) (fun _ _ => rfl) fun _ a y => Subtype.ext (h _ a y.x),
      Tr.homMk (fun _ y => ⟨y.1, y.2⟩) (fun _ _ => rfl) fun _ a y => FixedSimplex.ext (h _ a y.1).symm, rfl, rfl⟩
  have : (spaces _).obj (toK.obj (fx hρ Y)) ≅ SingleObj.functor (Tr.fixAct _ hc) := NatIso.ofComponents (fun _ => e) fun _ => rfl
  exact ⟨Functor.isoWhiskerRight this (Tr.Hmg χ i)⟩

variable [Nontriv χ]

lemma homology_suspension_iso_shift (U : SimplicialGSet (Λ × κˣ)) (i : ℕ) : Nonempty ((HomologyWithAction χ (i + 1)).obj (unreducedSuspension U) ≅ (HomologyWithAction χ i).obj U) := by
  let a (U : SimplicialGSet (Λ × κˣ)) (t : Λ) : U ⟶ U := { f x := (t, (1 : κˣ)) • x, smul g x := smul_comm _ g x }
  have := (ConcreteCategory.isIso_iff_bijective _).2 ((suspension_homology χ U).2 i)
  let e := asIso (coneδ χ (toPt U) i)
  have h (t : Λ) : homologyMap ((C χ).map (a (unreducedSuspension U) t)) (i + 1) ≫ coneδ χ _ i = coneδ χ _ i ≫ homologyMap ((C χ).map (a U t)) i := by
    rw [coneδ_natural, show a (unreducedSuspension U) t = coneToSuspension _ (a U t) from SimplicialGSet.hom_ext fun n x => by cases x using DoubleCylinderSimplex.ind <;> simp [a]]
  exact ⟨NatIso.ofComponents (fun _ => e) h⟩

include hρ in
theorem RelFree.shifted {u : unreducedSuspension Y ⟶ B} (hu : RelFree u) (hg : g ≠ 1) :
    Shifted 1 (fixedLocusHomology χ (toK.obj Y) g ρ) (fixedLocusHomology χ (toK.obj B) g ρ) := by
  let k {n} : (unreducedSuspension (fx hρ Y)).S n → (unreducedSuspension Y).S n := DoubleCylinderSimplex.elim (fun _ => .l ()) (fun _ => .r ()) (fun y => .mk y.x) (by simp)
  let v : unreducedSuspension (fx hρ Y) ⟶ fx hρ B :=
    { f x := ⟨u.f (k x), (u.smul _ _).symm.trans (congrArg _ (by cases x using DoubleCylinderSimplex.ind <;> simp [k, FixedSimplex.h]))⟩
      face θ x := FixedSimplex.ext (Eq.trans (congrArg u.f (by cases x using DoubleCylinderSimplex.ind <;> simp [k])) (u.face θ (k x)))
      smul t x := FixedSimplex.ext (Eq.trans (congrArg u.f (by cases x using DoubleCylinderSimplex.ind <;> simp [k])) (u.smul (ρ t.1, t.2) (k x))) }
  have this (i : ℕ) : IsIso (((C χ).map v).f i) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨map_injective χ v fun x y h => ?_, map_surjective χ v fun y => ?_⟩
    · have : k x = k y := hu.inj _ (congrArg FixedSimplex.x h)
      clear h; revert this
      rcases x with x | x | ⟨x, α, h₁, h₂⟩ <;> rcases y with y | y | ⟨y, β, h₃, h₄⟩ <;> simp [k, DoubleCylinderSimplex.elim, DoubleCylinderSimplex.mk, FixedSimplex.ext_iff, *]
    · refine (hu.free (g, 1) y.x hg y.h).imp (fun h => IsScalarFixedSimplex.gen χ fun a => FixedSimplex.ext (by simp [h a])) fun ⟨x, hx⟩ => ?_
      have e : (g, (1 : κˣ)) • x = x := hu.inj _ (by rw [u.smul, hx, y.h])
      cases x using DoubleCylinderSimplex.ind with
      | l x => exact ⟨.l x, FixedSimplex.ext hx⟩
      | r x => exact ⟨.r x, FixedSimplex.ext hx⟩
      | mk x α h₁ h₂ =>
        rw [DoubleCylinderSimplex.smul_mk, DoubleCylinderSimplex.mk_mid h₁ h₂, DoubleCylinderSimplex.mk_mid h₁ h₂] at e
        exact ⟨.mid ⟨x, by simpa using e⟩ α h₁ h₂, FixedSimplex.ext hx⟩
  have := Hom.isIso_of_components ((C χ).map v)
  have this (i o) : IsIso (((HomologyWithAction χ i).map v).app o) := (homologyFunctor _ _ i).map_isIso ((C χ).map v)
  have this (i) : IsIso ((HomologyWithAction χ i).map v) := NatIso.isIso_of_isIso_app _
  have e (i) := (asIso ((HomologyWithAction χ i).map v) ≪≫ (fixedLocusHomology_iso χ hρ B i).some).symm
  have h₀ := IsZero.of_iso (Functor.isZero ((HomologyWithAction χ 0).obj (unreducedSuspension (fx hρ Y))) fun _ => (suspension_homology χ (fx hρ Y)).1) (e 0)
  exact ⟨fun i hi => by rwa [Nat.lt_one_iff.1 hi],
    fun i => ⟨e _ ≪≫ (homology_suspension_iso_shift χ _ i).some ≪≫ (fixedLocusHomology_iso χ hρ Y i).some⟩⟩

end ArtinAllFields.GammaSpaceModel.Cell
