import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory

theorem vonNeumannRegular_of_etale {k B : Type} [inst : CommRing k] (hk : IsField k) [CommRing B] (f : k →+* B)
    (hf : f.Etale) (b : B) : ∃ c : B, b * b * c = b := by
  obtain ⟨F, rfl⟩ : ∃ F : Field k, F.toCommRing = inst := ⟨hk.toField, rfl⟩
  algebraize [f]
  have hE : Algebra.Etale k B := RingHom.etale_algebraMap.1 hf
  obtain ⟨I, _, Ai, _, _, e, -⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k B).1 hE
  refine ⟨e.symm fun i => (e b i)⁻¹, e.injective ?_⟩
  funext i
  simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
  by_cases h : e b i = 0
  · simp [h]
  · field_simp

theorem isField_of_vonNeumannRegular {A : Type} [CommRing A] [IsLocalRing A] (h : ∀ a : A, ∃ c, a * a * c = a) :
    IsField A := by
  refine ⟨exists_pair_ne A, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨c, hc⟩ := h a
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * c) with hu | hu
  · obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.1 hu
    exact ⟨c * d, by rw [← mul_assoc, hd]⟩
  · exfalso
    apply ha
    have : (1 - a * c) * a = 0 := by linear_combination -hc
    exact (hu.mul_right_eq_zero).1 this

theorem isField_of_proEtale {k A : Type} [CommRing k] (hk : IsField k) [CommRing A] [IsLocalRing A]
    (g : Sp A ⟶ Sp k) (h : IsProEt g) : IsField A := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := h
  have : IsConnected I := IsCofiltered.isConnected I
  let D : I ⥤ SmallScheme₂ := F ⋙ Over.forget _
  let c : Cone D := (Over.forget _).mapCone (Cone.mk _ π)
  have hc : IsLimit c := isLimitOfPreserves (Over.forget _) hl
  have isAffineOpen_coverInter : ∀ i, IsAffine (D.obj i) := fun i =>
    @isAffine_of_isAffineHom _ _ (F.obj i).hom (hF i).2 inferInstance
  have hk' : IsField Γ(Sp k, ⊤) := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField hk
  refine isField_of_vonNeumannRegular fun a => ?_
  obtain ⟨i, t, ht⟩ := exists_appTop_π_eq_of_isLimit D c hc ((Scheme.ΓSpecIso (.of A)).inv a)
  have hE : (F.obj i).hom.appTop.hom.Etale := by
    have hD : IsAffine (F.obj i).left := isAffineOpen_coverInter i
    exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 (hF i).1
  obtain ⟨u, hu⟩ : ∃ u : Γ(D.obj i, ⊤), t * t * u = t := vonNeumannRegular_of_etale hk' _ hE t
  let ρ : Γ(D.obj i, ⊤) →+* A := (Scheme.ΓSpecIso (.of A)).hom.hom.comp (c.π.app i).appTop.hom
  have hρ : ρ t = a := by
    change (Scheme.ΓSpecIso (.of A)).hom ((c.π.app i).appTop t) = a
    rw [← ht]
    simp
  exact ⟨ρ u, by rw [← hρ]; exact (by rw [← map_mul, ← map_mul, hu])⟩

theorem proEtFieldSt : ProEtFieldSt := by
  intro S _ A _ _ s hs hgen
  have hK : IsField (S.presheaf.stalk (s (IsLocalRing.closedPoint A))) := by
    rw [hgen]
    exact Field.toIsField S.functionField
  let g : Sp A ⟶ Sp (S.presheaf.stalk (s (IsLocalRing.closedPoint A))) :=
    Spec.map (Scheme.stalkClosedPointTo s)
  let j : Sp (S.presheaf.stalk (s (IsLocalRing.closedPoint A))) ⟶ S :=
    S.fromSpecStalk (s (IsLocalRing.closedPoint A))
  have hgj : g ≫ j = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
  have hj : Mono j := inferInstanceAs (Mono (S.fromSpecStalk _))
  have sq : IsPullback (𝟙 _) g s j := by
    refine ⟨⟨by simp [hgj]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.fst) (fun c => by simp) (fun c => ?_) ?_⟩⟩
    · rw [← cancel_mono j, Category.assoc, hgj]
      exact c.condition
    · intro c m h1 h2
      simpa using h1
  have hg : IsProEt g := by
    obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hs
    let P : Over S ⥤ Over _ := Over.pullback j
    have hP : IsLimit (P.mapCone (Cone.mk _ π)) := isLimitOfPreserves P hl
    let e : Over.mk g ≅ P.obj (Over.mk s) := Over.isoMk sq.isoPullback (by simp [P])
    refine ⟨I, inferInstance, inferInstance, F ⋙ P, (Functor.const I).map e.hom ≫ (P.mapCone (Cone.mk _ π)).π,
      ⟨hP.ofIsoLimit (Cone.ext e.symm (fun j => by simp))⟩, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hF i
    exact ⟨MorphismProperty.pullback_snd (F.obj i).hom j h1, MorphismProperty.pullback_snd (F.obj i).hom j h2⟩
  exact isField_of_proEtale hK g hg

end EtaleCohomologyTheory
