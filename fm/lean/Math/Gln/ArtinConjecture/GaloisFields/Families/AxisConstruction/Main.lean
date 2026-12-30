import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.Statements
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.FrobeniusPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open scoped TensorProduct

theorem ArtinGaloisProofs.F10_one.axis_w [CanP] {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (j : WeightGroup D →* A.Wax) (hj : Continuous j) (α : 𝓕.TT →+* A.AxisIwasawaAlgebra c)
    (hs : ∀ s, α (algebraMap (WeightDiamondIwasawaAlgebra D c) _ s) = ArtinGaloisProofs.F10_one.sR j hj s) :
    ∃ αW : 𝓕.HeckeRingScalarExtension →+* A.IW c, (∀ t, αW (𝓕.toW t) = ArtinSoluble.Iwasawa.mapCoeff _ (oW c) (α t)) ∧
      ∀ s, αW (𝓕.sW s) = iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.comp continuous_fst) s := by
  let m : A.AxisIwasawaAlgebra c →+* A.IW c := ArtinSoluble.Iwasawa.mapCoeff _ (oW c)
  let σW : SrW D c →+* A.IW c := iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.comp continuous_fst)
  let _ : Algebra (WeightDiamondIwasawaAlgebra D c) (A.IW c) := (m.comp (ArtinGaloisProofs.F10_one.sR j hj)).toAlgebra
  let f : 𝓕.TT →ₐ[WeightDiamondIwasawaAlgebra D c] A.IW c := { m.comp α with commutes' := fun s => congrArg m (hs s) }
  have hg : ∀ s, σW (ArtinSoluble.Iwasawa.mapCoeff _ (oW c) s) = m (ArtinGaloisProofs.F10_one.sR j hj s) := fun s => by
    simp [σW, m, ArtinGaloisProofs.F10_one.sR, iwasawaAlgebraMap, ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.push_mapCoeff]
  let g : SrW D c →ₐ[WeightDiamondIwasawaAlgebra D c] A.IW c := { σW with commutes' := hg }
  refine ⟨(Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom, fun t => ?_, fun s => ?_⟩
  · show Algebra.TensorProduct.lift f g _ (t ⊗ₜ (1 : SrW D c)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · show Algebra.TensorProduct.lift f g _ ((1 : 𝓕.TT) ⊗ₜ s) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

theorem ArtinGalois.Fam.F10_one.n_join_holds : ArtinGalois.Fam.F10_one.N_join := by
  intro hOrg hZeta _ hup hins hO hS _ hF hRec h0 h104 h4 h101 _ h8b B D A c φ0 hseed
  obtain ⟨hD, hS0, hv, hφ⟩ := id hseed
  obtain ⟨j, hj, -⟩ := (h0 B D A).1
  obtain ⟨hdesc, polarization_condition, h3⟩ := h101 B D A 1 φ0 hD hS0 IsOfFinOrder.one hφ
  obtain ⟨χ, hμ, ha, hoh⟩ := h3 j hj
  have hu : ∀ w, UnrAt w φ0 := (h4 B D A 1 (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 IsOfFinOrder.one) hD hS0 D.K
    (ArtinGaloisProofs.DescentMatchAlmostAll.mid A) φ0 hdesc).2.2.2.1 rfl
  obtain ⟨hinv, hold, hfμ, hδ, -⟩ := id ha
  refine ⟨⟨⟨χ, ⟨hμ.trans (MonoidHom.one_comp j), hδ⟩, ha⟩, hu⟩, fun 𝔊 hcan => ?_⟩
  obtain ⟨H, C, rfl, h0c, -⟩ := hup.spec B D c 𝔊 hD hcan
  have hcu : IsAlmostSphericalCuspForm φ0 := ⟨hold.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hold.1⟩
  obtain ⟨𝓕0, -⟩ := (hF B D c H C hcan h0c).1 χ φ0 hD A.gal ha (hoh c hv rfl)
    fun w _ => ArtinGaloisProofs.F10_one.ico hins.smo hcu hu c w
  refine ⟨⟨𝓕0⟩, fun 𝓕 => ?_⟩
  have hor : 𝓕.χ0.IsOrigin := by
    obtain ⟨-, hold', hfμ', hδ', -⟩ := 𝓕.anc
    exact ⟨hOrg hins hO hS B D A c φ0 hseed hu 𝓕.χ0 hold'.1 hfμ', hδ'⟩
  refine ⟨hor, ?_, hZeta hup hins hO hS hF h0 h101 h8b B D A c φ0 hseed hu _ hcan 𝓕 hor⟩
  obtain ⟨α, hα, hs⟩ := ArtinGaloisProofs.F10_one.lift hup hO hS hF hRec h0 h104 h4 h101 hD hS0 hv hj hφ hu h0c 𝓕 hor
  obtain ⟨αW, hW1, hW2⟩ := ArtinGaloisProofs.F10_one.axis_w 𝓕 j hj.1 α hs
  have hpt : ∀ η e φ, IsOfFinOrder η → A.EvI η e → A.IsPi η φ →
      ∃ χ : Arith D, χ.μ = η.comp j ∧ Anchor χ φ ∧ 𝓕.Appr χ (e.comp α) fun _ => φ := by
    intro η e φ hf he hφ'
    obtain ⟨χ', hμ', ha', hg, hev, hl⟩ :=
      (ArtinGaloisProofs.F10_one.point hup hO hS hRec h0 h104 h4 h101 hD hS0 hv hj h0c 𝓕 hf he).2 φ hφ'
    obtain ⟨hinv', -, hfμ'', -⟩ := id ha'
    refine ⟨χ', hμ', ha', ⟨?_, hfμ'', ?_⟩, ?_, Eventually.of_forall fun _ => hinv'⟩
    · show C.Good ((e.comp α).comp 𝓕.πT)
      rw [RingHom.comp_assoc, hα]; exact hg
    · rw [RingHom.comp_assoc, show α.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = ArtinGaloisProofs.F10_one.sR j hj.1 from RingHom.ext hs]
      exact hev
    · rw [RingHom.comp_assoc, hα]; exact hl
  exact ⟨{ j := j, hj := hj, α := α, αS := hs
           αH := fun w hw => by
             show A.IsInducedFrobeniusPolynomial c w (((LimitHeckePolynomial₂ D c w).map 𝓕.πT).map α)
             rw [Polynomial.map_map, hα]
             exact ArtinGaloisProofs.F10_one.phi_H hO hS h0 h4 h104 h101 hD hS0 hv hj.1 w hw
           αR := fun i w Φ Hp Hm hov hdeg hblk => ArtinGaloisProofs.F10_one.blocks_frob hins hO hS h0 h104 h4 h101 hD hS0 hv hj 𝓕 α
             (fun η e φ hf he hφ' => (hpt η e φ hf he hφ').imp fun _ h => h.2.2) i w Φ Hp Hm hov hdeg hblk
           cl := hpt, αW := αW, αWT := hW1, αWS := hW2 }⟩
