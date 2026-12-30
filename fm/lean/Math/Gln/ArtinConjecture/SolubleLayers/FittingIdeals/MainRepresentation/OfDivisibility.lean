import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.ContinuousLifts
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear

import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {S : Set (Place p)}

variable (D) in
noncomputable abbrev xiT {A : Type} [CommRing A] (W : MatRep D.GK (ZMod p) A) (t b : Bool) (S : Set (Place p)) :
    Iwasawa A (Cl D.K.toSubgroup S) := (D.univ W b S).XiTilde (Iwasawa A (Cl D.K.toSubgroup S)) (D.side t) S

theorem truth_residual (hX : X.Laws) {k : Type} [Field k] (f : X.Λ →+* k) [IsLocalHom f] (t b : Bool)
    (hS : D.IsModulus S) : Associated (mapCoeff _ f (X.Θ t b S))
      ((D.univ (D.PermutationModuleBar k) b S).SelmerDeterminant (Iwasawa k (Cl D.K.toSubgroup S)) (D.side t) S) := Moduli.truth_residual hX f t b hS

theorem isPrimitive_Θ (hX : X.Laws) (t b : Bool) (hS : D.IsLarge S) : IsPrimitive (X.Θ t b S) := hS.isPrimitive_Θ hX t b

theorem mainRep_of_dvd (hX : X.Laws) (E : LocalExt X.Λ) (hE : IsDomain E.A) {W : MatRep D.GK (ZMod p) E.A}
    (hW : IsLift D (maximalIdeal E.A) W)
    (h : ∀ t b S, D.IsLarge S → D.CStable S → mapCoeff _ (algebraMap X.Λ E.A) (X.Θ t b S) ∣ xiT D W t b S) :
    Nonempty (MainRep X) := by
  let _ : Algebra ℤ_[p] E.A := ((algebraMap X.Λ E.A).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℤ_[p] X.Λ E.A := .of_algebraMap_eq' rfl
  have hp := PComplete.mem_maximalIdeal p E.A
  have h1 (g : D.GK) (hg : eps p g = 1) : D.halfEps E.A g = 1 := by ext; simp [D.sqrtEps_eq_one hg]
  have hρ := hW.twist_inv (χ := D.halfEps E.A) (IsCont.padic hp (algebraMap ℤ_[p] E.A) D.sqrtEps_spec.2.2)
    (fun g hg => h1 g (D.eps_N hg)) (fun g ⟨w, hw, hg⟩ => h1 g (Place.eps_eq_one_of_mem_I hw hg)) fun g => by
      have h2 : (D.sqrtEps g : ℤ_[p]) - 1 ∈ RingHom.ker PadicInt.toZMod := by simp [D.sqrtEps_spec.2.1 g]
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
      exact Ideal.mem_of_dvd _ (by simpa using map_dvd (algebraMap ℤ_[p] E.A) h2) hp
  refine ⟨⟨E.A, E.injective, E.residue, _, hρ.isRep D.isGoodModulus_basePlaces.toIsModulus, hρ.N, hρ.residual,
    fun t b S hS hc => ?_⟩⟩
  have e : (W.twist (D.halfEps E.A)⁻¹).twist (D.halfEps E.A) = W := MonoidHom.ext fun g => by
    simp only [MatRep.twist_apply, MonoidHom.inv_apply, smul_smul, Units.mul_inv, one_smul]
  have := zpFinite_proPClassGroup hS.toIsPrimeSet
  have hr := hW.isRep hS.toIsModulus
  rw [e]
  refine ((isPrimitive_mapCoeff _).2 (isPrimitive_Θ hX t b hS)).associated_of_dvd ?_ ?_
  · rw [← D.XiTilde_univ hr hS.toIsGoodModulus]; exact h t b S hS hc
  · refine (selDet_univ_map D hr (.xi (side_le D t) hS.toIsLevel) (residue E.A) b).symm.dvd.trans ?_
    rw [hW.residual, mapCoeff_mapCoeff]
    exact (truth_residual hX _ t b hS.toIsModulus).symm.dvd

section Untwist

variable {Λ A G Γ : Type} [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ] [CommRing A] [IsLocalRing A] [PComplete p A]
  [IsAdicComplete (maximalIdeal A) A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Γ]
  [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem mem_maximalIdeal_of_aug {x : Iwasawa Λ G} (h : aug Λ G x = 0) : x ∈ maximalIdeal (Iwasawa Λ G) :=
  fun hu => by simpa [h] using hu.map (aug Λ G)

theorem exists_untwist (f : Iwasawa Λ Γ →+* A) [IsLocalHom f] (π : G →ₜ* Γ) :
    ∃ e : Iwasawa A G ≃ₐ[A] Iwasawa A G, (∀ g, e (of A g) = algebraMap A _ (f (of Λ (π g)⁻¹)) * of A g) ∧
      ∀ θ, e (mapCoeff G f (Divides.shear Λ π θ)) = mapCoeff G (f.comp (algebraMap Λ _)) θ := by
  have hp := PComplete.mem_maximalIdeal p A
  obtain ⟨e, he⟩ := exists_twist (maximalIdeal A) hp (f.toMonoidHom.comp ((of Λ).comp π.toMonoidHom⁻¹)).toHomUnits
    (.of_sub_one_mem hp fun g => by
      have := map_nonunit f (of Λ (π g)⁻¹ - 1) (mem_maximalIdeal_of_aug (by simp))
      rwa [map_sub, map_one] at this)
  replace he : ∀ g, e (of A g) = algebraMap A _ (f (of Λ (π g)⁻¹)) * of A g := he
  refine ⟨e, he, fun θ => ?_⟩
  refine (RingHom.congr_fun (ringHom_ext' (maximalIdeal (Iwasawa A G)) (F := mapCoeff G (f.comp (algebraMap Λ _)))
    (F' := e.toRingEquiv.toRingHom.comp ((mapCoeff G f).comp (Divides.shear Λ π).toRingHom))
    (PComplete.mem_maximalIdeal p _) (fun g => mem_maximalIdeal_of_aug (by simp)) (fun a => ?_) fun g => ?_) θ).symm
  · change _ = e (mapCoeff G f (Divides.shear Λ π _))
    rw [AlgHom.commutes, Iwasawa.algebraMap_apply (A := Iwasawa Λ Γ), mapCoeff_algebraMap, mapCoeff_algebraMap,
      e.commutes]
    rfl
  · change _ = e (mapCoeff G f (Divides.shear Λ π _))
    rw [Divides.shear_of, map_mul, map_mul, mapCoeff_algebraMap, mapCoeff_of, mapCoeff_of, e.commutes, he,
      ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
    simp

end Untwist

variable (X) in
noncomputable def thetaΓ (t b : Bool) (hS : D.IsLarge S) : Iwasawa (Iwasawa X.Λ D.Γ) (Cl D.K.toSubgroup S) :=
  haveI := zpFinite_proPClassGroup hS.toIsPrimeSet
  Divides.shear X.Λ (D.clToΓ hS.pPlaces_subset) (X.Θ t b S)

theorem mainRep_of_shear_dvd (hX : X.Laws) (E : LocalExt (Iwasawa X.Λ D.Γ)) (hE : IsDomain E.A)
    {W : MatRep D.GK (ZMod p) E.A} (hW : IsLift D (maximalIdeal E.A) W)
    (h : ∀ t b S (hS : D.IsLarge S), D.CStable S → mapCoeff _ (algebraMap _ E.A) (thetaΓ X t b hS) ∣ xiT D W t b S) :
    Nonempty (MainRep X) := by
  let f := algebraMap (Iwasawa X.Λ D.Γ) E.A
  obtain ⟨χ, hχ⟩ : ∃ χ : D.GK →* E.Aˣ, ∀ g, (χ g : E.A) = f (of X.Λ (D.toΓ g)) :=
    ⟨(f.toMonoidHom.comp ((of X.Λ).comp D.toΓ.toMonoidHom)).toHomUnits, fun _ => rfl⟩
  have h1 (g) (hg : D.toΓ g = 1) : χ g = 1 := by ext; rw [hχ, hg]; simp
  have hρ := hW.twist_inv (χ := χ)
    ((((isCont_univChar (A := X.Λ) (G := D.Γ)).comp D.toΓ.continuous).localHom f).congr fun g => (hχ g).symm)
    (fun g hg => h1 g (D.map_N _ hg)) (fun g ⟨w, hw, hg⟩ => h1 g (by
      rw [← D.clToΓ_toCl subset_rfl, show toCl _ (pPlaces p) g = 1 from
        (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w hw hg), map_one])) fun g => by
      have := map_nonunit f (of X.Λ (D.toΓ g) - 1) (mem_maximalIdeal_of_aug (by simp))
      rwa [map_sub, map_one, ← hχ] at this
  have key (t b S) (hS : D.IsLarge S) (hc : D.CStable S) :
      mapCoeff _ (f.comp (algebraMap X.Λ _)) (X.Θ t b S) ∣ xiT D (W.twist χ⁻¹) t b S := by
    have := zpFinite_proPClassGroup hS.toIsPrimeSet
    obtain ⟨e, he, hθ⟩ := exists_untwist f (D.clToΓ hS.pPlaces_subset)
    rw [← hθ]
    refine (map_dvd e (h t b S hS hc)).trans ?_
    have : IsLocalHom e.toRingEquiv.toRingHom := .of_surjective _ e.surjective
    have h2 := ((isRep_univ D (hW.isRep hS.toIsModulus) hS.toIsPrimeSet b).selmerDetGenerator_localHom
      (.tilde (side_le D t) hS.toIsLevel) e.toRingEquiv.toRingHom).symm.dvd
    have h3 : (D.univ W b S).map e.toRingEquiv.toRingHom = D.univ (W.twist χ⁻¹) b S := by
      refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
      change e (D.univ W b S g i j) = _
      rw [MatRep.twistBy_apply, MatRep.twistBy_apply, map_mul, he, e.commutes, D.clToΓ_toCl, ← map_inv D.toΓ, ← hχ]
      simp only [MatRep.twist_apply, Matrix.smul_apply, smul_eq_mul, map_mul, MonoidHom.inv_apply, map_inv]
      ring
    rwa [h3] at h2
  refine mainRep_of_dvd hX
    { A := E.A, algebra := (f.comp (algebraMap X.Λ _)).toAlgebra
      isLocalHom := RingHom.isLocalHom_comp f (algebraMap X.Λ _)
      injective := E.injective.comp (FaithfulSMul.algebraMap_injective X.Λ (Iwasawa X.Λ D.Γ))
      residue := fun a => ?_ } hE hρ key
  obtain ⟨l, hl⟩ := E.residue a
  have := add_mem hl (map_nonunit f (l - algebraMap X.Λ _ (aug _ _ l)) (mem_maximalIdeal_of_aug (by simp)))
  rw [map_sub, sub_add_sub_cancel] at this
  exact ⟨aug _ _ l, this⟩

theorem mainRep_of_big (hX : X.Laws) {C : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] {𝔫 : Ideal C}
    [IsAdicComplete 𝔫 C] (hinj : Function.Injective (algebraMap (Iwasawa X.Λ D.Γ) C))
    (hI : maximalIdeal (Iwasawa X.Λ D.Γ) ≤ (𝔫.comap (algebraMap _ C)).radical)
    {V : MatRep D.GK (ZMod p) C} (hV : IsLift D 𝔫 V)
    (h : ∀ (E : LocalExt (Iwasawa X.Λ D.Γ)) (j : E.A →+* C) (W : MatRep D.GK (ZMod p) E.A),
      IsLift D (maximalIdeal E.A) W → W.map j = V → ∀ t b S (hS : D.IsLarge S), D.CStable S →
        mapCoeff _ (algebraMap _ C) (thetaΓ X t b hS) ∣ mapCoeff _ j (xiT D W t b S)) :
    Nonempty (MainRep X) := by
  obtain ⟨E, j, W, hW, e, hj⟩ := hV.descend hinj hI
  obtain ⟨E', q, hE, hq, H⟩ := E.exists_domain_dvd (p := p) j 𝔫 hinj hj
  have : IsLocalHom q.toRingHom := .of_surjective _ hq
  refine mainRep_of_shear_dvd hX E' hE (hW.map q.toRingHom (map_nonunit q.toRingHom)) fun t b S hS hc => ?_
  have := zpFinite_proPClassGroup hS.toIsPrimeSet
  exact (H _ _ _ (Divides.isPrimitive_shear _ (isPrimitive_Θ hX t b hS)) (h E _ W hW e t b S hS hc)).trans
    (selDet_univ_map D (hW.isRep hS.toIsModulus) (.tilde (side_le D t) hS.toIsLevel) _ b).symm.dvd

end ArtinSoluble.R.Main
