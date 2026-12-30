import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.EquivariantOperator
open Matrix Ch ArtinAllFields.Cx Lc Ab Function NumberField
open Kron (IsTest IsDist)
variable {p N : ℕ} {K R W W' G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] [Group G] [MulSemiringAction G K] {X : Side p K} {S : Set (Pl K)} (σ τ : G)

@[scoped simp] theorem finiteAdeleEmbeddingMap_gal_mul (x : Af K) : finiteAdeleEmbeddingMap (gal K σ) (finiteAdeleEmbeddingMap (gal K τ) x) = finiteAdeleEmbeddingMap (gal K (σ * τ)) x := by rw [gal_mul, finiteAdeleEmbeddingMap_comp]; rfl
@[scoped simp] theorem adelicGeneralLinearMap_galois_mul (x : GA K N) : adelicGeneralLinearMap (gal K σ) (adelicGeneralLinearMap (gal K τ) x) = adelicGeneralLinearMap (gal K (σ * τ)) x := by rw [gal_mul, adelicGeneralLinearMap_comp]
@[scoped simp] theorem generalLinearEmbeddingMap_gal_mul (x : GeneralLinearOver K N) : generalLinearEmbeddingMap (gal K σ) (generalLinearEmbeddingMap (gal K τ) x) = generalLinearEmbeddingMap (gal K (σ * τ)) x := by rw [gal_mul]; rfl
@[scoped simp] theorem vertexEmbeddingMap_gal_mul (x : SubspaceFlagVertex K N) : vertexEmbeddingMap (gal K σ) (vertexEmbeddingMap (gal K τ) x) = vertexEmbeddingMap (gal K (σ * τ)) x := by rw [gal_mul, vertexEmbeddingMap_comp]

theorem finiteAdeleEmbeddingMap_galois_bijective : Bijective (finiteAdeleEmbeddingMap (gal K σ)) := bijective_iff_has_inverse.2 ⟨finiteAdeleEmbeddingMap (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem adelicGeneralLinearMap_bijective : Bijective (adelicGeneralLinearMap (N := N) (gal K σ)) := bijective_iff_has_inverse.2 ⟨adelicGeneralLinearMap (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem generalLinearEmbeddingMap_bijective : Bijective (generalLinearEmbeddingMap (N := N) (gal K σ)) := bijective_iff_has_inverse.2 ⟨generalLinearEmbeddingMap (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem vertexEmbeddingMap_gal_bijective : Bijective (vertexEmbeddingMap (N := N) (gal K σ)) := bijective_iff_has_inverse.2 ⟨vertexEmbeddingMap (gal K σ⁻¹), fun _ => by simp, fun _ => by simp⟩
theorem mat_bij : Bijective fun y : Mat K N N => y.map (finiteAdeleEmbeddingMap (gal K σ)) := (finiteAdeleEmbeddingMap_galois_bijective σ).comp_left.comp_left

def galPt (z : Pt N N K) : Pt N N K := (adelicGeneralLinearMap (gal K σ) z.1, z.2.map (finiteAdeleEmbeddingMap (gal K σ)))

theorem val_adelicGeneralLinearMap_galois (a : GA K N) : (adelicGeneralLinearMap (gal K σ) a).val = a.val.map (finiteAdeleEmbeddingMap (gal K σ)) := rfl

theorem map_idem (T : Set (Pl K)) (y : Mat K N N) : (idem T • y).map (finiteAdeleEmbeddingMap (gal K σ)) = idem (below (gal K σ) ⁻¹' T) • y.map (finiteAdeleEmbeddingMap (gal K σ)) :=
  Matrix.ext fun _ _ => by simp [finiteAdeleEmbeddingMap_idem]

theorem isNeat_comap_gal {Δ : Subgroup (GeneralLinearOver K N)} (n : IsNeat Δ) : IsNeat (Δ.comap (generalLinearEmbeddingMap (gal K σ))) := by
  refine ⟨?_, fun γ m k x e => ?_⟩
  · have a := n.arith
    set I := (GeneralLinearGroup.map (n := Fin N) (algebraMap (𝓞 K) K)).range
    have le (σ : G) : I ≤ I.comap (generalLinearEmbeddingMap (gal K σ)) := by rintro _ ⟨x, rfl⟩; exact ⟨x.map (RingOfIntegers.mapRingHom (gal K σ)), rfl⟩
    rw [(le σ).antisymm fun x m => by simpa using le σ⁻¹ m]
    exact ⟨Subgroup.IsFiniteRelIndex.comap _ a.1, Subgroup.IsFiniteRelIndex.comap _ a.2⟩
  have E (δ : GeneralLinearOver K N) : (generalLinearEmbeddingMap (gal K σ) δ).val *ᵥ (gal K σ ∘ x) = gal K σ ∘ (δ.val *ᵥ x) := funext fun i => (RingHom.map_mulVec ..).symm
  exact (gal K σ).injective.comp_left ((E γ).symm.trans (n.neat _ m k _ (by rw [← map_pow, E, e])))

section
variable (h : IsGalLev G X S)
include h

theorem image_latAct (γ : GeneralLinearOver K N) (a) : adelicGeneralLinearMap (gal K σ) '' X.latAct γ a = X.latAct (generalLinearEmbeddingMap (gal K σ) γ) (adelicGeneralLinearMap (gal K σ) '' a) := by
  simp [Side.latAct, Set.image_smul_distrib, adelicGeneralLinearMap_emb (h.side σ)]

theorem good_image {a : Set (GA K N)} (g : a ∈ X.good) : adelicGeneralLinearMap (gal K σ) '' a ∈ X.good := by
  refine (congrArg IsNeat (Subgroup.ext fun γ => ?_)).mp (isNeat_comap_gal σ⁻¹ g)
  rw [Subgroup.mem_comap, Fn.mem_stab₁, Fn.mem_stab₁, ← (adelicGeneralLinearMap_bijective σ).1.image_injective.eq_iff, image_latAct σ h]; simp

theorem idem_eq_iff (y y' : Mat K N N) : idem S • y.map (finiteAdeleEmbeddingMap (gal K σ)) = idem S • y'.map (finiteAdeleEmbeddingMap (gal K σ)) ↔ idem S • y = idem S • y' := by
  simpa only [map_idem, h.stable] using (mat_bij σ).1.eq_iff (a := idem S • y) (b := idem S • y')

theorem part_adelicGeneralLinearMap_galois (a : GA K N) : part S (adelicGeneralLinearMap (gal K σ) a) = adelicGeneralLinearMap (gal K σ) (part S a) ∧ part Sᶜ (adelicGeneralLinearMap (gal K σ) a) = adelicGeneralLinearMap (gal K σ) (part Sᶜ a) := by
  simp [adelicGeneralLinearMap_part, h.stable]

theorem zlat_galPt_eq_image (j : SubspaceFlagVertex K N) (z) : X.zetaLattice S (cong p K N) (vertexEmbeddingMap (gal K σ) j) (galPt σ z) = adelicGeneralLinearMap (gal K σ) '' X.zetaLattice S (cong p K N) j z := by
  refine Set.ext ((adelicGeneralLinearMap_bijective σ).2.forall.2 fun x => ?_)
  rw [(adelicGeneralLinearMap_bijective σ).1.mem_set_image]
  refine (adelicGeneralLinearMap_bijective σ).2.exists.trans (exists_congr fun u => ?_)
  simp only [adelicGeneralLinearMap_mem_cong, galPt, vertexEmbeddingMap, Vx.map_g, ← adelicGeneralLinearMap_emb (h.side σ), ← map_mul, part_adelicGeneralLinearMap_galois σ h, (adelicGeneralLinearMap_bijective σ).1.eq_iff, val_adelicGeneralLinearMap_galois, ← Matrix.map_mul, idem_eq_iff σ h]
end

variable [Fact p.Prime] {π : Submodule R (GA K N → W)}

omit [Group G] [MulSemiringAction G K] in
theorem valid_src {U} : (srcSys G X (coef S U π)).Valid :=
  have v := X.valid_sys (S := S) (U := U) (π := π) (A := .univ)
  ⟨by simp, by simp [mul_smul], fun γ i e => v.free γ i.1 (congrArg Prod.fst e), v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    fun γ _ => v.sub_act γ [], by rintro γ _ _ (rfl : _ = _); rfl⟩

variable [Algebra ℤ_[p] R] (ch : (p : R) = 0) {la : (Af K)ˣ → R} {e : EqKer N K R G}

theorem isPull [NeZero N] (lev : IsLev p S) (ch : (p : R) = 0) (cl : IsClassFn S la) : (tits K N).IsPull (latActG G X) (Prod.fst ⁻¹' X.good)
    (srcSys G X (coef S (cong p K N) π)) (big X S (coef S (cong p K N) π) (tits K N) (srcSys G X (coef S (cong p K N) π))) X.mv
    (X.zetaKernel S (cong p K N) stdTest la) fun v z => (X.zetaLattice S (cong p K N) v.1 z, v.2) :=
  Ab.isPull (pr := Prod.fst) (e := fun v x => (x, v.2))
    (Side.isStdZ (c := 0) lev (ch ▸ .zero) ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, fun _ _ => rfl, by simp⟩ cl) Cut.valid_tits
    ⟨valid_src, fun _ _ => rfl, fun _ _ => id, rfl, rfl⟩ ⟨fun _ _ _ => congrArg Prod.fst, fun _ _ => id, fun _ _ _ => rfl, fun _ _ => rfl⟩

include ch

theorem orientation_eq_one₂ (a b : GA K N) : X.orientationGenerator R a b = 1 := by
  obtain ⟨ζ, z⟩ := X.mu
  have := X.dvd_eps (R := R) X.P (m := 1) fun v _ => ⟨_, by simpa only [pow_one] using z.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩
  simp only [ch, pow_one, zero_dvd_iff, sub_eq_zero] at this
  exact this _

theorem isKer (he : (eqSite N R G X S).IsCochain e) : IsKer X S (fun γ => Prod.map (γ * ·) id) e :=
  ⟨fun r => he.dist r trivial, fun γ r U => by rw [orientation_eq_one₂ ch]; exact he.sym _ (.inl ⟨γ, rfl⟩) r U trivial⟩

theorem isCocycle_push {g} (he : (eqSite N R G X S).IsCocycle g e) {𝒮 : Submodule R (GA K N → W)} :
    (big X S 𝒮 (tits K N) (srcSys G X 𝒮)).IsCocycle (X.sys 𝒮 ∅) Prod.fst Prod.fst g (eqPush e) :=
  IsKer.isCocycle (𝔉 := tits K N) (Ψ := srcSys G X 𝒮) ((isKer ch he.1).comap (fun v : SubspaceFlagVertex K N × SubspaceFlagVertex K N × G => ((v.1.g, v.2.1.g), v.2.2)) fun _ _ => rfl) id
    (fun _ _ => rfl) (by simp) fun _ U t => (ArtinSoluble.Z.K.cob_map ..).symm.trans (he.closed _ U trivial t)

theorem isCo_cup [NeZero N] {g} (he : (eqSite N R G X S).IsCocycle g e) : (big X S (coef S (cong p K N) π) (tits K N) (srcSys G X (coef S (cong p K N) π))).IsCo
    (cup g (fun r => (X.sys (coef S (cong p K N) π) ∅).of (r.map Prod.fst)) (eqPush e)) :=
  (isCocycle_push ch he).1.isCo (valid_big X.valid_sys Cut.valid_tits valid_src) X.valid_sys (Sys.isCo_of _)

theorem zker_galFn_galPt (h : IsGalLev G X S) (cl : IsClassFn S la) (inv : ∀ x, la (ideleMap (gal K σ) x) = la x) (m : W →ₗ[R] W') {φ}
    (hφ : φ ∈ coef S (cong p K N) π) (z) : X.zetaKernel S (cong p K N) stdTest la (galFn σ m φ) (galPt σ z) = m (X.zetaKernel S (cong p K N) stdTest la φ z) := by
  obtain ⟨a, y⟩ := z
  have st : ∀ u ∈ cong p K N, ∀ m : Mat K N N, stdTest (u.val * m) = (stdTest m : R) := fun u hu m => by
    have k {u} (hu : u ∈ cong p K N) {m : Mat K N N} (h : ∀ i j, m i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (i j) : (u.val * m) i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K :=
      sum_mem fun _ _ => mul_mem (entry_mem_integers_of_mem_cong hu _ _) (h _ _)
    exact if_congr ⟨fun h => by simpa only [Units.inv_mul_cancel_left] using k (inv_mem hu) h, k hu⟩ rfl rfl
  obtain ⟨C, c, o⟩ := hφ.2.2.2
  rw [galPt, Cv.zetaKernel_eq_finsum, Cv.zetaKernel_eq_finsum, map_finsum]; swap
  · exact (Cv.fin_cosets isLv_congruence_group c (idem S • (y * a.val))).subset fun x n =>
      ⟨by_contra fun k => left_ne_zero_of_smul n (if_neg k), by_contra fun k => right_ne_zero_of_smul n (o _ k)⟩
  let E : Equiv.Perm (GA K N ⧸ (cong p K N).map (part Sᶜ)) := Quotient.congr (.ofBijective _ (adelicGeneralLinearMap_bijective σ)) fun x x' => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    exact (exists_congr fun u => by simp only [SetLike.mem_coe, Equiv.ofBijective_apply, adelicGeneralLinearMap_mem_cong, ← map_inv, ← map_mul, part_adelicGeneralLinearMap_galois σ h,
      (adelicGeneralLinearMap_bijective σ).1.eq_iff]).trans (adelicGeneralLinearMap_bijective σ).2.exists.symm
  refine (finsum_eq_of_bijective E E.bijective fun x => ?_).symm
  obtain ⟨⟨_, u, hu, rfl⟩, k⟩ := QuotientGroup.mk_out_eq_mul ((cong p K N).map (part Sᶜ)) (adelicGeneralLinearMap (gal K σ) x.out)
  rw [show E x = QuotientGroup.mk (adelicGeneralLinearMap (gal K σ) x.out) from congrArg E x.out_eq.symm, k, Cv.term_inv X h.1 cl.unram isLv_congruence_group st _ _ u hu, map_smul]
  congr 1
  · have this (y : Mat K N N) : stdTest (idem Sᶜ • y.map (finiteAdeleEmbeddingMap (gal K σ))) = (stdTest (idem Sᶜ • y) : R) :=
      if_congr (forall₂_congr fun i j => .trans (by simp [finiteAdeleEmbeddingMap_idem, h.stable]) (finiteAdeleEmbeddingMap_mem_ints_iff (gal K σ))) rfl rfl
    simp only [Cv.term, orientation_eq_one₂ ch, cls_adelicGeneralLinearMap (h.side σ), ← map_div (ideleMap _), inv, ← map_inv, val_adelicGeneralLinearMap_galois, ← Matrix.map_mul, idem_eq_iff σ h, this]
  · simp only [galFn, map_mul, ← (part_adelicGeneralLinearMap_galois σ⁻¹ h u).2, hφ.2.1 _ ((adelicGeneralLinearMap_mem_cong _).2 hu)]; simp

omit ch in
theorem push_gal (he : (eqSite N R G X S).IsCochain e) (m : W →ₗ[R] W') {𝒮 : Submodule R (GA K N → W)} {x x'} (hx : x ∈ testFunctionsOnInvertibles S 𝒮)
    (k : ∀ z, x' (galPt σ z) = m (x z)) (r) : eqPush e (List.map (Prod.map (vertexEmbeddingMap (gal K σ)) (galoisActVertex σ)) r) x' = galFn σ m (eqPush e r x) := by
  refine funext ((adelicGeneralLinearMap_bijective σ).2.forall.2 fun a => ?_)
  rw [galFn, adelicGeneralLinearMap_galois_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id, eqPush, ← integ_image (mat_bij σ).2, eqPush, ← integ_map (he.dist _ trivial) (isSch hx a)]
  refine (congrArg _ (funext fun y => k (a, y))).trans (integ_congr ((isSch hx a).comp m m.map_zero) fun U t _ => ?_)
  rw [← he.sym _ (.inr ⟨σ, rfl⟩) _ U trivial t, one_mul, List.map_map, List.map_map]; rfl

end ArtinAllFields.SphereSpectrum.EquivariantOperator
