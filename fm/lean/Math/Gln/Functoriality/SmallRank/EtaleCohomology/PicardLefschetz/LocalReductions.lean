import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.AffineLineHomotopy
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
open LocalCohomologyReduction

theorem nodeLocalStepAt_of_excision {l : ℕ} (hE : LocalCohomologyEtaleExcision) (hQ : DoublePointCohomologyAt l) : NodeLocalStepAt l := by
  intro Λ _ k _ O K _ _ _ _ h2 π h0 h1 m hm Y _ U y hU hy W _ e _ w hw φ _ hφ
  have key : ∀ i : ℤ, i + 1 = 2 * (m : ℤ) → ∃ c : EtaleHypercohomology (done Λ U.toScheme) i, ∀ a : EtaleHypercohomology (done Λ U.toScheme) i,
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ Y) i), a = lam • c + puL Λ U.ι i b := by
    intro i hi
    obtain ⟨δ, ρ, hδ, -, -⟩ := localCohomologyLongExact_holds₂ Λ l k U.toScheme Y U.ι i
    haveI : IsQuasiCompactSeparated (Sp (affineQuadricFamilyRing O m π)) := ⟨inferInstance, inferInstance⟩
    haveI : IsAlgClosed (IsLocalRing.ResidueField O) := Trait.cl' (O := O) (K := K)
    haveI := of_coef Λ l k
    have hrU : (Set.range U.ι)ᶜ = {y} := by rw [Scheme.Opens.range_ι]; exact hU
    obtain ⟨E1⟩ := hE Λ l k U Y (e ⁻¹ᵁ U) W U.ι (e ⁻¹ᵁ U).ι e (e ∣_ U)
      (isPullback_morphismRestrict e U) y w hrU hw hy (i + 1)
    have hq := compl_puncturedQuadric_eq_singleton (m := m) K h0 h1
    have hrq : (Set.range (puncturedQuadricFamily O m π).ι)ᶜ = {qpt (gq O m π h1)} := by
      rw [Scheme.Opens.range_ι]; exact hq
    have hφ' : φ ⁻¹' {qpt (gq O m π h1)} = {w} := by rw [← hq]; exact hφ
    obtain ⟨E2⟩ := hE Λ l k (puncturedQuadricFamily O m π) (Sp (affineQuadricFamilyRing O m π)) (φ ⁻¹ᵁ puncturedQuadricFamily O m π) W (puncturedQuadricFamily O m π).ι (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι φ
      (φ ∣_ puncturedQuadricFamily O m π) (isPullback_morphismRestrict φ _) _ w hrq hφ'
      (resField_alg _ (gq_surjective O m π h1)) (i + 1)
    have hop : e ⁻¹ᵁ U = φ ⁻¹ᵁ puncturedQuadricFamily O m π := by
      ext x
      have a1 := mem_pre e U w (by rw [hU]; exact hw) x
      have a2 := mem_pre φ (puncturedQuadricFamily O m π) w hφ x
      exact a1.trans a2.symm
    obtain ⟨E3⟩ := localCohomology_congr Λ hop (i + 1)
    have hcyc : ∃ c : LocalCohomology₂ Λ (puncturedQuadricFamily O m π).ι (i + 1), Submodule.span Λ {c} = ⊤ := by
      rw [hi]; exact hQ Λ k O K h2 π h0 h1 m hm
    obtain ⟨c0, hc0⟩ := hcyc
    let D := E1.trans (E3.trans E2.symm)
    obtain ⟨c, hc⟩ := cyc_alg (D.toLinearMap ∘ₗ δ) c0 hc0
    refine ⟨c, fun a => ?_⟩
    obtain ⟨lam, hl⟩ := hc a
    have hk : a - lam • c ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker] at hl ⊢
      exact (LinearEquiv.map_eq_zero_iff D).1 hl
    rw [hδ] at hk
    obtain ⟨b, hb⟩ := hk
    exact ⟨lam, b, by rw [hb]; abel⟩
  exact key _ (by omega)


end DworkFamily.DworkPicardLefschetz.LocalInertiaExcision

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
namespace DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkLocalInertiaAction
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dworkLocalInertiaTrivialAt_of_excision (l : ℕ) [Fact l.Prime] (hq : DoublePointInertiaTrivialAt l) (hl : LocalCokernelEtaleExcision) (hm : DworkEquivariantMorseCharts) : DworkLocalInertiaTrivialAt l := by
  intro t0 p M hM hE hlM ht g hg hd hgt α hα x hx U V hUV hU hV αU hαU k Λ _ _ a
  obtain ⟨W, qW, e, eE, w, φ, φE, h1, h2, h3, h4⟩ := hm t0 p M hM hE ht x hx
  have hθ := thG_tO_sub_thO (t0 := t0) p hg hd hgt
  obtain ⟨αW, hαe, hαφ⟩ := h4 g hg hd hgt hθ α hα
  have hUb : DworkSingularPoints.SmoothLocusOpen p hM ≤ V := fun y hy => by
    have h5 : y ∉ SgS p hM := by
      have : y ∈ ((DworkSingularPoints.SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := hy
      rwa [DworkSingularPoints.coe_Ub_eq_compl_SgS] at this
    have : y ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h5 h.1
    exact this
  have qV : IsQuasiCompactSeparated V.toScheme := DworkSingularPoints.quasiSeparated_of_smoothLocusOpen_le p hM V hUb
  obtain ⟨ζ, hgd, hxe⟩ := DworkSingularPoints.exists_eq_pp_of_singular p hM x hx
  have hxV : x ∈ V := by
    have : x ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h.2 rfl
    exact this
  obtain ⟨xv, hxv, hsep⟩ := sec_pt p hM hgd V (hxe ▸ hxV)
  rw [← hxe] at hxv
  have h2m : 2 * (M / 2) - 1 = M - 1 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have hm1 : 1 ≤ M / 2 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have h2l : IsUnit ((2 * l : ℕ) : p.O) :=
    nat_unit p _ (Nat.mul_ne_zero two_ne_zero (Fact.out : l.Prime).ne_zero)
  have ql := hq Λ k p.O DworkFamily.Kb h2l _ (pi_ne p ht) (pi_nu p) (M / 2) hm1 (thG p g hg) hθ (residue_thG p hg hd) W φ w h3 αW hαφ
  rw [h2m] at ql
  exact chart_step hl Λ l k α U V hUV αU hαU xv
    (by
      rw [hxv]
      intro h
      have : x ∈ (U : Set (xO p hM)) := h
      rw [hU] at this
      exact this hx)
    (fun y hyV hyU => by
      rw [hxv]
      have h5 : y ∈ (V : Set (xO p hM)) := hyV
      rw [hV] at h5
      have h6 : y ∈ SgS p hM := by
        by_contra h
        exact hyU (by
          have : y ∈ (U : Set (xO p hM)) := by rw [hU]; exact h
          exact this)
      by_contra h
      exact h5 ⟨h6, h⟩)
    e w (by rw [hxv]; exact h2)
    (by rw [hU, compl_compl]; exact h1) hsep αW hαe _ ql a


end DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkLocalInertiaAction
attribute [local instance] MvPolynomial.gradedAlgebra

theorem ResidueCharZero.charZero_res {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) : CharZero (IsLocalRing.ResidueField p.O) :=
  charZero_of_injective_ringHom (f := ((eO p).symm : Qb →+* IsLocalRing.ResidueField p.O))
    (eO p).symm.injective

theorem dworkLocalInertiaReductionCharZero_holds : DworkLocalInertiaReductionCharZero := by
  intro l _ hq hl hm
  intro t0 p M hM hE hlM ht g hg hd hgt α hα x hx U V hUV hU hV αU hαU k Λ _ _ a
  obtain ⟨W, qW, e, eE, w, φ, φE, h1, h2, h3, h4⟩ := hm t0 p M hM hE ht x hx
  have hθ := thG_tO_sub_thO (t0 := t0) p hg hd hgt
  obtain ⟨αW, hαe, hαφ⟩ := h4 g hg hd hgt hθ α hα
  have hUb : DworkSingularPoints.SmoothLocusOpen p hM ≤ V := fun y hy => by
    have h5 : y ∉ SgS p hM := by
      have : y ∈ ((DworkSingularPoints.SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := hy
      rwa [DworkSingularPoints.coe_Ub_eq_compl_SgS] at this
    have : y ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h5 h.1
    exact this
  have qV : IsQuasiCompactSeparated V.toScheme := DworkSingularPoints.quasiSeparated_of_smoothLocusOpen_le p hM V hUb
  obtain ⟨ζ, hgd, hxe⟩ := DworkSingularPoints.exists_eq_pp_of_singular p hM x hx
  have hxV : x ∈ V := by
    have : x ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h.2 rfl
    exact this
  obtain ⟨xv, hxv, hsep⟩ := sec_pt p hM hgd V (hxe ▸ hxV)
  rw [← hxe] at hxv
  have h2m : 2 * (M / 2) - 1 = M - 1 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have hm1 : 1 ≤ M / 2 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have h2l : IsUnit ((2 * l : ℕ) : p.O) :=
    nat_unit p _ (Nat.mul_ne_zero two_ne_zero (Fact.out : l.Prime).ne_zero)
  haveI : CharZero (IsLocalRing.ResidueField p.O) := ResidueCharZero.charZero_res p
  have ql := hq Λ k p.O DworkFamily.Kb h2l _ (pi_ne p ht) (pi_nu p) (M / 2) hm1 (thG p g hg) hθ (residue_thG p hg hd) W φ w h3 αW hαφ
  rw [h2m] at ql
  exact chart_step hl Λ l k α U V hUV αU hαU xv
    (by
      rw [hxv]
      intro h
      have : x ∈ (U : Set (xO p hM)) := h
      rw [hU] at this
      exact this hx)
    (fun y hyV hyU => by
      rw [hxv]
      have h5 : y ∈ (V : Set (xO p hM)) := hyV
      rw [hV] at h5
      have h6 : y ∈ SgS p hM := by
        by_contra h
        exact hyU (by
          have : y ∈ (U : Set (xO p hM)) := by rw [hU]; exact h
          exact this)
      by_contra h
      exact h5 ⟨h6, h⟩)
    e w (by rw [hxv]; exact h2)
    (by rw [hU, compl_compl]; exact h1) hsep αW hαe _ ql a

end DworkFamily.DworkPicardLefschetz

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

section lin
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem rk_map (T : V →ₗ[k] V) (A : Submodule k V) :
    Module.finrank k (A.map T) + Module.finrank k ↥(A ⊓ LinearMap.ker T) = Module.finrank k A := by
  have h := LinearMap.finrank_range_add_finrank_ker (T.domRestrict A)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq A (Submodule.comap A.subtype (LinearMap.ker T)),
    Submodule.map_comap_subtype]

theorem fin_map (W E : Submodule k V) (T : V →ₗ[k] V) (hW : ∀ w ∈ W, T w ∈ W)
    (hE : Module.finrank k E ≤ Module.finrank k ↥(W ⊓ E) + 1) :
    Module.finrank k (E.map T) ≤ Module.finrank k ↥(W ⊓ E.map T) + 1 := by
  have h1 := rk_map T E
  have h2 := rk_map T (W ⊓ E)
  have h3 : Module.finrank k ↥((W ⊓ E) ⊓ LinearMap.ker T) ≤ Module.finrank k ↥(E ⊓ LinearMap.ker T) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_right)
  have h4 : Module.finrank k ((W ⊓ E).map T) ≤ Module.finrank k ↥(W ⊓ E.map T) :=
    Submodule.finrank_mono (by
      rintro _ ⟨v, ⟨a, b⟩, rfl⟩
      exact ⟨hW v a, v, b, rfl⟩)
  omega
end lin

variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem gen_off {ι : xK hM ⟶ xO p hM} (h : IsPullback ι (fK hM) (dworkModelStructureMap p hM) (specMapOfRingHom₂ (algebraMap p.O DworkFamily.Kb))) (x : xK hM) :
    ι x ∉ DworkFamily.DworkPicardLefschetz.SgS p hM := by
  intro hx
  obtain ⟨ζ, hg, e⟩ := (mem_singularSet_iff_exists_eq_pp p hM _).1 hx
  have e1 : dworkModelStructureMap p hM (ι x) = specMapOfRingHom₂ (algebraMap p.O DworkFamily.Kb) (fK hM x) := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  have e2 : ∀ q : Sp Qb, dworkModelStructureMap p hM (dworkNodePoint p hM hg q) = specMapOfRingHom₂ (piO p) q := fun q => by
    rw [← nodePoint_comp_structureMap p hM hg]
    rfl
  have e3 := e1.symm.trans ((congrArg (dworkModelStructureMap p hM) e).trans (e2 (IsLocalRing.closedPoint Qb)))
  have h1 : tO p - thO p t0 ∈ (specMapOfRingHom₂ (piO p) (IsLocalRing.closedPoint Qb : Sp Qb)).asIdeal := by
    have h0 : piO p (tO p - thO p t0) = 0 := by rw [map_sub, residueMap_parameter, residueMap_constant, sub_self]
    change piO p (tO p - thO p t0) ∈ (IsLocalRing.closedPoint Qb : Sp Qb).asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  rw [← e3] at h1
  have h2 : algebraMap p.O DworkFamily.Kb (tO p - thO p t0) ∈ (fK hM x).asIdeal := h1
  have h3 : (fK hM x).asIdeal = ⊥ := @Ideal.eq_bot_of_prime DworkFamily.Kb _ _ (fK hM x).isPrime
  rw [h3, Ideal.mem_bot] at h2
  exact tO_sub_thO_ne_zero p (Subtype.ext h2)
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints

namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra DworkSingularPoints
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dworkCoreReduction_holds : DworkFamily.DworkPicardLefschetz.DworkCoreReduction := by
  intro hA hL _ hMo l _ j M hM n u hp hl hdrk t0 p g ht hd hg
  have hev : Even M := by
    obtain ⟨m, hm⟩ := hp.odd
    exact ⟨m, by omega⟩
  obtain ⟨ι, EK, hι⟩ := gen_sq p hM
  obtain ⟨α, hα1, hα2⟩ := alpha_ex p hM g hd hg
  have hSc : ((singularSet_finite p hM).toFinset : Set (xO p hM)) = DworkFamily.DworkPicardLefschetz.SgS p hM := Set.Finite.coe_toFinset _
  have hr : Set.range ι ⊆ Set.range (SmoothLocusOpen p hM).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
    exact gen_off p hM hι x
  have hιU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr ≫ (SmoothLocusOpen p hM).ι = ι := IsOpenImmersion.lift_fac _ _ _
  have hlu : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  obtain ⟨W, w1, w2, w3⟩ := hA l p.O DworkFamily.Kb hlu (xO p hM) (xK hM) (pullback (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)))
    (dworkModelStructureMap p hM) (proj_O p hM) (fK hM) ι hι (pullback.snd _ _) (pullback.fst _ _) (IsPullback.of_hasPullback _ _)
    (singularSet_finite p hM).toFinset (SmoothLocusOpen p hM) (by rw [hSc, coe_Ub_eq_compl_SgS]) (smooth_U p hM) (fun V h => quasiSeparated_of_smoothLocusOpen_le p hM V h)
    (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr) hιU (isPullback_restrict_of_mono hι _ _ hιU) (M - 1)
    (fun k Λ _ _ x hx V hUV hV => loc_step p hM hL hMo hev ht Λ l k x ((Set.Finite.mem_toFinset _).1 hx) V hUV
      (by rwa [hSc] at hV))
    (DworkDiagonalGroup M) (dworkModelAction p hM) (dworkGenericFibreAction hM) (dworkModelAction_comp_structureMap p hM)
    (fun h => (comm_h (hO p hM) (hK hM) EK ρK _ (hv_mem h)).symm) (dworkModelAction_mul p hM) (dworkModelAction_one p hM)
    (fun h x hx => (Set.Finite.mem_toFinset _).2 (act_S p hM h x ((Set.Finite.mem_toFinset _).1 hx)))
    (fun x hx y hy => act_trans p hM x y ((Set.Finite.mem_toFinset _).1 hx) ((Set.Finite.mem_toFinset _).1 hy))
    α (aG hM g) hα1 (hα2 ι EK)
  have hsys := symmetrySystem_genericFibre₂ hM l hp hl (M - 1)
  have := hsys.fd
  let a := DworkFamily.labelNat (M + 1) n u
  let ψ : DworkDiagonalGroup M →* (Ql l)ˣ :=
    { toFun := fun h => Units.mk0 (diagonalCharValue l j a (hv h))⁻¹ (inv_ne_zero (EigenProjectorAlgebra.characterValue_ne_zero_of_mem l j a (hv_mem h)))
      map_one' := Units.ext (by simp [hv_one, diagonalCharValue])
      map_mul' := fun h h' => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul, dworkDiagonalGroup_map_mul, EigenProjectorAlgebra.characterValue_mul₃, mul_inv]) }
  let E : Submodule (Ql l) (V l (xK hM) (M - 1)) := LinearMap.range (Ech l (aK hM) j a (M - 1))
  have hE := w3 ψ E (by
    rintro _ ⟨x, rfl⟩ h
    have := LinearMap.congr_fun (action_comp_characterProjector (D := fun ξ => pb l ((aK hM).h ξ) (M - 1)) j a hsys.Dm (hv_mem h)) x
    exact this)
  refine ⟨W, w1, ?_⟩
  have hS : SymmetrisedEigenspaceAllRanks l (aK hM) j a n u (M - 1) = E.map (PullbackSymmetrisationAllRanks l (aK hM) n u (M - 1)) := LinearMap.range_comp _ _
  rw [hS]
  refine fin_map W E _ (fun w hw => ?_) hE
  simp only [PullbackSymmetrisationAllRanks, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m _ => ?_
  exact w2 ((hAct (iO p hM) (thO p)).p _) ((aK hM).p _) (comm_p (θ₁ := thO p) (θ₂ := kcH) (hO p hM) (hK hM) EK _).symm w hw
end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkModelAutomorphism
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra DworkFamily.DworkPicardLefschetz.DworkSingularPoints
attribute [local instance] MvPolynomial.gradedAlgebra

variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem singular_point_mem_specialFibre (y : xO p hM) (hy : y ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) :
    ∃ z : ↑(pullback (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O))),
      pullback.fst (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)) z = y := by
  obtain ⟨ζ, hg, rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM _).1 hy
  have e0 : specMapOfRingHom₂ (piO p) = specMapOfRingHom₂ (eO p : IsLocalRing.ResidueField p.O →+* Qb) ≫ specMapOfRingHom₂ (IsLocalRing.residue p.O) := by
    simp only [piO, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e2 : ∀ q : Sp Qb, dworkModelStructureMap p hM (dworkNodePoint p hM hg q) = specMapOfRingHom₂ (IsLocalRing.residue p.O)
      (specMapOfRingHom₂ (eO p : IsLocalRing.ResidueField p.O →+* Qb) q) := fun q => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← e0, ← nodePoint_comp_structureMap p hM hg]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ (e2 (IsLocalRing.closedPoint Qb))
  exact ⟨z, hz⟩

theorem exists_dworkModel_semilinear_endomorphism (g : DworkFamily.GK) (hd : MoretBaillyTheory.DecOn p g Set.univ id) (hg : g DworkFamily.tt = DworkFamily.tt) :
    ∃ α : xO p hM ⟶ xO p hM, ActsByPermSubstitution (iO p hM) (iO p hM) (thG p g hd.1).toRingHom (up (M := M) (1 : p.O)) 1 α ∧
      pullback.fst (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)) ≫ α = pullback.fst _ _ ∧
      (∀ ι : xK hM ⟶ xO p hM, ActsByPermSubstitution (iK hM) (iO p hM) (algebraMap p.O DworkFamily.Kb) (up (1 : DworkFamily.Kb)) 1 ι →
        aG hM g ≫ ι = ι ≫ α) ∧ Function.Injective α := by
  have := (hO p hM).1
  let θ : p.O →+* p.O := (thG p g hd.1).toRingHom
  let θ' : p.O →+* p.O := (thG p g hd.1).symm.toRingHom
  have ht : θ (tO p) = tO p := Subtype.ext hg
  have ht' : θ' (tO p) = tO p := by
    have : θ' (θ (tO p)) = tO p := (thG p g hd.1).symm_apply_apply _
    rwa [ht] at this
  obtain ⟨α, E⟩ := sAut (hO p hM) θ (1 : p.Oˣ) (by simp) (by rw [Units.val_one, mul_one]; exact ht)
  obtain ⟨α', E'⟩ := sAut (hO p hM) θ' (1 : p.Oˣ) (by simp) (by rw [Units.val_one, mul_one]; exact ht')
  rw [Units.val_one] at E E'
  have hθ : (piO p).comp θ = piO p := by
    have := dec_pi p (σ := 1) hd
    exact this
  have hinv : α ≫ α' = 𝟙 _ := by
    have Ec := ActsByPermSubstitution.comp E E'
    have e1 : θ.comp θ' = RingHom.id _ := RingHom.ext fun z => (thG p g hd.1).apply_symm_apply z
    have e2 : (fun k : Fin (M + 1) => up (M := M) (1 : p.O) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        θ (up (M := M) (1 : p.O) k)) = fun _ => 1 := by
      simp [up_one]
    rw [e1, e2, mul_one] at Ec
    exact ActsByPermSubstitution.uniq Ec ActsByPermSubstitution.id'
  refine ⟨α, E, specialFibre_fixed_of_trivial_on_residueField p hM α θ hθ E, fun ι EK => ?_, Function.LeftInverse.injective (g := α') fun x => ?_⟩
  · have Eb := genericAut_actsByPermSubstitution hM g (z := 1) (by simp) (by
      rw [hg, ← constantHom_apply, map_one, one_mul])
    refine (sq_comm EK E Eb (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)).symm
    simp [up_one, inv_one, ← constantHom_apply]
  · rw [← Scheme.Hom.comp_apply, hinv]
    rfl

theorem range_smoothLocus_comp_subset_smoothLocus (α : xO p hM ⟶ xO p hM)
    (h1 : pullback.fst (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)) ≫ α = pullback.fst _ _)
    (h2 : Function.Injective α) : Set.range ((SmoothLocusOpen p hM).ι ≫ α) ⊆ Set.range (SmoothLocusOpen p hM).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
  intro hy
  obtain ⟨z, hz⟩ := singular_point_mem_specialFibre p hM _ hy
  have hx : (SmoothLocusOpen p hM).ι x ∈ ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := x.2
  rw [coe_Ub_eq_compl_SgS] at hx
  have e : α ((SmoothLocusOpen p hM).ι x) = α (((SmoothLocusOpen p hM).ι ≫ α) x) := by
    rw [← hz, ← Scheme.Hom.comp_apply (pullback.fst _ _) α, h1, hz, Scheme.Hom.comp_apply]
  rw [← h2 e] at hy
  exact hx hy
end DworkFamily.DworkPicardLefschetz.DworkModelAutomorphism

namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra DworkSingularPoints DworkModelAutomorphism
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dworkUnipotentCoreReduction_holds : DworkFamily.DworkPicardLefschetz.DworkUnipotentCoreReduction := by
  intro hA hL _ hMo hLo l _ j M hM n u hp hl hdrk t0 p g ht hd hg
  have hev : Even M := by
    obtain ⟨m, hm⟩ := hp.odd
    exact ⟨m, by omega⟩
  obtain ⟨ι, EK, hι⟩ := gen_sq p hM
  obtain ⟨α, hαE, hα1, hα2, hαi⟩ := exists_dworkModel_semilinear_endomorphism p hM g hd hg
  have hSc : ((singularSet_finite p hM).toFinset : Set (xO p hM)) = DworkFamily.DworkPicardLefschetz.SgS p hM := Set.Finite.coe_toFinset _
  have hr : Set.range ι ⊆ Set.range (SmoothLocusOpen p hM).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
    exact gen_off p hM hι x
  have hιU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr ≫ (SmoothLocusOpen p hM).ι = ι := IsOpenImmersion.lift_fac _ _ _
  have hlu : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  have hrU := range_smoothLocus_comp_subset_smoothLocus p hM α hα1 hαi
  have hαU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ((SmoothLocusOpen p hM).ι ≫ α) hrU ≫ (SmoothLocusOpen p hM).ι = (SmoothLocusOpen p hM).ι ≫ α :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨W, w1, w2, w3, w4⟩ := hA l p.O DworkFamily.Kb hlu (xO p hM) (xK hM)
    (pullback (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)))
    (dworkModelStructureMap p hM) (proj_O p hM) (fK hM) ι hι (pullback.snd _ _) (pullback.fst _ _) (IsPullback.of_hasPullback _ _)
    (singularSet_finite p hM).toFinset (SmoothLocusOpen p hM) (by rw [hSc, coe_Ub_eq_compl_SgS]) (smooth_U p hM) (fun V h => quasiSeparated_of_smoothLocusOpen_le p hM V h)
    (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr) hιU (isPullback_restrict_of_mono hι _ _ hιU) (M - 1)
    (fun k Λ _ _ x hx V hUV hV => loc_step p hM hL hMo hev ht Λ l k x ((Set.Finite.mem_toFinset _).1 hx) V hUV
      (by rwa [hSc] at hV))
    (DworkDiagonalGroup M) (dworkModelAction p hM) (dworkGenericFibreAction hM) (dworkModelAction_comp_structureMap p hM)
    (fun h => (comm_h (hO p hM) (hK hM) EK ρK _ (hv_mem h)).symm) (dworkModelAction_mul p hM) (dworkModelAction_one p hM)
    (fun h x hx => (Set.Finite.mem_toFinset _).2 (act_S p hM h x ((Set.Finite.mem_toFinset _).1 hx)))
    (fun x hx y hy => act_trans p hM x y ((Set.Finite.mem_toFinset _).1 hx) ((Set.Finite.mem_toFinset _).1 hy))
    α (aG hM g) hα1 (hα2 ι EK) (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ((SmoothLocusOpen p hM).ι ≫ α) hrU) hαU
    (fun k Λ _ _ x hx V hUV hV a => hLo l t0 p M hM hev hl ht g hd.1 hd hg α hαE x
      ((Set.Finite.mem_toFinset _).1 hx) (SmoothLocusOpen p hM) V hUV (coe_Ub_eq_compl_SgS p hM) (by rwa [hSc] at hV) _ hαU k Λ a)
  have hsys := symmetrySystem_genericFibre₂ hM l hp hl (M - 1)
  have := hsys.fd
  let a := DworkFamily.labelNat (M + 1) n u
  let ψ : DworkDiagonalGroup M →* (Ql l)ˣ :=
    { toFun := fun h => Units.mk0 (diagonalCharValue l j a (hv h))⁻¹ (inv_ne_zero (EigenProjectorAlgebra.characterValue_ne_zero_of_mem l j a (hv_mem h)))
      map_one' := Units.ext (by simp [hv_one, diagonalCharValue])
      map_mul' := fun h h' => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul, dworkDiagonalGroup_map_mul, EigenProjectorAlgebra.characterValue_mul₃, mul_inv]) }
  let E : Submodule (Ql l) (V l (xK hM) (M - 1)) := LinearMap.range (Ech l (aK hM) j a (M - 1))
  have hE := w3 ψ E (by
    rintro _ ⟨x, rfl⟩ h
    have := LinearMap.congr_fun (action_comp_characterProjector (D := fun ξ => pb l ((aK hM).h ξ) (M - 1)) j a hsys.Dm (hv_mem h)) x
    exact this)
  refine ⟨W, w1, ?_, fun v _ => w4 v⟩
  have hS : SymmetrisedEigenspaceAllRanks l (aK hM) j a n u (M - 1) = E.map (PullbackSymmetrisationAllRanks l (aK hM) n u (M - 1)) := LinearMap.range_comp _ _
  rw [hS]
  refine fin_map W E _ (fun w hw => ?_) hE
  simp only [PullbackSymmetrisationAllRanks, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m _ => ?_
  exact w2 ((hAct (iO p hM) (thO p)).p _) ((aK hM).p _) (comm_p (θ₁ := thO p) (θ₂ := kcH) (hO p hM) (hK hM) EK _).symm w hw
end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra DworkSingularPoints DworkModelAutomorphism
attribute [local instance] MvPolynomial.gradedAlgebra

section step
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem locStepAt {l : ℕ} (ha : DworkFamily.DworkPicardLefschetz.NodeLocalStepAt l) (hm : DworkFamily.DworkPicardLefschetz.DworkMorseCharts) (hev : Even M) (ht : t0 ^ (M + 1) = 1)
    (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (x : xO p hM) (hx : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) (V : (xO p hM).Opens)
    (hUV : SmoothLocusOpen p hM ≤ V) (hV : (V : Set (xO p hM)) = (DworkFamily.DworkPicardLefschetz.SgS p hM \ {x})ᶜ) :
    ∃ c : EtaleHypercohomology (done Λ (SmoothLocusOpen p hM).toScheme) ((M - 1 : ℕ) : ℤ), ∀ a : EtaleHypercohomology (done Λ (SmoothLocusOpen p hM).toScheme) ((M - 1 : ℕ) : ℤ),
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ V.toScheme) ((M - 1 : ℕ) : ℤ)),
        a = lam • c + puL Λ ((xO p hM).homOfLE hUV) ((M - 1 : ℕ) : ℤ) b := by
  have hl : l ≠ 0 := (Coef.pr (Λ := Λ) (l := l) (k := k)).ne_zero
  obtain ⟨W, _, e, _, w, φ, _, h1, h2, h3⟩ := hm t0 p M hM hev ht x hx
  have : IsQuasiCompactSeparated V.toScheme := quasiSeparated_of_smoothLocusOpen_le p hM V hUV
  have hxV : x ∈ V := by
    rw [← SetLike.mem_coe, hV]
    simp
  let y : V.toScheme := ⟨x, hxV⟩
  obtain ⟨f, g, fg, gf, fι⟩ := opens_iso _ V hUV
  have hU' : (((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens)) : Set V.toScheme)ᶜ = {y} := by
    ext z
    have hz : z.1 ∈ (V : Set (xO p hM)) := z.2
    rw [hV] at hz
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz
    have e1 : z ∉ ((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens) : Set V.toScheme) ↔ z.1 ∈ DworkFamily.DworkPicardLefschetz.SgS p hM := by
      have : z ∈ ((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens) : Set V.toScheme) ↔
          z.1 ∈ ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := Iff.rfl
      rw [this, coe_Ub_eq_compl_SgS]
      simp
    rw [Set.mem_compl_iff, e1, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (hz h), fun h => by rw [h]; exact hx⟩
  have hr : Set.range e ⊆ Set.range V.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, ← SetLike.mem_coe, hV]
    rintro ⟨s1, s2⟩
    have : v ∈ e.base ⁻¹' DworkFamily.DworkPicardLefschetz.SgS p hM := s1
    rw [h1] at this
    exact s2 (by rw [Set.mem_singleton_iff.1 this]; exact h2)
  let e' := IsOpenImmersion.lift V.ι e hr
  have he' : e' ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  have : Etale e' := by
    have : Etale (e' ≫ V.ι) := he' ▸ inferInstance
    exact Etale.of_comp _ V.ι
  have hpre : e' ⁻¹' {y} = {w} := by
    have : e' w = y := Subtype.ext (by
      change V.ι (e' w) = x
      rw [← Scheme.Hom.comp_apply, he']; exact h2)
    ext v
    constructor
    · intro hv
      have h4 : e v = x := by
        rw [← he', Scheme.Hom.comp_apply, Set.mem_preimage.1 hv]
        rfl
      have h5 : v ∈ e.base ⁻¹' DworkFamily.DworkPicardLefschetz.SgS p hM := by
        rw [Set.mem_preimage]
        exact h4 ▸ hx
      rwa [h1] at h5
    · rintro rfl
      exact this
  obtain ⟨ζ, hg, hxz⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hx
  have hzr : Set.range (dworkNodePoint p hM hg) ⊆ Set.range V.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v (IsLocalRing.closedPoint Qb), Scheme.Opens.range_ι]
    change pp p hM hg ∈ (V : Set (xO p hM))
    rw [← hxz]; exact hxV
  have hsep : IsSepClosed (V.toScheme.residueField y) := by
    have h6 := sep_res p (V.ι ≫ dworkModelStructureMap p hM) (IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr) (by
      rw [IsOpenImmersion.lift_fac_assoc]; exact nodePoint_comp_structureMap p hM hg)
    have h8 : ∀ q : Sp Qb, (IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr ≫ V.ι) q = dworkNodePoint p hM hg q := fun q => by
      rw [IsOpenImmersion.lift_fac]
    have h7 : IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr (IsLocalRing.closedPoint Qb) = y :=
      Subtype.ext ((h8 (IsLocalRing.closedPoint Qb)).trans hxz.symm)
    rwa [h7] at h6
  have hm1 : 1 ≤ M / 2 := by
    obtain ⟨n, rfl⟩ := hev
    omega
  have hr2 : 2 * (M / 2) - 1 = M - 1 := by
    obtain ⟨n, rfl⟩ := hev
    omega
  have h2l : IsUnit ((2 * l : ℕ) : p.O) := nat_unit p _ (by omega)
  have key := ha Λ k p.O DworkFamily.Kb h2l (tO p - thO p t0) (tO_sub_thO_ne_zero p) (not_isUnit_tO_sub_thO p) (M / 2) hm1 V.toScheme (V.ι ⁻¹ᵁ SmoothLocusOpen p hM) y hU'
    hsep W e' w hpre φ h3
  rw [hr2] at key
  obtain ⟨c, hc⟩ := key
  refine ⟨puL Λ f _ c, fun a => ?_⟩
  obtain ⟨lam, b, hb⟩ := hc (puL Λ g _ a)
  refine ⟨lam, b, ?_⟩
  have e1 : a = puL Λ f _ (puL Λ g _ a) := by
    rw [← puL_comp, fg, puL_id]
  rw [e1, hb, map_add, map_smul, ← puL_comp, fι]

end step

theorem dworkCoreAt_of_abstract (l : ℕ) [Fact l.Prime] (hA : AbstractPicardLefschetz) (hL : NodeLocalStepAt l) (hMo : DworkMorseCharts) : DworkCoreAt l := by
  intro j M hM n u hp hl hdrk t0 p g ht hd hg
  have hev : Even M := by
    obtain ⟨m, hm⟩ := hp.odd
    exact ⟨m, by omega⟩
  obtain ⟨ι, EK, hι⟩ := gen_sq p hM
  obtain ⟨α, hα1, hα2⟩ := alpha_ex p hM g hd hg
  have hSc : ((singularSet_finite p hM).toFinset : Set (xO p hM)) = DworkFamily.DworkPicardLefschetz.SgS p hM := Set.Finite.coe_toFinset _
  have hr : Set.range ι ⊆ Set.range (SmoothLocusOpen p hM).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
    exact gen_off p hM hι x
  have hιU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr ≫ (SmoothLocusOpen p hM).ι = ι := IsOpenImmersion.lift_fac _ _ _
  have hlu : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  obtain ⟨W, w1, w2, w3⟩ := hA l p.O DworkFamily.Kb hlu (xO p hM) (xK hM) (pullback (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)))
    (dworkModelStructureMap p hM) (proj_O p hM) (fK hM) ι hι (pullback.snd _ _) (pullback.fst _ _) (IsPullback.of_hasPullback _ _)
    (singularSet_finite p hM).toFinset (SmoothLocusOpen p hM) (by rw [hSc, coe_Ub_eq_compl_SgS]) (smooth_U p hM) (fun V h => quasiSeparated_of_smoothLocusOpen_le p hM V h)
    (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr) hιU (isPullback_restrict_of_mono hι _ _ hιU) (M - 1)
    (fun k Λ _ _ x hx V hUV hV => locStepAt p hM hL hMo hev ht Λ k x ((Set.Finite.mem_toFinset _).1 hx) V hUV
      (by rwa [hSc] at hV))
    (DworkDiagonalGroup M) (dworkModelAction p hM) (dworkGenericFibreAction hM) (dworkModelAction_comp_structureMap p hM)
    (fun h => (comm_h (hO p hM) (hK hM) EK ρK _ (hv_mem h)).symm) (dworkModelAction_mul p hM) (dworkModelAction_one p hM)
    (fun h x hx => (Set.Finite.mem_toFinset _).2 (act_S p hM h x ((Set.Finite.mem_toFinset _).1 hx)))
    (fun x hx y hy => act_trans p hM x y ((Set.Finite.mem_toFinset _).1 hx) ((Set.Finite.mem_toFinset _).1 hy))
    α (aG hM g) hα1 (hα2 ι EK)
  have hsys := symmetrySystem_genericFibre₂ hM l hp hl (M - 1)
  have := hsys.fd
  let a := DworkFamily.labelNat (M + 1) n u
  let ψ : DworkDiagonalGroup M →* (Ql l)ˣ :=
    { toFun := fun h => Units.mk0 (diagonalCharValue l j a (hv h))⁻¹ (inv_ne_zero (EigenProjectorAlgebra.characterValue_ne_zero_of_mem l j a (hv_mem h)))
      map_one' := Units.ext (by simp [hv_one, diagonalCharValue])
      map_mul' := fun h h' => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul, dworkDiagonalGroup_map_mul, EigenProjectorAlgebra.characterValue_mul₃, mul_inv]) }
  let E : Submodule (Ql l) (V l (xK hM) (M - 1)) := LinearMap.range (Ech l (aK hM) j a (M - 1))
  have hE := w3 ψ E (by
    rintro _ ⟨x, rfl⟩ h
    have := LinearMap.congr_fun (action_comp_characterProjector (D := fun ξ => pb l ((aK hM).h ξ) (M - 1)) j a hsys.Dm (hv_mem h)) x
    exact this)
  refine ⟨W, w1, ?_⟩
  have hS : SymmetrisedEigenspaceAllRanks l (aK hM) j a n u (M - 1) = E.map (PullbackSymmetrisationAllRanks l (aK hM) n u (M - 1)) := LinearMap.range_comp _ _
  rw [hS]
  refine fin_map W E _ (fun w hw => ?_) hE
  simp only [PullbackSymmetrisationAllRanks, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m _ => ?_
  exact w2 ((hAct (iO p hM) (thO p)).p _) ((aK hM).p _) (comm_p (θ₁ := thO p) (θ₂ := kcH) (hO p hM) (hK hM) EK _).symm w hw

theorem dworkUnipotentCoreAt_of_abstract (l : ℕ) [Fact l.Prime] (hA : AbstractPicardLefschetzUnipotent) (hL : NodeLocalStepAt l) (hMo : DworkMorseCharts) (hLo : DworkLocalInertiaTrivialAt l) : DworkUnipotentCoreAt l := by
  intro j M hM n u hp hl hdrk t0 p g ht hd hg
  have hev : Even M := by
    obtain ⟨m, hm⟩ := hp.odd
    exact ⟨m, by omega⟩
  obtain ⟨ι, EK, hι⟩ := gen_sq p hM
  obtain ⟨α, hαE, hα1, hα2, hαi⟩ := exists_dworkModel_semilinear_endomorphism p hM g hd hg
  have hSc : ((singularSet_finite p hM).toFinset : Set (xO p hM)) = DworkFamily.DworkPicardLefschetz.SgS p hM := Set.Finite.coe_toFinset _
  have hr : Set.range ι ⊆ Set.range (SmoothLocusOpen p hM).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
    exact gen_off p hM hι x
  have hιU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr ≫ (SmoothLocusOpen p hM).ι = ι := IsOpenImmersion.lift_fac _ _ _
  have hlu : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  have hrU := range_smoothLocus_comp_subset_smoothLocus p hM α hα1 hαi
  have hαU : IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ((SmoothLocusOpen p hM).ι ≫ α) hrU ≫ (SmoothLocusOpen p hM).ι = (SmoothLocusOpen p hM).ι ≫ α :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨W, w1, w2, w3, w4⟩ := hA l p.O DworkFamily.Kb hlu (xO p hM) (xK hM)
    (pullback (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)))
    (dworkModelStructureMap p hM) (proj_O p hM) (fK hM) ι hι (pullback.snd _ _) (pullback.fst _ _) (IsPullback.of_hasPullback _ _)
    (singularSet_finite p hM).toFinset (SmoothLocusOpen p hM) (by rw [hSc, coe_Ub_eq_compl_SgS]) (smooth_U p hM) (fun V h => quasiSeparated_of_smoothLocusOpen_le p hM V h)
    (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ι hr) hιU (isPullback_restrict_of_mono hι _ _ hιU) (M - 1)
    (fun k Λ _ _ x hx V hUV hV => locStepAt p hM hL hMo hev ht Λ k x ((Set.Finite.mem_toFinset _).1 hx) V hUV
      (by rwa [hSc] at hV))
    (DworkDiagonalGroup M) (dworkModelAction p hM) (dworkGenericFibreAction hM) (dworkModelAction_comp_structureMap p hM)
    (fun h => (comm_h (hO p hM) (hK hM) EK ρK _ (hv_mem h)).symm) (dworkModelAction_mul p hM) (dworkModelAction_one p hM)
    (fun h x hx => (Set.Finite.mem_toFinset _).2 (act_S p hM h x ((Set.Finite.mem_toFinset _).1 hx)))
    (fun x hx y hy => act_trans p hM x y ((Set.Finite.mem_toFinset _).1 hx) ((Set.Finite.mem_toFinset _).1 hy))
    α (aG hM g) hα1 (hα2 ι EK) (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι ((SmoothLocusOpen p hM).ι ≫ α) hrU) hαU
    (fun k Λ _ _ x hx V hUV hV a => hLo t0 p M hM hev hl ht g hd.1 hd hg α hαE x
      ((Set.Finite.mem_toFinset _).1 hx) (SmoothLocusOpen p hM) V hUV (coe_Ub_eq_compl_SgS p hM) (by rwa [hSc] at hV) _ hαU k Λ a)
  have hsys := symmetrySystem_genericFibre₂ hM l hp hl (M - 1)
  have := hsys.fd
  let a := DworkFamily.labelNat (M + 1) n u
  let ψ : DworkDiagonalGroup M →* (Ql l)ˣ :=
    { toFun := fun h => Units.mk0 (diagonalCharValue l j a (hv h))⁻¹ (inv_ne_zero (EigenProjectorAlgebra.characterValue_ne_zero_of_mem l j a (hv_mem h)))
      map_one' := Units.ext (by simp [hv_one, diagonalCharValue])
      map_mul' := fun h h' => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul, dworkDiagonalGroup_map_mul, EigenProjectorAlgebra.characterValue_mul₃, mul_inv]) }
  let E : Submodule (Ql l) (V l (xK hM) (M - 1)) := LinearMap.range (Ech l (aK hM) j a (M - 1))
  have hE := w3 ψ E (by
    rintro _ ⟨x, rfl⟩ h
    have := LinearMap.congr_fun (action_comp_characterProjector (D := fun ξ => pb l ((aK hM).h ξ) (M - 1)) j a hsys.Dm (hv_mem h)) x
    exact this)
  refine ⟨W, w1, ?_, fun v _ => w4 v⟩
  have hS : SymmetrisedEigenspaceAllRanks l (aK hM) j a n u (M - 1) = E.map (PullbackSymmetrisationAllRanks l (aK hM) n u (M - 1)) := LinearMap.range_comp _ _
  rw [hS]
  refine fin_map W E _ (fun w hw => ?_) hE
  simp only [PullbackSymmetrisationAllRanks, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m _ => ?_
  exact w2 ((hAct (iO p hM) (thO p)).p _) ((aK hM).p _) (comm_p (θ₁ := thO p) (θ₂ := kcH) (hO p hM) (hK hM) EK _).symm w hw

end DworkFamily.DworkPicardLefschetz.LocalInertiaExcision
end
end
