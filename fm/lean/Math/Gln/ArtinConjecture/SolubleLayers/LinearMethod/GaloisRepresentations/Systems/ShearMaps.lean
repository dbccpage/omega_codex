import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.BoundaryRings
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic
noncomputable section
namespace ArtinSoluble.L.Rep
open IsLocalRing
open Fix (Lev 𝔸 univ lower)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (Λ : Type) {Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra ℤ_[p] Λ]
  [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [Algebra ℤ_[p] Λ'] (S : Lev D.K) {T : Lev D.K}
set_option linter.unusedSectionVars false

namespace Shear
theorem map_toTorus {S : Lev D.K} (h : S.S ⊆ T.S) (g : D.GK) : Torus.map (Cl.map le_rfl h) (toTorus _ _ g) = toTorus _ _ g :=
  (Lead.tori D.K).lowering_projection h g

theorem exists_root : ∃ e : Torus D.K.toSubgroup S.S →* ℤ_[p]ˣ, ∀ g, e (toTorus _ _ g) = D.sqrtEps g := by
  refine ⟨_, (toTorus D.K.toSubgroup S.S).toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv toTorus_surjective)
    ⟨D.sqrtEps, fun g hg => D.sqrtEps_eq_one (G.Char.eps_torsion (D := D.toR) le_rfl ?_)⟩⟩
  have fin : IsOfFinOrder (toCl _ S.S g) := (Set.Finite.isClosed (IsFiniteZpModule.finite_torsion (p := p) (G := Cl D.K.toSubgroup S.S))).closure_subset
    ((QuotientGroup.eq_one_iff _).1 hg)
  have e : Cl.map le_rfl S.level.pPlaces_subset (toCl _ S.S g) = toCl _ _ g := (Lead.full D.K).lowering_projection (S := ⟨_, isLevel_pPlaces _⟩) S.level.pPlaces_subset g
  exact e ▸ (Cl.map le_rfl S.level.pPlaces_subset).toMonoidHom.isOfFinOrder fin

def root : Torus D.K.toSubgroup S.S →* Λˣ := (Units.map (algebraMap ℤ_[p] Λ).toMonoidHom).comp (exists_root S).choose

@[simp] theorem root_apply (g) : (root Λ S (toTorus _ _ g)).1 = algebraMap ℤ_[p] Λ (D.sqrtEps g) := by
  rw [← (exists_root S).choose_spec]; rfl

theorem dvd_root (g) : (p : Λ) ∣ (root Λ S g).1 - 1 := by
  obtain ⟨g, rfl⟩ := toTorus_surjective g
  have : (p : ℤ_[p]) ∣ D.sqrtEps g - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.sqrtEps_spec.2.1 g]
  simpa using map_dvd (algebraMap ℤ_[p] Λ) this

theorem root_mem (g) : (root Λ S g).1 - 1 ∈ maximalIdeal Λ := Ideal.mem_of_dvd _ (dvd_root Λ S g) (PComplete.mem_maximalIdeal p Λ)
theorem inv_root_mem (g) : ((root Λ S)⁻¹ g).1 - 1 ∈ maximalIdeal Λ := by simpa using root_mem Λ S g⁻¹

abbrev centre : 𝔸 D.B Λ S →+* 𝔸 D.B Λ S := (S.edge D.B).twist (root Λ S) (root_mem Λ S)

theorem centre_eq (h : (p : Λ) = 0) (x) : centre Λ S x = x :=
  twist_one _ (fun g => by simpa [h, sub_eq_zero] using dvd_root Λ S g) x

def toΓ : Torus D.K.toSubgroup S.S →ₜ* D.Γ := Torus.lift (D.clToΓ S.level.pPlaces_subset)
@[simp] theorem toΓ_apply (g) : toΓ S (toTorus _ _ g) = D.toΓ g := rfl

theorem isHom : (S.edge D.B).IsHom (edgeΓ D) (toΓ S) := Lead.isHom_of D.B (le_refl D.K) (π' := D.toT (⊥ : LagrangianBundles.Lev D).S) _ fun _ _ _ _ => rfl

theorem c_mul_c : D.c * D.c ∈ D.K := D.Kω_le_K (proPKer_le D.Kω.isOpen D.c_sq)

theorem mem_of_c (hc : D.CStable S.S) (w) (h : D.c • w ∈ S.S) : w ∈ S.S := by
  simpa [mul_smul] using S.level.stable _ (inv_mem (c_mul_c (D := D))) _ (hc _ h)

def inv (hc : D.CStable S.S) : Torus D.K.toSubgroup S.S →ₜ* Torus D.K.toSubgroup S.S :=
  Torus.map (Cl.conj D.c (fun _ => D.conj_mem_K D.c_mem_F) (mem_of_c S hc))⁻¹

variable (hc : D.CStable S.S)
theorem inv_apply (g) : inv S hc (toTorus _ _ g) = toTorus _ _ (D.cK g)⁻¹ := rfl

theorem inv_inv (g) : inv S hc (inv S hc g) = g := by
  obtain ⟨g, rfl⟩ := toTorus_surjective g
  rw [inv_apply, inv_apply, show (D.cK (D.cK g)⁻¹)⁻¹ = ⟨_, c_mul_c⟩ * g * ⟨_, c_mul_c⟩⁻¹ by ext; simp [mul_assoc], map_mul, map_mul, map_inv,
    mul_inv_cancel_comm]

theorem isHom_inv : (S.edge D.B).IsHom (S.edge D.B) (inv S hc) := by
  refine ⟨fun d hd => ?_, fun d _ => ?_⟩
  · refine (iSup₂_le fun w hw => ?_ : unitsIn (toTorus D.K.toSubgroup S.S) (pPlaces p) ≤
      (unitsIn (toTorus D.K.toSubgroup S.S) (pPlaces p)).comap (inv S hc).toMonoidHom) hd
    rintro _ ⟨g, hg, rfl⟩
    exact Subgroup.mem_iSup_of_mem (D.c • w) (Subgroup.mem_iSup_of_mem (Place.smul_mem_pPlaces.2 hw)
      ⟨(D.cK g)⁻¹, (D.c • w).I.inv_mem (Place.conj_mem_I_smul.2 hg), rfl⟩)
  · obtain ⟨g, rfl⟩ := toTorus_surjective d
    rw [inv_apply, map_inv, map_inv, inv_eq_one, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply, D.coe_conj_complexConjugation, D.B.ell_conj,
      ofAdd_eq_one, ofAdd_eq_one, smul_eq_zero_iff_eq]

def flipHom : 𝔸 D.B Λ S →+* 𝔸 D.B Λ S :=
  ((S.edge D.B).twist _ (inv_root_mem Λ S)).comp ((Edge.map (isHom_inv S hc) (.id Λ)).comp (centre Λ S))

theorem flipHom_flipHom (x) : flipHom Λ S hc (flipHom Λ S hc x) = x := by
  simp only [flipHom, RingHom.comp_apply]
  rw [twist_cancel _ _ (by simp), Lead.map_map _ _ (S.edge D.B).isHom_id (inv_inv S hc), Edge.spec_id, twist_cancel _ _ (by simp)]

variable {Λ S}
theorem centre_push (h : S.S ⊆ T.S) (f : Λ →+* Λ') [IsLocalHom f] (e : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap _ _ a) (x) :
    centre Λ' S (Fix.push D.B T S le_rfl h f x) = Fix.push D.B T S le_rfl h f (centre Λ T x) :=
  twist_map _ f _ _ (toTorus_surjective.forall.2 fun g => by rw [map_toTorus, root_apply, root_apply, e]) x
end Shear

def shear : 𝔸 D.B Λ S →+* Iwasawa (BoundaryRing D Λ) (Torus D.K.toSubgroup S.S) := (Shear.hom Λ (Shear.isHom S)).comp (Shear.centre Λ S)

def flip (hc : D.CStable S.S) : 𝔸 D.B Λ S ≃ₐ[Λ] 𝔸 D.B Λ S where
  __ := Shear.flipHom Λ S hc
  invFun := Shear.flipHom Λ S hc
  left_inv := Shear.flipHom_flipHom Λ S hc
  right_inv := Shear.flipHom_flipHom Λ S hc
  commutes' a := show Shear.flipHom Λ S hc _ = _ by
    simp only [Shear.flipHom, RingHom.comp_apply, Shear.twist_const, Shear.map_const, RingHom.id_apply]

variable {Λ S}

theorem shear_algebraMap (a : Λ) : shear Λ S (algebraMap Λ _ a) = algebraMap _ _ (algebraMap Λ (BoundaryRing D Λ) a) := by
  rw [shear, RingHom.comp_apply, Shear.twist_const, Shear.hom_algebraMap]

theorem shear_univ (g : D.GK) : shear Λ S (univ D.B Λ S g) =
    algebraMap (BoundaryRing D Λ) _ (algebraMap ℤ_[p] Λ (D.sqrtEps g) • ((edgeΓ D).univ Λ (D.toΓ g)).1) * Iwasawa.of _ (toTorus _ S.S g) := by
  refine (congrArg (Shear.hom Λ (Shear.isHom S)) (Shear.twist_univ _ (toTorus _ _ g))).trans ?_
  rw [map_mul, Shear.hom_algebraMap, Shear.hom_univ, ← mul_assoc, ← map_mul, Shear.root_apply, Algebra.smul_def, Shear.toΓ_apply]

theorem shear_meas (a : Iwasawa Λ (Torus D.K.toSubgroup S.S)) : shear Λ S (algebraMap _ _ a) =
    Iwasawa.mapCoeff _ (algebraMap _ (BoundaryRing D Λ)) (R.Divides.shear Λ (Shear.toΓ S) (Edge.twist₀ _ (Shear.root_mem Λ S) a)) := by
  rw [shear, RingHom.comp_apply, Edge.twist_algebraMap, Shear.hom_meas]; rfl

theorem aug_shear (x) : Iwasawa.aug _ _ (shear Λ S x) = Edge.map (Shear.isHom S) (.id Λ) (Shear.centre Λ S x) := Shear.aug_hom _ _

theorem shear_push (h : S.S ⊆ T.S) (f : Λ →+* Λ') [IsLocalHom f] (e : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap _ _ a) (x) :
    shear Λ' S (Fix.push D.B T S le_rfl h f x) =
      Iwasawa.push _ (Torus.map (Cl.map le_rfl h)) (Iwasawa.mapCoeff _ ((edgeΓ D).spec f) (shear Λ T x)) := by
  rw [shear, RingHom.comp_apply, Shear.centre_push h f e, shear, RingHom.comp_apply, Fix.push]
  exact Shear.hom_map (Shear.isHom T) _ f _ (toTorus_surjective.forall.2 fun g => by rw [Shear.map_toTorus, Shear.toΓ_apply, Shear.toΓ_apply]) _

theorem shear_lower (h : S.S ⊆ T.S) (x) : shear Λ S (lower D.B h x) = Iwasawa.push _ (Torus.map (Cl.map le_rfl h)) (shear Λ T x) := by
  rw [shear_push h (.id Λ) fun _ => rfl, show (edgeΓ D).spec (.id Λ) = .id _ from RingHom.ext (edgeΓ D).spec_id, Iwasawa.mapCoeff_id]

variable (hc : D.CStable S.S)

theorem flip_apply (x) : flip Λ S hc x =
    (S.edge D.B).twist _ (Shear.inv_root_mem Λ S) (Edge.map (Shear.isHom_inv S hc) (.id Λ) (Shear.centre Λ S x)) := rfl

@[simp] theorem flip_flip (x) : flip Λ S hc (flip Λ S hc x) = x := Shear.flipHom_flipHom Λ S hc x

theorem flip_univ (g : D.GK) : flip Λ S hc (univ D.B Λ S g) = algebraMap ℤ_[p] Λ (eps p g) • (univ D.B Λ S (D.cK g)⁻¹).1 := by
  change _ = _ • ((S.edge D.B).univ Λ (toTorus _ _ _)).1
  rw [flip_apply, show univ D.B Λ S g = (S.edge D.B).univ Λ (toTorus _ _ g) from rfl, Shear.twist_univ, map_mul, map_mul, Shear.map_const,
    Shear.twist_const, Shear.map_univ, Shear.twist_univ, ← mul_assoc, ← map_mul, Algebra.smul_def, Shear.inv_apply]
  congr 2
  simp [(D.sqrtEps_eq_iff (g := D.cK g) (h := g)).2 (by simp), ← D.sqrtEps_spec.1 g, sq]

theorem exists_flip_meas : ∃ f : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* Iwasawa Λ (Torus D.K.toSubgroup S.S),
    IsLocalHom f ∧ ∀ a, flip Λ S hc (algebraMap _ _ a) = algebraMap _ _ (f a) :=
  ⟨(Edge.twist₀ _ (Shear.inv_root_mem Λ S)).comp ((Iwasawa.push Λ (Shear.inv S hc)).toRingHom.comp (Edge.twist₀ _ (Shear.root_mem Λ S))),
    ⟨fun a u => by simpa using u⟩, fun a => by simp [flip_apply]⟩

theorem lower_flip (hT : D.CStable T.S) (h : S.S ⊆ T.S) (x) : lower D.B h (flip Λ T hT x) = flip Λ S hc (lower D.B h x) := by
  rw [flip_apply, flip_apply, Shear.centre_push h (.id Λ) fun _ => rfl, lower, Fix.push]
  refine (Shear.twist_map _ (.id Λ) _ (Shear.inv_root_mem Λ S) (toTorus_surjective.forall.2 fun g => ?_) _).symm.trans (congrArg _ ?_)
  · simp only [Shear.map_toTorus, MonoidHom.inv_apply, ← map_inv, Shear.root_apply, RingHom.id_apply]
  have l := Fix.isHom D.B (le_refl D.K) h
  have k : (T.edge D.B).IsHom (S.edge D.B) ((Shear.inv S hc).comp (Torus.map (Cl.map le_rfl h))) :=
    ⟨fun d m => (Shear.isHom_inv S hc).mem _ (l.mem d m), fun d m => ((Shear.isHom_inv S hc).ker _ (l.mem d m)).trans (l.ker d m)⟩
  refine (Lead.map_map _ _ k (toTorus_surjective.forall.2 fun g => ?_) _).trans (Lead.map_map _ _ k (fun _ => rfl) _).symm
  simp only [ContinuousMonoidHom.comp_toFun, Shear.inv_apply, Shear.map_toTorus]

end ArtinSoluble.L.Rep
