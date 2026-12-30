import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.HeckeSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearMaps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.SplittingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.CentralTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
noncomputable section
namespace ArtinSoluble.L.Rep
open Polynomial
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] (S : Lev D.K) {T : Lev D.K}

theorem Shear.isHom_cl : (Fam.edge D.B D.K S.S).IsHom (edgeΓ D) (D.clToΓ S.level.pPlaces_subset) :=
  Lead.isHom_of D.B (le_refl D.K) (π' := D.toT (⊥ : LagrangianBundles.Lev D).S) _ fun _ _ _ _ => rfl

variable (Λ) in
abbrev shearCl : (Fam.edge D.B D.K S.S).𝔸 Λ →+* Iwasawa (BoundaryRing D Λ) (Cl D.K.toSubgroup S.S) := Shear.hom Λ (Shear.isHom_cl S)

variable {S} in
theorem shearCl_down (h : S.S ⊆ T.S) (x) : shearCl Λ S (Fam.down D.B le_rfl h (.id Λ) x) = System.lower _ _ h (shearCl Λ T x) :=
  Shear.hom_push (Shear.isHom_cl T) _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [Fix.map_toCl, D.clToΓ_toCl, D.clToΓ_toCl]) x

theorem shearCl_aeval (P : Λ[X]) (g) : shearCl Λ S (P.aeval ((Fam.edge D.B D.K S.S).univ Λ (toCl _ _ g)).1) =
    ((P.map (algebraMap _ (BoundaryRing D Λ))).comp (C ((edgeΓ D).univ Λ (D.toΓ g)).1 * X)).aeval (Iwasawa.of (BoundaryRing D Λ) (toCl _ S.S g)) := by
  rw [map_aeval_eq_aeval_map (φ := algebraMap _ (BoundaryRing D Λ)) (RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Shear.hom_algebraMap]), Shear.hom_univ, aeval_comp, map_mul, aeval_C, aeval_X, D.clToΓ_toCl]

theorem Shear.frob_eq {w : Place p} (n : w ∉ pPlaces p) {φ ψ : D.GK} {g} (hg : g ∈ D.K) (h : w.IsFrob D.K φ) (k : (g • w).IsFrob D.K ψ) :
    toCl _ (pPlaces p) ψ = toCl _ _ φ := by
  have : toCl _ (pPlaces p) ((⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹)⁻¹ * ψ) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 (g • w) (mt Place.smul_mem_pPlaces.1 n) ((h.smul hg).isFrob_iff.1 k).1)
  simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one] at this
  exact this.symm

variable [Algebra ℤ_[p] Λ]

theorem Shear.centre_ofCl (x) : Shear.centre Λ S (Edge.map (Fix.isHom_ofCl D.B S) (.id Λ) x) =
    Edge.map (Fix.isHom_ofCl D.B S) (.id Λ) (Fam.CentralTwist.centre D Λ le_rfl S.S x) := by
  rw [Fam.CentralTwist.centre]
  exact Shear.twist_map _ _ _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [Torus.ofCl_toCl, Shear.root_apply, Fam.CentralTwist.half_toCl]; rfl) x

namespace Whole
variable (θ : Whole D Λ)

open Classical in
def sheared : System D.K.toSubgroup (BoundaryRing D Λ) where
  meas T := if h : IsLevel D.K.toSubgroup T then (fun S : Lev D.K => shearCl Λ S (Fam.CentralTwist.centre D Λ le_rfl S.S (θ.Θ S))) ⟨T, h⟩ else 0
  H w := ((D.eulerPoly θ.b (D.someFrob D.K le_rfl w) (θ.H w)).map (algebraMap _ _)).comp
    (C ((edgeΓ D).univ Λ (D.toΓ (D.someFrob D.K le_rfl w))).1 * X)

theorem sheared_meas : θ.sheared.meas S.S = shearCl Λ S (Fam.CentralTwist.centre D Λ le_rfl S.S (θ.Θ S)) := dif_pos S.level

theorem sheared_H_smul {w : Place p} (n : w ∉ D.pR) {φ : D.GK} {g} (hg : g ∈ D.K) (h : w.IsFrob D.K φ) :
    θ.sheared.H (g • w) = ((D.eulerPoly θ.b φ (θ.H w)).map (algebraMap _ _)).comp (C ((edgeΓ D).univ Λ (D.toΓ φ)).1 * X) := by
  have k := D.isFrob_someFrob D.K le_rfl (g • w)
  have e := Shear.frob_eq (n ∘ .inl) hg h k
  have e₁ := congrArg (D.clToΓ subset_rfl) e
  have e₂ := congrArg (fun x => (Shear.root Λ (D := D) ⟨_, isLevel_pPlaces _⟩ (Torus.ofCl _ _ x)).1) e
  rw [D.clToΓ_toCl, D.clToΓ_toCl] at e₁
  simp only [sheared, R.Setting.eulerPoly]
  rw [e₁, ((Shear.root_apply ..).symm.trans e₂).trans (Shear.root_apply ..), Lead.branch_frob Λ θ.b hg h k, θ.H_smul w n g hg]

theorem sheared_H {w : Place p} (n : w ∉ D.pR) {φ : D.GK} (h : w.IsFrob D.K φ) :
    θ.sheared.H w = ((D.eulerPoly θ.b φ (θ.H w)).map (algebraMap _ _)).comp (C ((edgeΓ D).univ Λ (D.toΓ φ)).1 * X) := by
  rw [← θ.sheared_H_smul n (one_mem _) h, one_smul]

theorem sheared_normRel : θ.sheared.NormRel D.pR := by
  refine ⟨D.isGoodModulus_basePlaces.toIsLevel, fun w n g hg => θ.sheared_H_smul n hg (D.isFrob_someFrob D.K le_rfl w), ?_⟩
  suffices key : ∀ (S T : Lev D.K) (h : S.S ⊆ T.S), D.pR ⊆ S.S → ∀ w ∉ S.S, T.S = S.S ∪ w.prime D.K → ∀ φ : D.GK, w.IsFrob D.K φ →
      System.lower _ _ h (θ.sheared.meas T.S) = θ.sheared.euler S.S w φ * θ.sheared.meas S.S from
    fun T hT k w n φ hφ => key ⟨T, hT⟩ ⟨_, hT.union (w.isPrimeSet_prime _)⟩ _ k w n rfl ⟨φ, hφ.1⟩ hφ
  intro S T h k w n e φ hφ
  rw [sheared_meas, sheared_meas, ← shearCl_down, Fam.CentralTwist.down_centre le_rfl, θ.norm S T h k w n e φ hφ, map_mul, map_mul, Fam.CentralTwist.centre,
    Shear.twist_aeval, shearCl_aeval, System.euler, cl_coe, θ.sheared_H (fun m => n (k m)) hφ, Fam.CentralTwist.half_toCl, comp_assoc, mul_comp, C_comp, X_comp,
    ← mul_assoc, ← C_mul, mul_comm (D.branch Λ θ.b φ).1, R.Setting.eulerPoly]

theorem isSys {X : ArtinSoluble.R.Slice D.toR} [CA.IsCNL X.Λ] (θ : Whole D X.Λ) (e : ∀ w ∉ D.pR, θ.H w = X.H w) : IsSys X θ.b θ.sheared :=
  ⟨θ.sheared_normRel, fun w n d φ hφ => by
    rw [θ.sheared_H n hφ, D.eulerPoly_deep (d.2 ⟨hφ.mem_D, hφ.1⟩), e w n, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, D.map_branch,
      comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]⟩

end Whole
end ArtinSoluble.L.Rep
