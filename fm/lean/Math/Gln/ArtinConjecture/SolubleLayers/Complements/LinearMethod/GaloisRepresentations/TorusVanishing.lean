import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ClassGroupLaws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Rep.Whole
open Polynomial
open Fix (Lev 𝔸)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

section Tower
variable {Λ₀ : Type} [CommRing Λ₀] [CA.IsCNL Λ₀] [PComplete p Λ₀] [Fam.IsIso D.B] {V : Fam.Values D.B D.basic} (hV : V.Laws)
  (θ : Whole D Λ) (𝒯 : Fam.Tower D Λ₀) (f : Λ₀ →+* Λ) [IsLocalHom f] {t : Bool}
  (e : ∀ S : Lev D.K, D.pR ⊆ S.S → θ.Θ S = Edge.spec _ f (𝒯.Θ (Z.reached_K _) V θ.b S.S t))
include hV e

theorem vanishes {w} (hw : w ∈ D.R) {τ φ : D.GK} (hq : Marked.IsOver ⟨w, τ, φ⟩ D.K) {δ P} (h : (𝒯.fam _ (Z.reached_K _)).EulerDvd w τ φ δ P)
    {n : ℕ} (hδ : δ ^ p ^ n = 1) (h0 : P.coeff 0 = 1) : θ.sys.Vanishes τ φ (f δ) (P.map f) := fun S hS tame => by
  have k := (𝒯.hasΘ (Z.reached_K _) hV θ.b (Fix.pR_subset_of_isGoodModulus₂ hS)).mem_span hV ⟨hq, D.R_deep w hw⟩ h (hS.R_subset hw)
    (by
      rw [show ![cl D.K S.S τ, cl D.K S.S φ] = cl D.K S.S ∘ ![τ.1, φ.1] by ext i; fin_cases i <;> rfl]
      exact fun i => (tame i).imp fun _ => And.right)
    (fun x _ => ⟨n, by rw [← map_pow, hδ, map_one]⟩) h0 (fun w hw _ k => Fam.br_unramifiedOutside D θ.b _ w hw _ k) (fun x _ => point_branch x θ.b φ) t
  rw [Fam.eul, ← aeval_algebraMap_apply, ← Edge.coe_univ] at k
  have := map_span (Fix.isHom_ofCl D.B S) (.id Λ) (map_span (Fam.edge D.B D.K S.S).isHom_id f k)
  rw [Polynomial.map_id, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, D.map_branch f, cl_coe, cl_coe, RingHom.id_apply] at this
  rw [sys_Θ, e S (Fix.pR_subset_of_isGoodModulus₂ hS)]
  exact this

theorem flip_of_tower [Algebra ℤ_[p] Λ₀] [Algebra ℤ_[p] Λ] (prim : Fam.Prim D V (𝒯.forms (Z.reached_K _))) (h₀ : D.c ∉ D.B.E₀)
    (deg : ∀ w ∉ D.pR, ((𝒯.fam _ (Z.reached_K _)).H w).natDegree ≤ p)
    (H_c : let H := (𝒯.fam _ (Z.reached_K _)).H; ∀ w ∉ D.pR, (H w).reflect p = .C ((H w).coeff p) * H (D.c • w))
    {S : Lev D.K} (hS : D.IsGoodModulus S.S) (hc : D.CStable S.S) : Associated (flip Λ S hc (θ.sys.Θ S)) (θ.sys.Θ S) := by
  refine θ.flip_sys hc ?_
  obtain ⟨u, v, k⟩ := 𝒯.flip hV θ.b prim (fun _ => D.conj_mem_K D.c_mem_F) (Shear.mem_of_c S hc) (Fix.pR_subset_of_isGoodModulus₂ hS) hS.deep _
    (Fam.CentralTwist.half_mem D Λ₀ le_rfl S.S) (Fam.CentralTwist.half_toCl D Λ₀ le_rfl S.S) t h₀ deg H_c
  rw [e S (Fix.pR_subset_of_isGoodModulus₂ hS), Fam.CentralTwist.centre, Shear.twist_map _ f (Fam.CentralTwist.half_mem D Λ₀ le_rfl S.S), ← Edge.spec_map, k]
  · exact (associated_unit_mul_left _ _ ((u.isUnit.map _).mul (v.isUnit.map _))).map _
  · exact (toCl_surjective _ _).forall.2 fun g =>
      RingHom.congr_fun (padicHom_unique (PComplete.mem_maximalIdeal p Λ) (algebraMap _ _) (f.comp (algebraMap ℤ_[p] Λ₀))) (D.sqrtEps g)
end Tower

end ArtinSoluble.L.Rep.Whole
