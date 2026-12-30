import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.TwistAutomorphism
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.CharacterExistence
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist ArtinGaloisProofs.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb Ine)

namespace ArtinGaloisProofs.HeckeAlgebraTwist
lemma good {B : Base} (D1 : Datum B) (c : Coef B) (K2 : Fld) (m : ℕ)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal D1.K, g.1 ∈ Ine P → g.1 ∈ Gal K2)
    (hroot : ∀ z : Ql B.p, z ^ m = 1 → z ∈ Oof B c.Ep)
    (θ : Gal D1.K →* ℂˣ) (htr : ∀ g : Gal D1.K, g.1 ∈ Gal K2 → θ g = 1) (hpow : ∀ g, θ g ^ m = 1) :
    IsTh θ (HeckeAlgebraTwist₂ D1 c (zeta D1 c θ)) := by
  refine isTh_Th θ (fun w P P' f f' hP hP' hf hf' => character_frobenius_eq_of_unramified θ (fun P hP g hg => htr g (hI P hP g hg)) hP hP' hf hf')
    (fun g => ⟨hroot _ ?_, hroot _ ?_⟩)
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, hpow, inv_one, Units.val_one, map_one]
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
end ArtinGaloisProofs.HeckeAlgebraTwist

theorem ArtinGalois.Fam.HeckeAlgebraTwist.n_join_holds : ArtinGalois.Fam.HeckeAlgebraTwist.N_join := by
  unfold ArtinGalois.Fam.HeckeAlgebraTwist.N_join
  intro hTw hPt
  unfold ArtinGalois.Fam.DescentMinimalPrime.PTwist
  intro _ hUp hIns hO hS hTow hT h104d h104f h0 hone hlim hLS hSP B D c A φ0 hSeed K1 K2 _ _ h1 h12 h2 l hl hcyc
    hsol φ1 φ2 hd1 hd2 hbc hcoef hroot L hL τ τT hτ 𝔊2 hcan T2 x2 hT2 hGam H C hC0 z χ0 hχ0 hov hocc hcl hz
  obtain ⟨η, hopen, hker, hpow⟩ := etaEx K1 K2 D.K l h12 h2 hl hcyc
  obtain ⟨k, hk⟩ := hPt hUp hIns hO hS hTow hT h104d h104f h0 hone hlim hLS hSP B D c A φ0 hSeed K1 K2 h1 h12 h2 l hl
    hcyc hsol φ1 φ2 hd1 hd2 hbc hcoef hroot L hL τ τT hτ 𝔊2 hcan T2 x2 hT2 hGam H C hC0 z χ0 hχ0 hov hocc hcl hz
    η hopen hker hpow
  have hI : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal K1, g.1 ∈ Ine P → g.1 ∈ Gal K2 := by
    intro P hP g hg
    have hF : g.1 ∈ Gal D.F :=
      IntermediateField.fixingSubgroup_antitone ((le_sup_right : D.F ≤ B.E ⊔ D.F).trans h1) g.2
    have hu := A.unr P hP ⟨hg, hF⟩
    exact IntermediateField.fixingSubgroup_antitone (h2.trans le_sup_left) hu
  let m := (Gal D.K).relIndex (Gal K1)
  have htrk : ∀ g : Gal K1, g.1 ∈ Gal K2 → (η ^ k) g = 1 := by
    intro g hg; rw [MonoidHom.pow_apply, (hker g).2 hg, one_pow]
  have hpowk : ∀ g, (η ^ k) g ^ m = 1 := by
    intro g; rw [MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have htrk' : ∀ g : Gal K1, g.1 ∈ Gal K2 → (η ^ k)⁻¹ g = 1 := by
    intro g hg; rw [MonoidHom.inv_apply, htrk g hg, inv_one]
  have hpowk' : ∀ g, (η ^ k)⁻¹ g ^ m = 1 := by
    intro g; rw [MonoidHom.inv_apply, inv_pow, hpowk, inv_one]
  have hopk : IsOpen (((η ^ k).ker : Subgroup (Gal K1)) : Set (Gal K1)) := by
    refine Subgroup.isOpen_mono (fun g hg => ?_) hopen
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.pow_apply, hg, one_pow]
  have hopk' : IsOpen (((η ^ k)⁻¹.ker : Subgroup (Gal K1)) : Set (Gal K1)) := by
    refine Subgroup.isOpen_mono (fun g hg => ?_) hopk
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.inv_apply, hg, inv_one]
  have hΘ := good (D.sub K1 h1 (h12.trans h2)) c K2 m hI hroot (η ^ k) htrk hpowk
  have hΘ' := good (D.sub K1 h1 (h12.trans h2)) c K2 m hI hroot (η ^ k)⁻¹ htrk' hpowk'
  have tw := hTw hUp hIns hO hS hTow hT h104d h104f h0 hone hlim hLS hSP B D c A φ0 hSeed K1 K2 h1 h12 h2 l hl
    hcyc hsol φ1 φ2 hd1 hd2 hbc hcoef hroot L hL τ τT hτ 𝔊2 hcan T2 x2 hT2 hGam
  refine ⟨HeckeAlgebraTwist₂ _ c (zeta _ c (η ^ k)), HeckeAlgebraTwist₂ _ c (inverseUnitFamily _ c (zeta _ c (η ^ k))), fun t => Th_inv _ c _ t,
    fun t => Th_inv' _ c _ t, heckeAlgebraTwist_comp_levelwiseAlgebraMap _ c _, fun y hy => ⟨(tw (η ^ k) hopk htrk hpowk _ hΘ y hy).1, ?_,
    (tw (η ^ k) hopk htrk hpowk _ hΘ y hy).2⟩, hk _ hΘ⟩
  rw [zeta_inv]
  exact (tw (η ^ k)⁻¹ hopk' htrk' hpowk' _ hΘ' y hy).1
