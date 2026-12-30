import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_one
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem map_Eof_eq_of_map_eq_prod (hEp : ExistsEisensteinPolynomial) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) (H : R[X]) (n : ℕ)
    (α : Fin n → S) (h : H.map x = ∏ i, (1 - C (α i) * X)) : x (Eof n H) = ProperSubsetEulerProduct α := by
  have hs := Classical.epsilon_spec (hEp n)
  rw [← hs S α, ← h]
  have := congrArg (fun ψ => ψ (Classical.epsilon (IsEisensteinPolynomial n)))
    (MvPolynomial.comp_aeval (R := ℤ) (fun i => H.coeff i) x.toIntAlgHom)
  simpa [Eof, coeff_map] using this

theorem nonabelian_system_of_limit_ne_zero (hEp : ExistsEisensteinPolynomial) {B : Base} {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (x : 𝓕.TT →+* Ql B.p) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : NullSeq w)
    (e : 𝓕.TT) (hT : Tendsto (fun m => x (Eof D.N (𝓕.FamilyHeckePolynomial fun _ => w m))) NatHyperfilter₂ (𝓝 (x e))) (hxe : x e ≠ 0) :
    NonAbS D.N (fun v => (𝓕.FamilyHeckePolynomial fun _ => v).map x) := by
  choose α hα using fun m => ArtinGaloisProofs.FamilyInductionBase.limitHeckePolynomial_exists_eq_prod (c := c) 𝓕.πT x (fun _ => w m)
  refine ⟨w, α, hw, Filter.Eventually.of_forall fun m => hα m, fun h0 => hxe ?_⟩
  have h1 : Tendsto (fun m => ProperSubsetEulerProduct (α m)) NatHyperfilter₂ (𝓝 (x e)) :=
    hT.congr fun m => map_Eof_eq_of_map_eq_prod hEp x _ _ (α m) (hα m)
  have h2 : Tendsto (fun m => ProperSubsetEulerProduct (α m)) NatHyperfilter₂ (𝓝 0) :=
    h0.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact tendsto_nhds_unique h1 h2

theorem join (hanc : ArtinGalois.Fam.F12_one.FiniteOrderPointIsAnchor) (het : ArtinGalois.Fam.F12_one.P_et) (hcont : ArtinGalois.Fam.F12_one.P_cont)
    (hlim : ArtinGalois.Fam.F12_one.P_lim) (hsel : ArtinGalois.Fam.F12_one.NonvanishingAtFiniteOrderPoint) : N_F12_1a := by
  unfold N_F12_1a
  intro _ hUp hO hS hDn hFk hEp h8b h0
  unfold ComponentAnchorEtale ForallCyclicExtensionSetting
  intro B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hOm hbc hspl Q _ hQ hQP
  obtain ⟨w, e, hw, he, hlimE⟩ :=
    hlim hUp hO hS hFk hEp h8b h0 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hOm hbc hspl
  obtain ⟨χ, x, hμ, hδ, hev, hQx, hxe⟩ :=
    hsel hUp hO hS hDn hFk h0 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hOm hbc hspl Q hQ hQP e he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal 𝓕'.TT
  have hT := hcont hUp hO hS hFk B D' c 𝔊' φ0' 𝓕' χ x hμ hδ hev M hM _ e (hlimE M hM)
  have hna := nonabelian_system_of_limit_ne_zero hEp 𝓕' x w hw e hT hxe
  obtain ⟨φ, hA, hAp⟩ := hanc hUp hFk B D' c 𝔊' φ0' 𝓕' χ x hμ hδ hev hna
  exact ⟨⟨χ, x, φ, hA, hAp, hQx⟩, het hUp hFk B D' c 𝔊' φ0' 𝓕' Q χ x _ hAp hQx⟩
end ArtinGaloisProofs.F12_one
