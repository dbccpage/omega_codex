import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.QuadraticCharacterOrder
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
open scoped Classical Pointwise
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArithmeticDescent
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN IsRep)
open ArtinGalois.Fam
open ArtinGalois.Data (IndRep Cosets)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mem_gal_F_of_mid {K : Fld} (hK : A.Mid K) {g : AbsGaloisRat} (hg : g ∈ Gal K) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_le (le_sup_right.trans hK.1.1) hg

theorem hp_fn (a : Multiset ℂ) (z : Fin B.p → ℂ) (hz : Finset.univ.val.map z = a) (e : ℕ) :
    hp B (a.map (· ^ e)) = ∏ i, (1 - C (B.iC.symm (z i) ^ e) * X) := by
  rw [← hz, ArtinGalois.Fam.hp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, map_pow]
  rfl

theorem refl_hp (a : Multiset ℂ) (z : Fin B.p → ℂ) (hz : Finset.univ.val.map z = a) :
    reflect B.p (hp B a) = ∏ i, (X - C (B.iC.symm (z i))) := by
  have h1 : hp B a = ArtinGaloisProofs.CharpolyRevPullback.pr (Finset.univ.val.map fun i => B.iC.symm (z i)) := by
    have := hp_fn a z hz 1
    simp only [pow_one, Multiset.map_id'] at this
    rw [this, prod_one_sub_C_mul_X_eq_pr]
  have h2 := (ArtinGaloisProofs.CharpolyRevPullback.natDegree_le_and_reflect_eq_prod_X_sub_C (Finset.univ.val.map fun i => B.iC.symm (z i))).2
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h2
  rw [h1, h2, Multiset.map_map]
  rfl

theorem core (hd : DescentsExistUnique) (hari : A.Ari 1) {K1 : Fld} [NumberField K1] (hmid : A.Mid K1)
    {L : Fld} (hL : A.Mt ≤ L) (hKL : K1 ≤ L)
    {kk kM : Fld} {s : Fin B.p → AbsGaloisRat} (hs : Cosets kk kM s) (hψ : IsRep kM A.ψ)
    (hkk : Gal D.K ≤ Gal kk) (hkM : Gal (D.kF ⊔ A.M) ≤ Gal kM) (hKM : Gal D.K ⊓ Gal kM ≤ Gal (D.K ⊔ A.M))
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (hφ1 : A.IsDesc K1 φ1) (P : Ideal Zb) (f : ℕ) (w : RamanujanSelberg.Pl K1) (a : Multiset ℂ)
    (hP : P.IsMaximal) (hpP : (B.p : Zb) ∉ P) (hw : w.asIdeal = P.under (NumberField.RingOfIntegers K1))
    (hq : qN L P = qN K1 P ^ f) (φ : AbsGaloisRat) (hφ : IsFrob L P φ) (hsat : SatAt w φ1 a) :
    ArtinGalois.BImp.IsRootPowerPolynomial f (reflect D.N (hp B a))
      (Finset.univ.val.map fun a => X - C ((A.ψ ((s a)⁻¹ * φ⁻¹ * s a)).val 0 0 : Ql B.p)).prod := by
  obtain ⟨f', hf'⟩ : ∃ f', IsFrob K1 P f' := ArtinGaloisProofs.DescentsExistUnique.ex_frob (K := K1) (w := w) ⟨hP, hw.symm⟩
  have hpw : (B.p : NumberField.RingOfIntegers K1) ∉ w.asIdeal := by
    rw [hw, Ideal.under, Ideal.mem_comap, map_natCast]; exact hpP
  have h4 := (hd B D A 1 hari K1 hmid).2.2.2 φ1 w P f' a hφ1 hpw ⟨hP, hw.symm⟩ hf' hsat
  obtain ⟨ψ', -, -, hsa⟩ := hsat
  obtain ⟨z, hz⟩ := ex_fn a hsa.1
  have hf'F : f' ∈ Gal D.F := mem_gal_F_of_mid A hmid hf'.1
  have hf'kF : f' ∈ Gal D.kF := IntermediateField.fixingSubgroup_le hmid.1.1 hf'.1
  have hφK : φ ∈ Gal K1 := IntermediateField.fixingSubgroup_le hKL hφ.1
  have hφF : φ ∈ Gal D.F := mem_gal_F_of_mid A hmid hφK
  have hφkF : φ ∈ Gal D.kF := IntermediateField.fixingSubgroup_le hmid.1.1 hφK
  have hφMt : φ ∈ Gal A.Mt := IntermediateField.fixingSubgroup_le hL hφ.1
  have hι : f' ^ f * φ⁻¹ ∈ Ine P := iota_mem hf' hφ hq
  have hιF : f' ^ f * φ⁻¹ ∈ Gal D.F := mul_mem (pow_mem hf'F f) (inv_mem hφF)
  have hιKt : f' ^ f * φ⁻¹ ∈ Gal A.TildeCompositumField := A.unr P hP ⟨hι, hιF⟩
  have hιMt : f' ^ f * φ⁻¹ ∈ Gal A.Mt := ((ArtinGaloisProofs.F10_two.mem_gal_Kt_iff A).1 hιKt).2
  have hιkF : f' ^ f * φ⁻¹ ∈ Gal D.kF :=
    IntermediateField.fixingSubgroup_le ArtinGaloisProofs.F10_two.kF_le_K_datum ((ArtinGaloisProofs.F10_two.mem_gal_Kt_iff A).1 hιKt).1
  have hu : f'⁻¹ ^ f = φ⁻¹ * (f' ^ f * φ⁻¹)⁻¹ := by rw [inv_pow]; group
  have hu1 : f'⁻¹ ^ f ∈ Gal D.kF := pow_mem (inv_mem hf'kF) f
  have hu2 : f'⁻¹ ^ f ∈ Gal A.Mt := by rw [hu]; exact mul_mem (inv_mem hφMt) (inv_mem hιMt)
  have hωf : A.ω (f' ^ f) = 1 := by
    have e : f' ^ f = (f' ^ f * φ⁻¹) * φ := by group
    rw [e, A.ωmul _ hιF _ hφF, ((A.hMt _).1 hιMt).2.2, ((A.hMt _).1 hφMt).2.2, mul_one]
  obtain ⟨k, hk⟩ := omega_div A hf'F hωf
  have hT : ((IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) f'⁻¹).val ^ (if A.ω f' = 1 then 1 else 2)).charpolyRev =
      ∏ i, (1 - C (B.iC.symm (z i) ^ (if A.ω f' = 1 then 1 else 2)) * X) := by
    rw [← ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hari (inv_mem hf'kF), ← hp_fn a z hz, h4.2, F0.Pol]
  have hTd : (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) f'⁻¹).val ^ ((if A.ω f' = 1 then 1 else 2) * k) =
      Matrix.diagonal fun x => (A.ψ ((A.t x)⁻¹ * f'⁻¹ ^ f * A.t x)).val 0 0 := by
    rw [← hk, ← ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hari (inv_mem hf'kF) f]
    exact diag A hari hu1 hu2
  have hE := eig _ (fun i => B.iC.symm (z i)) _ _ k hT hTd
  refine ⟨B.p, Matrix.diagonal fun i => B.iC.symm (z i), ?_, ?_⟩
  · rw [Matrix.charpoly_diagonal, refl_hp a z hz]
  · rw [hk, hE]
    have hv1 : φ⁻¹ ∈ Gal D.kF := inv_mem hφkF
    have hv2 : φ⁻¹ ∈ Gal A.Mt := inv_mem hφMt
    have hval : ∀ x, (A.ψ ((A.t x)⁻¹ * f'⁻¹ ^ f * A.t x)).val 0 0 = (A.ψ ((A.t x)⁻¹ * φ⁻¹ * A.t x)).val 0 0 := by
      intro x
      have e : (A.t x)⁻¹ * f'⁻¹ ^ f * A.t x =
          ((A.t x)⁻¹ * φ⁻¹ * A.t x) * ((A.t x)⁻¹ * (f' ^ f * φ⁻¹)⁻¹ * A.t x) := by rw [hu]; group
      rw [e, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul A.rep (conj_mem A hv1 hv2 x) (conj_mem A (inv_mem hιkF) (inv_mem hιMt) x),
        unr_one A hP hpP (inv_mem hι) (inv_mem hιF) x, mul_one]
    have r := reindex A hs hψ hkk hkM hKM hv1 hv2
    have e1 : ∏ x, (X - C ((A.ψ ((A.t x)⁻¹ * f'⁻¹ ^ f * A.t x)).val 0 0)) =
        ((Finset.univ.val.map fun x => (A.ψ ((A.t x)⁻¹ * φ⁻¹ * A.t x)).val 0 0).map fun c => X - C c).prod := by
      rw [Multiset.map_map]
      simp only [Function.comp_def, hval]
      rfl
    rw [e1, r, Multiset.map_map]
    rfl

end ArtinGaloisProofs.ArithmeticDescent
