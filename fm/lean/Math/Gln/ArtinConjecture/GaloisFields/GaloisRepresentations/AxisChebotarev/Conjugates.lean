import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.AugmentationLimit
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InfiniteOrderQuotients
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D) {c : Coef B}

abbrev cj (x : Fin B.p) (g : AbsGaloisRat) : AbsGaloisRat := (A.t x)⁻¹ * g * A.t x

lemma conjugate_mem_gal (x : Fin B.p) {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : cj A x g ∈ Gal A.TildeCompositumField := ArtinGaloisProofs.F8E_8b.t_conj A x hg

lemma conjugate_mul₄ (x : Fin B.p) (g h : AbsGaloisRat) : cj A x (g * h) = cj A x g * cj A x h := by
  simp only [cj]; group

lemma conjugate_inv (x : Fin B.p) (g : AbsGaloisRat) : cj A x g⁻¹ = (cj A x g)⁻¹ := by
  simp only [cj]; group

lemma trace_induced_eq_sum {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : (A.InducedAxisMatrix c g).trace =
    ∑ x, algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c (cj A x g)) * ArtinSoluble.Iwasawa.of c.O (A.xi (cj A x g)) := by
  simp only [Matrix.trace, Matrix.diag, F0.InducedAxisMatrix]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (ArtinGaloisProofs.F8E_8b.mem_gal_kF_sup_M_of_mem_gal_Kt A (conjugate_mem_gal A x hg))]

lemma augmentation_trace_induced_eq_sum {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) :
    ArtinSoluble.Iwasawa.aug c.O A.Wax (A.InducedAxisMatrix c g).trace = ∑ x, A.psiIntegral c (cj A x g) := by
  rw [trace_induced_eq_sum A hg, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, ArtinSoluble.Iwasawa.aug_of, mul_one]
  exact (ArtinSoluble.Iwasawa.aug c.O A.Wax).commutes _

lemma two_ne : (2 : ZMod B.p) ≠ 0 := by
  have h7 := B.h7
  intro h
  have : ((2 : ℕ) : ZMod B.p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma cc_refl {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (hω : A.ω g = -1) (x : Fin B.p) :
    A.cc (cj A x g) = (A.ω (A.t x)⁻¹ : ZMod B.p) * (A.cc g - 2 * A.cc (A.t x)) := by
  have hg' := ArtinGaloisProofs.F8E_8b.kF_F (ArtinGaloisProofs.F8E_8b.K_kF hg)
  have hi := inv_mem (ArtinGaloisProofs.F8E_8b.t_F A x)
  have hz : A.cc (A.t x)⁻¹ + (A.ω (A.t x)⁻¹ : ZMod B.p) * A.cc (A.t x) = 0 := by
    rw [← A.cocyc _ hi _ (ArtinGaloisProofs.F8E_8b.t_F A x), inv_mul_cancel, ArtinGaloisProofs.F8E_8b.cc_one]
  simp only [cj]
  rw [mul_assoc, A.cocyc _ hi _ (mul_mem hg' (ArtinGaloisProofs.F8E_8b.t_F A x)), A.cocyc _ hg' _ (ArtinGaloisProofs.F8E_8b.t_F A x), hω]
  push_cast
  linear_combination hz

lemma aug_trace_refl {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (hω : A.ω g = -1) :
    ∃ u ∈ Gal (D.kF ⊔ A.M), ArtinSoluble.Iwasawa.aug c.O A.Wax (A.InducedAxisMatrix c g).trace = A.psiIntegral c u := by
  have hmem : ∀ x, cj A x g ∈ Gal (D.kF ⊔ A.M) ↔ 2 * A.cc (A.t x) = A.cc g := by
    intro x
    rw [ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff, cc_refl A hg hω]
    have hk : cj A x g ∈ Gal D.kF := ArtinGaloisProofs.F8E_8b.K_kF
      (mul_mem (mul_mem (inv_mem (A.cos.1 x)) hg) (A.cos.1 x))
    refine ⟨fun h => ?_, fun h => ⟨hk, by rw [h, sub_self, mul_zero]⟩⟩
    have := (mul_eq_zero.1 h.2).resolve_left (ArtinGaloisProofs.F8E_8a.ω_unit A _)
    exact (sub_eq_zero.1 this).symm
  obtain ⟨x0, hx0⟩ := (ArtinGaloisProofs.F8E_8b.cc_bij A).2 ((2 : ZMod B.p)⁻¹ * A.cc g)
  have hx0' : 2 * A.cc (A.t x0) = A.cc g := by
    simp only at hx0
    rw [hx0, ← mul_assoc, mul_inv_cancel₀ (two_ne (B := B)), one_mul]
  refine ⟨cj A x0 g, (hmem x0).2 hx0', ?_⟩
  simp only [Matrix.trace, Matrix.diag, F0.InducedAxisMatrix, map_sum]
  rw [Finset.sum_eq_single x0]
  · rw [if_pos ((hmem x0).2 hx0'), map_mul, ArtinSoluble.Iwasawa.aug_of, mul_one]
    exact (ArtinSoluble.Iwasawa.aug c.O A.Wax).commutes _
  · intro x _ hx
    rw [if_neg, map_zero]
    intro hm
    apply hx
    apply (ArtinGaloisProofs.F8E_8b.cc_bij A).1
    simp only
    have h1 := (hmem x).1 hm
    rw [← hx0'] at h1
    exact mul_left_cancel₀ (two_ne (B := B)) h1
  · intro h; exact absurd (Finset.mem_univ x0) h

lemma isUnit_psiO (hO : CoefficientRingProperties) (hc : A.ValIn c) {u : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) : IsUnit (A.psiIntegral c u) := by
  obtain ⟨_, hunit, -⟩ := p_max hO c
  rw [hunit, ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc hu]
  exact norm_one_of (A.prop u hu)

lemma psiO_mul (hc : A.ValIn c) {u v : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) (hv : v ∈ Gal (D.kF ⊔ A.M)) :
    A.psiIntegral c (u * v) = A.psiIntegral c u * A.psiIntegral c v := by
  apply Subtype.ext
  rw [Subring.coe_mul, ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc (mul_mem hu hv), ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc hu,
    ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc hv]
  exact ArtinGaloisProofs.F8E_8a.ps_mul A hu hv

lemma xi_mul {u v : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) (hv : v ∈ Gal (D.kF ⊔ A.M)) :
    A.xi (u * v) = A.xi u * A.xi v := congrArg Multiplicative.ofAdd (A.isW.hom u hu v hv)

end ArtinGaloisProofs.AugmentationLimit
