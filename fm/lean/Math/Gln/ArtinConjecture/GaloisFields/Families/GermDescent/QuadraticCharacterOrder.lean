import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.FrobeniusPowerEigenvalues
set_option autoImplicit false
open scoped Classical Pointwise
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArithmeticDescent
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN IsRep)
open ArtinGalois.Fam
open ArtinGalois.Data (IndRep Cosets)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem psiEta_one' : A.psiEta 1 = A.ψ := by
  funext g
  simp [F0.psiEta]

theorem mem_gal_M_of_mem_gal_Mt {g : AbsGaloisRat} (h : g ∈ Gal A.Mt) : g ∈ Gal A.M :=
  (A.hM g).2 ⟨((A.hMt g).1 h).1, ((A.hMt g).1 h).2.1⟩

theorem t_mem_gal_kF₂ (x : Fin B.p) : A.t x ∈ Gal D.kF :=
  IntermediateField.fixingSubgroup_le ArtinGaloisProofs.F10_two.kF_le_K_datum (A.cos.1 x)

theorem conj_mem {u : AbsGaloisRat} (hu1 : u ∈ Gal D.kF) (hu2 : u ∈ Gal A.Mt) (x : Fin B.p) :
    (A.t x)⁻¹ * u * A.t x ∈ Gal (D.kF ⊔ A.M) := by
  rw [ArtinGaloisProofs.F10_two.mem_sup]
  refine ⟨mul_mem (mul_mem (inv_mem (t_mem_gal_kF₂ A x)) hu1) (t_mem_gal_kF₂ A x), mem_gal_M_of_mem_gal_Mt A ?_⟩
  exact ArtinGaloisProofs.F10_two.conj_mem_gal_Mt₂ A hu2 (ArtinGaloisProofs.F10_two.mem_gal_F_of_mem_gal_K (A.cos.1 x))

theorem diag {u : AbsGaloisRat} (hari : A.Ari 1) (hu1 : u ∈ Gal D.kF) (hu2 : u ∈ Gal A.Mt) :
    (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) u).val =
      Matrix.diagonal fun x => (A.ψ ((A.t x)⁻¹ * u * A.t x)).val 0 0 := by
  have h := ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep_diag (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hari.1) (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A) hu1
    (conj_mem A hu1 hu2)
  rw [h, psiEta_one']

theorem unr_one {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∉ P) {ι : AbsGaloisRat} (hi : ι ∈ Ine P)
    (hF : ι ∈ Gal D.F) (x : Fin B.p) : (A.ψ ((A.t x)⁻¹ * ι * A.t x)).val 0 0 = 1 := by
  have hK : ι ∈ Gal A.TildeCompositumField := A.unr P hP ⟨hi, hF⟩
  have hg := ArtinGaloisProofs.F10_two.conj_G A hK (A.cos.1 x)
  have hI : (A.t x)⁻¹ * ι * (A.t x)⁻¹⁻¹ ∈ Ine ((A.t x)⁻¹ • P) := ArtinGaloisProofs.F10_two.conj_mem_inertia_smul₁₅ hi
  rw [inv_inv] at hI
  have hmax : ((A.t x)⁻¹ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv _ _ (A.t x)⁻¹⁻¹).surjective
  have hp' : (B.p : Zb) ∉ (A.t x)⁻¹ • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have : (A.t x)⁻¹⁻¹ • (B.p : Zb) = B.p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb (A.t x)⁻¹⁻¹) B.p
    rw [this]; exact hp
  rw [A.unrψ _ hmax hp' _ ⟨hI, hg⟩]
  simp


theorem reindex {kk kM : Fld} {s : Fin B.p → AbsGaloisRat} (hs : Cosets kk kM s) (hψ : IsRep kM A.ψ)
    (hkk : Gal D.K ≤ Gal kk) (hkM : Gal (D.kF ⊔ A.M) ≤ Gal kM) (hKM : Gal D.K ⊓ Gal kM ≤ Gal (D.K ⊔ A.M))
    {v : AbsGaloisRat} (hv1 : v ∈ Gal D.kF) (hv2 : v ∈ Gal A.Mt) :
    Finset.univ.val.map (fun x => (A.ψ ((A.t x)⁻¹ * v * A.t x)).val 0 0) =
      Finset.univ.val.map (fun a => (A.ψ ((s a)⁻¹ * v * s a)).val 0 0) := by
  have hex : ∀ x, ∃ a, (s a)⁻¹ * A.t x ∈ Gal kM := fun x => hs.2.2 _ (hkk (A.cos.1 x))
  choose σ hσ using hex
  have inj : Function.Injective σ := by
    intro x y hxy
    apply A.cos.2.1 x y
    have h1 := hσ x
    have h2 := hσ y
    rw [hxy] at h1
    have e : (A.t x)⁻¹ * A.t y = ((s (σ y))⁻¹ * A.t x)⁻¹ * ((s (σ y))⁻¹ * A.t y) := by group
    have hm1 : (A.t x)⁻¹ * A.t y ∈ Gal D.K := mul_mem (inv_mem (A.cos.1 x)) (A.cos.1 y)
    have hm2 : (A.t x)⁻¹ * A.t y ∈ Gal kM := by rw [e]; exact mul_mem (inv_mem h1) h2
    exact hKM (Subgroup.mem_inf.2 ⟨hm1, hm2⟩)
  have bij : Function.Bijective σ := Finite.injective_iff_bijective.1 inj
  have key : ∀ x, (A.ψ ((A.t x)⁻¹ * v * A.t x)).val 0 0 = (A.ψ ((s (σ x))⁻¹ * v * s (σ x))).val 0 0 := by
    intro x
    have hm := hσ x
    have hy : (A.t x)⁻¹ * v * A.t x ∈ Gal kM := hkM (conj_mem A hv1 hv2 x)
    have e : (s (σ x))⁻¹ * v * s (σ x) =
        ((s (σ x))⁻¹ * A.t x) * ((A.t x)⁻¹ * v * A.t x) * ((s (σ x))⁻¹ * A.t x)⁻¹ := by group
    rw [e, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ (mul_mem hm hy) (inv_mem hm), ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ hm hy]
    have h1 : (A.ψ ((s (σ x))⁻¹ * A.t x)).val 0 0 * (A.ψ ((s (σ x))⁻¹ * A.t x)⁻¹).val 0 0 = 1 := by
      rw [← ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ hm (inv_mem hm), mul_inv_cancel, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_one hψ]
    linear_combination -(A.ψ ((A.t x)⁻¹ * v * A.t x)).val 0 0 * h1
  rw [show (fun x => (A.ψ ((A.t x)⁻¹ * v * A.t x)).val 0 0) =
    (fun a => (A.ψ ((s a)⁻¹ * v * s a)).val 0 0) ∘ (Equiv.ofBijective σ bij) from funext key,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem omega_pow {g : AbsGaloisRat} (hg : g ∈ Gal D.F) (n : ℕ) : A.ω (g ^ n) = A.ω g ^ n := by
  induction n with
  | zero => simpa using ArtinGaloisProofs.F10_two.omega_one A
  | succ n ih => rw [pow_succ, A.ωmul _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem omega_div {g : AbsGaloisRat} (hg : g ∈ Gal D.F) {f : ℕ} (h : A.ω (g ^ f) = 1) :
    ∃ k, f = (if A.ω g = 1 then 1 else 2) * k := by
  split_ifs with h1
  · exact ⟨f, (one_mul f).symm⟩
  · have hm : A.ω g = -1 := (A.ωpm g).resolve_left h1
    rw [omega_pow A hg, hm] at h
    obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).1 h
    exact ⟨k, by omega⟩

end ArtinGaloisProofs.ArithmeticDescent
