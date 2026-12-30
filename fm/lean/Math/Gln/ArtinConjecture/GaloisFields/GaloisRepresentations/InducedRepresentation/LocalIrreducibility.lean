import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.InducingCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_le gal_sup mem_gal_sqrtField_iff₃ apply_sqrt_eq_or_eq_neg₂ trans_F same_smul val_indRep_diag one_ext conj_mem_gal_sqrtField)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem sq_mem_gal_sqrtField (a : ℚ) (g : AbsGaloisRat) : g ^ 2 ∈ Gal (sqrtF a) := by
  refine mem_gal_sqrtField_iff₃.2 ?_
  rw [pow_two, AlgEquiv.mul_apply]
  rcases apply_sqrt_eq_or_eq_neg₂ a g with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

theorem sq_k (g : AbsGaloisRat) : g ^ 2 ∈ Gal d2.k := by
  unfold I2.k I2.E
  exact gal_sup.2 ⟨gal_sup.2 ⟨sq_mem_gal_sqrtField _ g, sq_mem_gal_sqrtField _ g⟩, sq_mem_gal_sqrtField _ g⟩

theorem conj_k' {g : AbsGaloisRat} (hg : g ∈ Gal d2.k') (c : AbsGaloisRat) : c⁻¹ * g * c ∈ Gal d2.k' := by
  unfold I2.k' at hg ⊢
  rw [gal_sup] at hg ⊢
  exact ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.conj_k hg.1, conj_mem_gal_sqrtField c hg.2⟩

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (s : AbsGaloisRat) : (s • P).IsMaximal := by
  haveI := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

namespace InducingCharacterPair
variable {S : InductionData p d2} {d3 : I3 p d1 d2} {w : (Qb →+* Ql p) → ℤ} (X : InducingCharacterPair S d3 w)

theorem irr_at (d3' : I3 p d1 d2) {P : Ideal Zb} (hP : P.IsMaximal) (hB : ∃ P₀ ∈ S.B, LieOverSamePlace d2.kp P P₀) :
    AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k P) (IndRep S.s S.InducingField X.ψ₀) ∧
      ((IndRep S.s S.InducingField X.ψ₀) '' ((Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat) : Set AbsGaloisRat)).Finite := by
  obtain ⟨P₀, hP₀, hsame⟩ := hB
  have ram := S.dih.ram P₀ hP₀
  haveI := ram.1
  haveI := hP
  obtain ⟨y, hy, e⟩ := trans_F d2.kp P₀ P hsame.symm
  have hp : (p : Zb) ∉ P := fun h => notSame h ram.2.1 hsame
  have decP : ∀ g ∈ DecompositionGroupAt P, g ∈ Gal d2.kp → g ∈ Gal d2.k' := fun g hd hk => by
    have h1 : y⁻¹ * g * y ∈ DecompositionGroupAt P₀ := by
      have := dec_conj y hd; rwa [e, inv_smul_smul] at this
    have h2 : y⁻¹ * g * y ∈ Gal d2.k' := gal_le le_sup_left (ram.2.2.1 ⟨h1, (Gal d2.kp).mul_mem
      ((Gal d2.kp).mul_mem ((Gal d2.kp).inv_mem hy) hk) hy⟩)
    have := conj_k' h2 y⁻¹
    rwa [show y⁻¹⁻¹ * (y⁻¹ * g * y) * y⁻¹ = g by group] at this
  have hHk : ∀ g ∈ AutomorphyLiftingStatement.loc d2.k P, g ∈ Gal d2.k := fun g hg => hg.2
  have hHl : ∀ g ∈ AutomorphyLiftingStatement.loc d2.k P, g ∈ Gal (sqrtF (d2.l1 : ℚ)) := fun g hg =>
    ArtinGaloisProofs.DihedralCocycleKernel.gal_k'_l1 (decP g hg.1 (mem_gal_kp_of_mem_gal_k₂ hg.2))
  obtain ⟨g₀, ⟨hi0, hkp0⟩, hc0⟩ := ram.2.2.2
  have hl0 : g₀ ∈ Gal (sqrtF (d2.l1 : ℚ)) := ArtinGaloisProofs.DihedralCocycleKernel.gal_k'_l1 (gal_le le_sup_left
    (ram.2.2.1 ⟨Ideal.inertia_le_stabilizer P₀ hi0, hkp0⟩))
  have hd : y * g₀ * y⁻¹ ∈ DecompositionGroupAt P := by
    have := dec_conj y⁻¹ (Ideal.inertia_le_stabilizer P₀ hi0)
    rwa [inv_inv, ← e] at this
  have hkp : y * g₀ * y⁻¹ ∈ Gal d2.kp := (Gal d2.kp).mul_mem ((Gal d2.kp).mul_mem hy hkp0) ((Gal d2.kp).inv_mem hy)
  have hl : y * g₀ * y⁻¹ ∈ Gal (sqrtF (d2.l1 : ℚ)) := ArtinGaloisProofs.DihedralCocycleKernel.gal_k'_l1 (decP _ hd hkp)
  have hcy : S.c (y * g₀ * y⁻¹) = (d2.ω y : ZMod p) * S.c g₀ := by
    have e1 := S.induced_isCocycle y hy (g₀ * y⁻¹) ((Gal d2.kp).mul_mem hkp0 ((Gal d2.kp).inv_mem hy))
    have e2 := ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_mul S.induced_isCocycle hkp0 hl0 ((Gal d2.kp).inv_mem hy)
    have e3 := S.induced_isCocycle y hy y⁻¹ ((Gal d2.kp).inv_mem hy)
    rw [mul_inv_cancel, ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_one S.induced_isCocycle] at e3
    rw [mul_assoc, e1, e2]
    linear_combination -e3
  have hcne : S.c (y * g₀ * y⁻¹) ≠ 0 := by
    rw [hcy]
    exact mul_ne_zero (fun h0 => by have := ArtinGaloisProofs.DihedralCocycleKernel.omega_sq (p := p) (d2 := d2) y; rw [h0, zero_mul] at this; exact zero_ne_one this) hc0
  have ht : (y * g₀ * y⁻¹) ^ 2 ∈ AutomorphyLiftingStatement.loc d2.k P := ⟨(DecompositionGroupAt P).pow_mem hd 2, sq_k _⟩
  have hct : S.c ((y * g₀ * y⁻¹) ^ 2) ≠ 0 := by
    rw [ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_pow S.induced_isCocycle hkp hl]
    exact mul_ne_zero (by exact_mod_cast ArtinGaloisProofs.DihedralCocycleKernel.two_ne d3'.ge7) hcne
  have hx : ∃ g ∈ AutomorphyLiftingStatement.loc d2.k P, ∃ h ∈ AutomorphyLiftingStatement.loc d2.k P, S.c h = 0 ∧ X.ψ₀ (g * h * g⁻¹) ≠ X.ψ₀ h := by
    obtain ⟨g, hg, h, hh, hne⟩ := X.χm P hP ⟨P₀, hP₀, hsame⟩
    have hh' : h ∈ AutomorphyLiftingStatement.loc d2.k P := ⟨hh.1, S.mem_Gal_k_of_mem_Gal_Mf hh.2⟩
    have h0 : S.c h = 0 := (S.mem_gal_inducingField_iff.1 hh.2).2
    refine ⟨g, hg, h, hh', h0, fun heq => hne ?_⟩
    have hfk : FiniteDimensional ℚ d2.k := inferInstance
    have hi := commutator_mem_inertia_of_mem_loc hfk hP hg hh'
    have hm1 : g * h * g⁻¹ ∈ Gal S.InducingField := S.mem_gal_inducingField_iff.2 ⟨(Gal d2.k).mul_mem ((Gal d2.k).mul_mem hg.2 hh'.2)
      ((Gal d2.k).inv_mem hg.2), by rw [S.c_conj' hHk hHl hg hh', h0]⟩
    have hm : g * h * g⁻¹ * h⁻¹ ∈ Gal S.InducingField := (Gal S.InducingField).mul_mem hm1 ((Gal S.InducingField).inv_mem hh.2)
    have h1 : X.ψ₁ (g * h * g⁻¹) = X.ψ₁ h := by
      rw [show g * h * g⁻¹ = (g * h * g⁻¹ * h⁻¹) * h by group, X.h1.1.1 _ hm _ hh.2,
        X.h1.2.2.1 P hP hp _ ⟨hi, hm⟩, one_mul]
    simp only [ψ₀, mulR] at heq
    rw [h1] at heq
    exact mul_left_cancel heq
  refine ⟨S.irr hHk hHl X.isRep_inducingCharacter (fun a b => ?_) (fun a b hab => ?_), ?_⟩
  · obtain ⟨g, hg, hcg⟩ := S.surj hHk hHl ht hct (((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p))
    exact ⟨g, hg, (S.conj_mem a b (hHk g hg) (hHl g hg)).2 hcg⟩
  · have hδ : ((b : ℕ) : ZMod p) - ((a : ℕ) : ZMod p) ≠ 0 := fun h0 => hab (fin_eq (by linear_combination h0)).symm
    have := S.distinct hHk hHl X.isRep_inducingCharacter ht hct hx ((a : ℕ) : ZMod p) _ hδ
    rwa [ι_fin, show ((a : ℕ) : ZMod p) + (((b : ℕ) : ZMod p) - ((a : ℕ) : ZMod p)) = ((b : ℕ) : ZMod p) by ring,
      ι_fin] at this
  · obtain ⟨m, hm⟩ := X.χp
    have hpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    let Z : Set (GL (Fin 1) (Ql p)) := {z | z ^ p ^ m = 1}
    have hZ : Z.Finite := by
      have hr : {x : Ql p | x ^ p ^ m = 1}.Finite :=
        (Polynomial.nthRoots (p ^ m) (1 : Ql p)).toFinset.finite_toSet.subset fun x hx => by
          simpa [Polynomial.mem_nthRoots hpos] using hx
      refine (hr.preimage fun x _ y _ h => gl_one_ext₃ h).subset fun z hz => ?_
      show (z.val 0 0) ^ p ^ m = 1
      rw [← gl_one_pow_apply, show z ^ p ^ m = 1 from hz]; simp
    refine S.finite_image_indRep (H := Ine P ⊓ Gal d2.k) (fun g hg => hg.2) (fun g hg => hHl g ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩)
      X.isRep_inducingCharacter Z hZ fun h hh h0 a => ?_
    have hmf := (S.conj_zero hh.2 (hHl h ⟨Ideal.inertia_le_stabilizer P hh.1, hh.2⟩) h0 a a).2 rfl
    have hin := conj_mem_inertia_smul₇ (S.s a) hh.1
    have hpa : (p : Zb) ∉ (S.s a)⁻¹ • P := fun h' => hp (by
      have := RegularReciprocity.CyclotomicCharIntegral.mem_smul_nat (S.s a) h'; rwa [smul_inv_smul] at this)
    show X.ψ₀ _ ^ p ^ m = 1
    simp only [ψ₀, mulR]
    rw [X.h1.2.2.1 _ (max_smul hP _) hpa _ ⟨hin, hmf⟩, one_mul, hm _ hmf]

end InducingCharacterPair
end ArtinGaloisProofs.B3tau
