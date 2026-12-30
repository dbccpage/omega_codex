import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.Cosets
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.DecompositionGroups
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Unramified
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le conj_k cc_inv)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

structure InductionData (p : ℕ) [Fact p.Prime] {d1 : I1} (d2 : I2 d1) where
  c : AbsGaloisRat → ZMod p
  B : Finset (Ideal Zb)
  dih : ArtinGalois.AutomorphyLiftingGlobalData.IsDihedralCocycle d2 p c B
  M₀ : Fld
  σ : AbsGaloisRat
  hM : ∀ g, g ∈ Gal M₀ ↔ g ∈ Gal d2.kp ∧ c g = 0
  fd : FiniteDimensional ℚ M₀
  real : TotReal M₀
  σk' : σ ∈ Gal d2.k'
  cσ : c σ = 1
  cos : Cosets d2.k (d2.k ⊔ M₀) (fun a : Fin p => σ ^ a.val)

theorem mem_gal_kp_of_mem_gal_k₂ {g : AbsGaloisRat} (h : g ∈ Gal d2.k) : g ∈ Gal d2.kp := gal_le ArtinGaloisProofs.DihedralCocycleKernel.kPlus_le_k h
theorem l1_of_omega {g : AbsGaloisRat} (h : d2.ω g = 1) : g ∈ Gal (sqrtF (d2.l1 : ℚ)) :=
  mem_gal_sqrtField_iff₃.2 ((ArtinGaloisProofs.InducedUnramifiedAwayFromP.quad_one_iff _ _).1 h)
theorem fin_eq {a b : Fin p} (h : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h)
theorem cc_sq {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc * cc = 1 := by
  have h := cc_inv hc
  calc cc * cc = cc⁻¹ * cc := by rw [h]
    _ = 1 := inv_mul_cancel cc
theorem cc_k {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) {h : AbsGaloisRat} (hh : h ∈ Gal d2.k) : cc * h * cc ∈ Gal d2.k := by
  have := conj_k (d2 := d2) (c := cc) hh
  rwa [cc_inv hc] at this

namespace InductionData
variable (S : InductionData p d2)
def InducingField : Fld := d2.k ⊔ S.M₀
def s (a : Fin p) : AbsGaloisRat := S.σ ^ (a : ℕ)

theorem induced_isCocycle : ArtinGaloisProofs.DihedralCocycleKernel.Coc d2 S.c := S.dih.cocycle₃
theorem cos' : Cosets d2.k S.InducingField S.s := S.cos
theorem finiteDimensional_inducingField : FiniteDimensional ℚ S.InducingField := by
  haveI := S.fd; unfold InducingField; infer_instance
theorem mem_gal_inducingField_iff {g : AbsGaloisRat} : g ∈ Gal S.InducingField ↔ g ∈ Gal d2.k ∧ S.c g = 0 := by
  unfold InducingField; rw [gal_sup, S.hM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_gal_kp_of_mem_gal_k₂ h.1, h.2⟩⟩
theorem mem_Gal_k_of_mem_Gal_Mf {g : AbsGaloisRat} (h : g ∈ Gal S.InducingField) : g ∈ Gal d2.k := (S.mem_gal_inducingField_iff.1 h).1
theorem s_k' (a : Fin p) : S.s a ∈ Gal d2.k' := (Gal d2.k').pow_mem S.σk' _
theorem s_k (a : Fin p) : S.s a ∈ Gal d2.k := S.cos.1 a
theorem cosetRepresentative_mem_gal_kp (a : Fin p) : S.s a ∈ Gal d2.kp := ArtinGaloisProofs.DihedralCocycleKernel.mem_gal_kp_of_mem_gal_kPrime (S.s_k' a)


theorem c_conj (a b : Fin p) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hl : g ∈ Gal (sqrtF (d2.l1 : ℚ))) :
    S.c ((S.s a)⁻¹ * g * S.s b) = -((a : ℕ) : ZMod p) + S.c g + ((b : ℕ) : ZMod p) := by
  have hs : S.σ ^ (b : ℕ) ∈ Gal d2.kp := S.cosetRepresentative_mem_gal_kp b
  show S.c ((S.σ ^ (a : ℕ))⁻¹ * g * S.σ ^ (b : ℕ)) = _
  rw [mul_assoc, ArtinGaloisProofs.DihedralCocycleKernel.c_inv_pow_mul S.induced_isCocycle S.σk' S.cσ _ ((Gal d2.kp).mul_mem hg hs),
    ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_mul S.induced_isCocycle hg hl hs,
    ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_pow S.induced_isCocycle (ArtinGaloisProofs.DihedralCocycleKernel.mem_gal_kp_of_mem_gal_kPrime S.σk') (ArtinGaloisProofs.DihedralCocycleKernel.gal_k'_l1 S.σk'), S.cσ, mul_one]
  ring


theorem conj_mem (a b : Fin p) {g : AbsGaloisRat} (hk : g ∈ Gal d2.k) (hl : g ∈ Gal (sqrtF (d2.l1 : ℚ))) :
    (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField ↔ S.c g = ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p) := by
  rw [S.mem_gal_inducingField_iff, S.c_conj a b (mem_gal_kp_of_mem_gal_k₂ hk) hl]
  have hk' : (S.s a)⁻¹ * g * S.s b ∈ Gal d2.k :=
    (Gal d2.k).mul_mem ((Gal d2.k).mul_mem ((Gal d2.k).inv_mem (S.s_k a)) hk) (S.s_k b)
  constructor
  · rintro ⟨-, h⟩; linear_combination h
  · intro h; exact ⟨hk', by rw [h]; ring⟩

theorem conj_zero {g : AbsGaloisRat} (hk : g ∈ Gal d2.k) (hl : g ∈ Gal (sqrtF (d2.l1 : ℚ))) (h0 : S.c g = 0) (a b : Fin p) :
    (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField ↔ a = b := by
  rw [S.conj_mem a b hk hl, h0]
  constructor
  · intro h; exact fin_eq (by linear_combination -h)
  · rintro rfl; ring

theorem conj_mem_gal_inducingField_iff_of_mem_dec (d3 : I3 p d1 d2) {Q : Ideal Zb} (hQ : Over p Q) {g : AbsGaloisRat} (hd : g ∈ DecompositionGroupAt Q) (hk : g ∈ Gal d2.k)
    (a b : Fin p) : (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField ↔ a = b := by
  have hw := ArtinGaloisProofs.InducedRepresentationBreaks.omega_one d3 hQ hd hk
  obtain ⟨m, hm⟩ := S.dih.atp Q hQ
  refine S.conj_zero hk (l1_of_omega hw) ?_ a b
  rw [hm g ⟨hd, mem_gal_kp_of_mem_gal_k₂ hk⟩, hw]; simp

theorem inertia_conj_mem_Gal_Mf_iff (cl : d2.Claims) {P : Ideal Zb} (hP : P.IsMaximal) (hB : ∀ P₀ ∈ S.B, ¬ LieOverSamePlace d2.kp P P₀)
    {g : AbsGaloisRat} (hi : g ∈ Ine P) (hk : g ∈ Gal d2.k) (a b : Fin p) : (S.s a)⁻¹ * g * S.s b ∈ Gal S.InducingField ↔ a = b := by
  have hk' : g ∈ Gal d2.k' := gal_iff.2 (cl.2.2 P hP g ⟨hi, mem_gal_kp_of_mem_gal_k₂ hk⟩)
  exact S.conj_zero hk (ArtinGaloisProofs.DihedralCocycleKernel.gal_k'_l1 hk') (S.dih.unr P hP hB g ⟨hi, mem_gal_kp_of_mem_gal_k₂ hk⟩) a b

theorem cc_M0 {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc ∈ Gal S.M₀ := gal_iff.2 (S.real cc hc)
theorem complexConj_mul_mul_mem_gal_inducingField {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) {h : AbsGaloisRat} (hh : h ∈ Gal S.InducingField) : cc * h * cc ∈ Gal S.InducingField := by
  unfold InducingField at hh ⊢
  rw [gal_sup] at hh ⊢
  have m := S.cc_M0 hc
  exact ⟨cc_k hc hh.1, (Gal S.M₀).mul_mem ((Gal S.M₀).mul_mem m hh.2) m⟩
end InductionData

def mulR (ψ χ : Rep p 1) : Rep p 1 := fun g => ψ g * χ g

theorem gl_one_mul_comm₃ (x y : GL (Fin 1) (Ql p)) : x * y = y * x := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem mulR_val (ψ χ : Rep p 1) (g : AbsGaloisRat) : (mulR ψ χ g).val 0 0 = (ψ g).val 0 0 * (χ g).val 0 0 := by
  simp [mulR, Matrix.mul_apply]

theorem isRep_mulR {F : Fld} {ψ χ : Rep p 1} (hψ : IsRep F ψ) (hχ : IsRep F χ) : IsRep F (mulR ψ χ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [mulR]
    rw [hψ.1 a ha b hb, hχ.1 a ha b hb, mul_assoc, mul_assoc, ← mul_assoc (ψ b), gl_one_mul_comm₃ (ψ b) (χ a)]
    simp only [mul_assoc]
  · have := continuous_mul.comp_continuousOn (hψ.2.prodMk hχ.2)
    refine this.congr fun g _ => ?_
    simp [mulR]

theorem near_of_root {z : Ql p} {n : ℕ} (h : z ^ p ^ n = 1) : ‖z - 1‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, pow_one] at h; simp [h]
  obtain ⟨M, hM⟩ : ∃ M, p ^ n = M + 1 := ⟨p ^ n - 1, by have := Nat.one_le_pow n p hp.pos; omega⟩
  have hM1 : 1 ≤ M := by
    have := Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hn) hp.one_lt; omega
  by_contra hc
  push Not at hc
  have hpn : ‖(p : Ql p)‖ < 1 := by
    have h1 : ‖((p : Ql p) : ℂ_[p])‖ < 1 := by
      rw [show ((p : Ql p) : ℂ_[p]) = (p : ℂ_[p]) by simp]; exact DworkFamily.St.norm_p_lt
    rwa [PadicComplex.norm_extends] at h1
  have hexp : ∑ k ∈ Finset.range (M + 1 + 1), (z - 1) ^ k * ((M + 1).choose k : Ql p) = 1 := by
    have e : z = (z - 1) + 1 := by ring
    have h2 := h
    rw [hM, e, add_pow] at h2
    simpa using h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hexp
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self] at hexp
  have key : (z - 1) ^ (M + 1) = -∑ k ∈ Finset.range M, (z - 1) ^ (k + 1) * ((M + 1).choose (k + 1) : Ql p) := by
    linear_combination hexp
  have bd : ‖∑ k ∈ Finset.range M, (z - 1) ^ (k + 1) * ((M + 1).choose (k + 1) : Ql p)‖ ≤
      ‖(p : Ql p)‖ * ‖z - 1‖ ^ M := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hc (by omega)) (by positivity) (norm_nonneg _)
    obtain ⟨t, ht⟩ : p ∣ (M + 1).choose (k + 1) := by
      rw [← hM]; exact Nat.Prime.dvd_choose_pow hp (by omega) (by omega)
    rw [ht, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one (Ql p) t)
  rw [← norm_neg, ← key, norm_pow, pow_succ] at bd
  have hpos : 0 < ‖z - 1‖ ^ M := by positivity
  have := le_of_mul_le_mul_left (by linarith [mul_comm (‖z - 1‖ ^ M) ‖z - 1‖] : ‖z - 1‖ ^ M * ‖z - 1‖ ≤ ‖z - 1‖ ^ M * ‖(p : Ql p)‖) hpos
  linarith

end ArtinGaloisProofs.B3tau
