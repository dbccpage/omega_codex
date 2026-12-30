import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.CocycleKernel
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ cc_inv cc_pos complexConjugation_mem_gal_plusField gal_open gal_sup sq_sq)
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem sq_mem {a : ℚ} : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.subset_adjoin ℚ {ArtinGalois.Data.sq a} rfl

theorem sqrtF_le {a : ℚ} {K : Fld} (h : ArtinGalois.Data.sq a ∈ K) : sqrtF a ≤ K := by
  unfold sqrtF; rw [IntermediateField.adjoin_le_iff]; simpa using h

theorem kPlus_le_k : d2.kp ≤ d2.k := by
  unfold I2.kp I2.k
  refine sup_le ?_ le_sup_right
  apply sqrtF_le
  have h1 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2) :=
    le_sup_left (a := d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) (le_sup_left (a := d2.E) (by unfold I2.E; exact sq_mem))
  have h2 : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∈ d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2) :=
    le_sup_left (a := d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) (le_sup_right (b := sqrtF (-(d2.q2 : ℚ))) sq_mem)
  have e : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ^ 2 = (ArtinGalois.Data.sq (-(d2.q1 : ℚ)) * ArtinGalois.Data.sq (-(d2.q2 : ℚ))) ^ 2 := by
    rw [mul_pow, sq_sq, sq_sq, sq_sq]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h <;> rw [h]
  · exact mul_mem h1 h2
  · exact neg_mem (mul_mem h1 h2)

theorem k_le_k' : d2.k ≤ d2.k' := by unfold I2.k'; exact le_sup_left

theorem l1_le_k' : sqrtF (d2.l1 : ℚ) ≤ d2.k' := by unfold I2.k'; exact le_sup_right

theorem k_sup_kPlus : d2.k ⊔ d2.kp = d2.k := sup_eq_left.2 kPlus_le_k

theorem kPrime_sup_kPlus : d2.k' ⊔ d2.kp = d2.k' := sup_eq_left.2 (kPlus_le_k.trans k_le_k')

theorem gal_mono {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le h

theorem kp_le_k_prime : d2.kp ≤ d2.k' := kPlus_le_k.trans k_le_k'

theorem mem_gal_kp_of_mem_gal_kPrime {g : AbsGaloisRat} (h : g ∈ Gal d2.k') : g ∈ Gal d2.kp := gal_mono kp_le_k_prime h
theorem gal_k'_l1 {g : AbsGaloisRat} (h : g ∈ Gal d2.k') : g ∈ Gal (sqrtF (d2.l1 : ℚ)) := gal_mono l1_le_k' h

theorem exists_sigma {c : AbsGaloisRat → ZMod p} {B : Finset (Ideal Zb)} (hD : ArtinGalois.AutomorphyLiftingGlobalData.IsDihedralCocycle d2 p c B) :
    ∃ σ, σ ∈ Gal d2.k' ∧ c σ = 1 := by
  have h : Coc d2 c := hD.cocycle₃
  obtain ⟨P, hP⟩ := hD.ne
  obtain ⟨-, -, hdec, g, hg, hcg⟩ := hD.ram P hP
  have hgk : g ∈ Gal d2.k' := by
    have : g ∈ Gal (d2.k' ⊔ cyc p) := hdec ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    exact gal_mono le_sup_left this
  refine ⟨g ^ ((c g)⁻¹).val, (Gal d2.k').pow_mem hgk _, ?_⟩
  rw [dihedralCocycle_pow h (mem_gal_kp_of_mem_gal_kPrime hgk) (gal_k'_l1 hgk), ZMod.natCast_zmod_val, inv_mul_cancel₀ hcg]

def sPow (σ : AbsGaloisRat) : Fin p → AbsGaloisRat := fun a => σ ^ (a : ℕ)

theorem c_inv_pow_mul {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) {σ : AbsGaloisRat} (hσ : σ ∈ Gal d2.k') (hc : c σ = 1) (a : ℕ)
    {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) : c ((σ ^ a)⁻¹ * g) = - (a : ZMod p) + c g := by
  have hs : σ ^ a ∈ Gal d2.k' := (Gal d2.k').pow_mem hσ a
  have hi : (σ ^ a)⁻¹ ∈ Gal d2.k' := (Gal d2.k').inv_mem hs
  rw [dihedralCocycle_mul h (mem_gal_kp_of_mem_gal_kPrime hi) (gal_k'_l1 hi) hg, dihedralCocycle_inv h (mem_gal_kp_of_mem_gal_kPrime hs) (gal_k'_l1 hs),
    dihedralCocycle_pow h (mem_gal_kp_of_mem_gal_kPrime hσ) (gal_k'_l1 hσ), hc, mul_one]

theorem mem_sup_M0 {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
    {K : Fld} {g : AbsGaloisRat} : g ∈ Gal (K ⊔ M0 d2 c h) ↔ g ∈ Gal K ∧ g ∈ Gal d2.kp ∧ c g = 0 := by
  rw [gal_sup, gal_M0 h hcont]; rfl

theorem cosets {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
    {σ : AbsGaloisRat} (hσ : σ ∈ Gal d2.k') (hc : c σ = 1) {K : Fld} (hK : d2.kp ≤ K) (hσK : σ ∈ Gal K) :
    Cosets K (K ⊔ M0 d2 c h) (sPow (p := p) σ) := by
  refine ⟨fun a => (Gal K).pow_mem hσK _, fun a b hab => ?_, fun g hg => ?_⟩
  · rw [mem_sup_M0 h hcont] at hab
    have hb : σ ^ (b : ℕ) ∈ Gal d2.k' := (Gal d2.k').pow_mem hσ _
    have e := hab.2.2
    unfold sPow at e
    rw [c_inv_pow_mul h hσ hc _ (mem_gal_kp_of_mem_gal_kPrime hb), dihedralCocycle_pow h (mem_gal_kp_of_mem_gal_kPrime hσ) (gal_k'_l1 hσ), hc, mul_one] at e
    have e2 : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := by linear_combination -e
    rw [ZMod.natCast_eq_natCast_iff'] at e2
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at e2)
  · have hgp : g ∈ Gal d2.kp := gal_mono hK hg
    refine ⟨⟨(c g).val, ZMod.val_lt _⟩, ?_⟩
    rw [mem_sup_M0 h hcont]
    have hs : (sPow (p := p) σ ⟨(c g).val, ZMod.val_lt _⟩)⁻¹ ∈ Gal K := (Gal K).inv_mem ((Gal K).pow_mem hσK _)
    refine ⟨(Gal K).mul_mem hs hg, (Gal d2.kp).mul_mem (gal_mono hK hs) hgp, ?_⟩
    unfold sPow
    rw [c_inv_pow_mul h hσ hc _ hgp]
    simp

theorem two_ne {p : ℕ} [Fact p.Prime] (h7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem l1_pos : (0 : ℚ) < d2.l1 := by exact_mod_cast d2.prime.2.2.1.pos

theorem cc_l1 {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc ∈ Gal (sqrtF (d2.l1 : ℚ)) :=
  mem_gal_sqrtField_iff₃.2 (cc_pos hc l1_pos)

theorem c_cc {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) (h7 : 7 ≤ p) {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : c cc = 0 := by
  have e := dihedralCocycle_mul h (complexConjugation_mem_gal_plusField hc) (cc_l1 hc) (complexConjugation_mem_gal_plusField hc)
  have c2 : cc * cc = 1 := by
    have e := inv_mul_cancel cc; rwa [cc_inv hc] at e
  rw [c2, dihedralCocycle_one h] at e
  have e2 : (2 : ZMod p) * c cc = 0 := by linear_combination -e
  rcases mul_eq_zero.1 e2 with h2 | h2
  · exact absurd h2 (two_ne h7)
  · exact h2

theorem cc_ker {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) (h7 : 7 ≤ p) {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc ∈ Ker d2 c h :=
  ⟨complexConjugation_mem_gal_plusField hc, c_cc h h7 hc⟩

end ArtinGaloisProofs.DihedralCocycleKernel
