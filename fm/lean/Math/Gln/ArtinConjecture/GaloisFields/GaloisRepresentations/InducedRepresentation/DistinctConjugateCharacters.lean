import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.CosetsAndCocycle
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff val_indRep val_indRep_diag)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem gl_one_ext₃ {x y : GL (Fin 1) (Ql p)} (h : x.val 0 0 = y.val 0 0) : x = y := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem rep_one {F : Fld} {ψ : Rep p 1} (hψ : IsRep F ψ) : ψ 1 = 1 := by
  have h := hψ.1 1 (Gal F).one_mem 1 (Gal F).one_mem
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem rep_conj {F : Fld} {ψ : Rep p 1} (hψ : IsRep F ψ) {u y : AbsGaloisRat} (hu : u ∈ Gal F) (hy : y ∈ Gal F) :
    ψ (u * y * u⁻¹) = ψ y := by
  rw [hψ.1 _ ((Gal F).mul_mem hu hy) _ ((Gal F).inv_mem hu), hψ.1 _ hu _ hy, gl_one_mul_comm₃ (ψ u), mul_assoc,
    ← hψ.1 _ hu _ ((Gal F).inv_mem hu), mul_inv_cancel, rep_one hψ, mul_one]

def ι (x : ZMod p) : Fin p := ⟨x.val, x.val_lt⟩

theorem ι_cast (x : ZMod p) : (((ι x : Fin p) : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x

theorem ι_fin (a : Fin p) : ι ((a : ℕ) : ZMod p) = a :=
  Fin.ext (by simp [ι, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt])

namespace InductionData
variable (S : InductionData p d2) {H : Subgroup AbsGaloisRat} (hHk : ∀ g ∈ H, g ∈ Gal d2.k)
  (hHl : ∀ g ∈ H, g ∈ Gal (sqrtF (d2.l1 : ℚ)))
include hHk hHl

theorem c_mul {g h : AbsGaloisRat} (hg : g ∈ H) (hh : h ∈ H) : S.c (g * h) = S.c g + S.c h :=
  ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_mul S.induced_isCocycle (mem_gal_kp_of_mem_gal_k₂ (hHk g hg)) (hHl g hg) (mem_gal_kp_of_mem_gal_k₂ (hHk h hh))

theorem c_inv' {g : AbsGaloisRat} (hg : g ∈ H) : S.c g⁻¹ = -S.c g :=
  ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_inv S.induced_isCocycle (mem_gal_kp_of_mem_gal_k₂ (hHk g hg)) (hHl g hg)

theorem c_pow' {g : AbsGaloisRat} (hg : g ∈ H) (n : ℕ) : S.c (g ^ n) = n * S.c g :=
  ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_pow S.induced_isCocycle (mem_gal_kp_of_mem_gal_k₂ (hHk g hg)) (hHl g hg) n

theorem c_conj' {g h : AbsGaloisRat} (hg : g ∈ H) (hh : h ∈ H) : S.c (g * h * g⁻¹) = S.c h := by
  rw [S.c_mul hHk hHl (H.mul_mem hg hh) (H.inv_mem hg), S.c_mul hHk hHl hg hh, S.c_inv' hHk hHl hg]; ring

theorem surj {t : AbsGaloisRat} (ht : t ∈ H) (hct : S.c t ≠ 0) (z : ZMod p) : ∃ g ∈ H, S.c g = z :=
  ⟨t ^ (z / S.c t).val, H.pow_mem ht _, by rw [S.c_pow' hHk hHl ht, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hct]⟩

theorem rel {ψ : Rep p 1} (hψ : IsRep S.InducingField ψ) {g h : AbsGaloisRat} (hg : g ∈ H) (hh : h ∈ H) (h0 : S.c h = 0) (x : ZMod p) :
    ψ ((S.s (ι x))⁻¹ * (g * h * g⁻¹) * S.s (ι x)) = ψ ((S.s (ι (x - S.c g)))⁻¹ * h * S.s (ι (x - S.c g))) := by
  have hu : (S.s (ι x))⁻¹ * g * S.s (ι (x - S.c g)) ∈ Gal S.InducingField := by
    rw [S.conj_mem _ _ (hHk g hg) (hHl g hg), ι_cast, ι_cast]; ring
  have hy := (S.conj_zero (hHk h hh) (hHl h hh) h0 (ι (x - S.c g)) (ι (x - S.c g))).2 rfl
  rw [show (S.s (ι x))⁻¹ * (g * h * g⁻¹) * S.s (ι x) = ((S.s (ι x))⁻¹ * g * S.s (ι (x - S.c g))) *
      ((S.s (ι (x - S.c g)))⁻¹ * h * S.s (ι (x - S.c g))) * ((S.s (ι x))⁻¹ * g * S.s (ι (x - S.c g)))⁻¹ by group]
  exact rep_conj hψ hu hy

theorem distinct {ψ : Rep p 1} (hψ : IsRep S.InducingField ψ) {t : AbsGaloisRat} (ht : t ∈ H) (hct : S.c t ≠ 0)
    (hx : ∃ g ∈ H, ∃ h ∈ H, S.c h = 0 ∧ ψ (g * h * g⁻¹) ≠ ψ h) (x₀ δ : ZMod p) (hδ : δ ≠ 0) :
    ∃ h ∈ H, S.c h = 0 ∧ ψ ((S.s (ι x₀))⁻¹ * h * S.s (ι x₀)) ≠ ψ ((S.s (ι (x₀ + δ)))⁻¹ * h * S.s (ι (x₀ + δ))) := by
  by_contra hall
  push Not at hall
  have step : ∀ x, ∀ h ∈ H, S.c h = 0 →
      ψ ((S.s (ι x))⁻¹ * h * S.s (ι x)) = ψ ((S.s (ι (x + δ)))⁻¹ * h * S.s (ι (x + δ))) := by
    intro x h hh h0
    obtain ⟨g, hg, hcg⟩ := S.surj hHk hHl ht hct (x₀ - x)
    have e := hall _ (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)) (by rw [S.c_conj' hHk hHl hg hh, h0])
    rw [S.rel hHk hHl hψ hg hh h0, S.rel hHk hHl hψ hg hh h0, hcg,
      show x₀ - (x₀ - x) = x by ring, show x₀ + δ - (x₀ - x) = x + δ by ring] at e
    exact e
  have iter : ∀ k : ℕ, ∀ x, ∀ h ∈ H, S.c h = 0 →
      ψ ((S.s (ι x))⁻¹ * h * S.s (ι x)) = ψ ((S.s (ι (x + k * δ)))⁻¹ * h * S.s (ι (x + k * δ))) := by
    intro k
    induction k with
    | zero => intro x h _ _; simp
    | succ k ih =>
      intro x h hh h0
      rw [ih x h hh h0, step _ h hh h0]
      congr 4 <;> push_cast <;> ring
  obtain ⟨g, hg, h, hh, h0, hne⟩ := hx
  have s0 : S.s (ι 0) = 1 := by simp [InductionData.s, ι]
  have e1 := S.rel hHk hHl hψ hg hh h0 0
  rw [s0, inv_one, one_mul, mul_one, zero_sub] at e1
  have e2 := iter ((-S.c g) / δ).val 0 h hh h0
  rw [s0, inv_one, one_mul, mul_one, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hδ, zero_add] at e2
  exact hne (e1.trans e2.symm)

end InductionData

end ArtinGaloisProofs.B3tau
