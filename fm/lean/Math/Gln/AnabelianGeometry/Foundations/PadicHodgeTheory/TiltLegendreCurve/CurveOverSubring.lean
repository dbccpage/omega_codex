import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.QuaternionBasis
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.LiftOnClasses
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section B
variable {l : ℕ} [Fact l.Prime]

theorem norm_prime_padicComplex₁₄ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.norm_p]

theorem norm_natCast_le_inv_of_dvd {n : ℕ} (h : l ∣ n) : ‖(n : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, norm_prime_padicComplex₁₄]
  have := IsUltrametricDist.norm_natCast_le_one ℂ_[l] m
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  nlinarith

theorem norm_add_pow_sq_sub_sub_le (x y : ℂ_[l]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ (l ^ 2) - x ^ (l ^ 2) - y ^ (l ^ 2)‖ ≤ (l : ℝ)⁻¹ := by
  have hp : l.Prime := Fact.out
  have hq : 2 ≤ l ^ 2 := by nlinarith [hp.two_le]
  rw [add_pow]
  obtain ⟨q, hq'⟩ : ∃ q, l ^ 2 = q + 2 := ⟨l ^ 2 - 2, by omega⟩
  rw [hq', Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, Nat.choose_zero_right,
    Nat.sub_zero, one_mul, zero_add]
  have e : ∀ a b c : ℂ_[l], a + b + c - b - c = a := fun a b c => by ring
  rw [show ∀ a b c : ℂ_[l], a + c + b - b - c = a from fun a b c => by ring]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hc : ‖((q + 2).choose (i + 1) : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := by
    apply norm_natCast_le_inv_of_dvd
    rw [← hq']
    exact hp.dvd_choose_pow (by omega) (by omega)
  calc ‖x‖ ^ (i + 1) * ‖y‖ ^ (q + 2 - (i + 1)) * ‖((q + 2).choose (i + 1) : ℂ_[l])‖
      ≤ 1 * 1 * (l : ℝ)⁻¹ := by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) hx
        · exact pow_le_one₀ (norm_nonneg _) hy
    _ = (l : ℝ)⁻¹ := by ring

theorem isApproximateHom_pow_prime_sq {ρ : ℝ} (hρ : (l : ℝ)⁻¹ ≤ ρ) (hρ0 : 0 ≤ ρ) : IsApproximateHom (fun c : ℂ_[l] => c ^ l ^ 2) ρ := by
  refine ⟨by simpa using hρ0, fun x y hx hy => ⟨?_, (norm_add_pow_sq_sub_sub_le x y hx hy).trans hρ, by simpa [mul_pow] using hρ0⟩⟩
  rw [norm_pow]
  exact le_max_of_le_left (pow_le_of_le_one (norm_nonneg _) hx (pow_pos (Fact.out : l.Prime).pos 2).ne')

end B

section S
variable {O : Type} [NormedCommRing O]

theorem subring_coe_finsum {ι : Type} (T : Subring O) (g : ι → T) : ((∑ᶠ i, g i : T) : O) = ∑ᶠ i, (g i : O) := by
  by_cases h : (Function.support g).Finite
  · exact map_finsum T.subtype.toAddMonoidHom h
  · have h' : ¬ (Function.support fun i => (g i : O)).Finite := by
      have : (Function.support fun i => (g i : O)) = Function.support g := by
        ext i; simp [Function.mem_support]
      rwa [this]
    rw [finsum_of_infinite_support h, finsum_of_infinite_support h']; rfl

def PolarGapDataOverClosure (D : PolarGapData 0 O) (la : O) (hW : ∀ p i, D.a p 0 i ∈ Subring.closure {la}) :
    PolarGapData 0 (Subring.closure ({la} : Set O)) where
  Γ := D.Γ
  a p j i := ⟨D.a p j i, by rw [fin_zero_add_one_eq_zero₂ j]; exact hW p i⟩
  ec p := by
    obtain ⟨e1, e2, e3, e4⟩ := D.ec p
    refine ⟨fun hp => ?_, Subtype.ext e2, fun p' hp' hpp => ?_, fun j i => e4 j i⟩
    · funext j i; apply Subtype.ext; show D.a p j i = 0; rw [e1 hp]; rfl
    · apply Subtype.ext
      show po (D.a p) p' = ((if p' = p then 1 else 0 : Subring.closure ({la} : Set O)) : O)
      rw [e3 p' hp' hpp]; split_ifs <;> rfl
  ml p p' f hf j n := by
    apply Subtype.ext
    have hf0 : ∀ j n, (f j n : O) = ∑ᶠ i : ℤ, D.a p j i * D.a p' j (n - i) := fun j n => by
      rw [hf j n, subring_coe_finsum]; rfl
    have := D.ml p p' (fun j n => (f j n : O)) hf0 j n
    rw [subring_coe_finsum]
    show ∑ᶠ s, po (fun j n => (f j n : O)) s * D.a s j n = _
    rw [this]
    push_cast
    split_ifs <;> rfl
  rs p p' := by
    apply Subtype.ext
    have := D.rs p p'
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [subring_coe_finsum]
    push_cast
    exact this

def CoverOverClosure {S K : Type} [NormedCommRing S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K) (la : O)
    (hW : ∀ p i, D.a p 0 i ∈ Subring.closure {la}) : PolarGapLaurentChart (PolarGapDataOverClosure D la hW) S K :=
  { C.toLr, C.toCe with
    ι := C.ι.comp (Subring.closure ({la} : Set O)).subtype
    io := fun c => C.io c
    ft := fun x => C.ft x }

end S
end PadicSections.G.LocalCurveModels
