import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RiemannRochSpace

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.Y

namespace RegularOffDivisorTraceUnit

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem sd_nonneg (S : Finset (HPlace k F)) (V : HPlace k F) : 0 ≤ ReducedDivisorOfFinset₃ S V := by
  classical
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun W _ => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num

private theorem sd_apply_mem (S : Finset (HPlace k F)) (V : HPlace k F) :
    ReducedDivisorOfFinset₃ S V = 0 ↔ V ∉ S := by
  classical
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem reg_mono (S : Finset (HPlace k F)) {a b : ℕ} {f : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) (hab : a ≤ b) : InL ((b : ℤ) • ReducedDivisorOfFinset₃ S) f := by
  refine inL_mono_divisor₄ (fun V => ?_) hf
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (sd_nonneg S V)

private theorem reg_mul (S : Finset (HPlace k F)) {a b : ℕ} {f g : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) (hg : InL ((b : ℤ) • ReducedDivisorOfFinset₃ S) g) :
    InL (((a + b : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) (f * g) := by
  have := inL_add_mul₄ hf hg
  rwa [← add_smul, ← Nat.cast_add] at this

private theorem reg_one (S : Finset (HPlace k F)) (a : ℕ) : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) (1 : F) :=
  inL_one_of_effective₂ fun V => by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sd_nonneg S V)

private theorem reg_pow (S : Finset (HPlace k F)) {a : ℕ} {f : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) : ∀ n : ℕ, InL (((n * a : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) (f ^ n)
  | 0 => by simpa using reg_one S 0
  | n + 1 => by
    have := reg_mul S (reg_pow S hf n) hf
    rw [pow_succ]
    convert this using 3
    ring

private theorem reg_inv (σ : ConstantPreservingAut₃ k F) (S : Finset (HPlace k F)) (hS : ∀ V ∈ S, HPlace.push σ V = V)
    {a : ℕ} {c : F} (hc : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) c) : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) (σ.σ.symm c) := by
  have h := inL_push_map (ConstantPreservingAut₃.inv σ) hc
  have e : HDiv.push (ConstantPreservingAut₃.inv σ) (ReducedDivisorOfFinset₃ S) = ReducedDivisorOfFinset₃ S := by
    unfold ReducedDivisorOfFinset₃
    rw [map_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hV' : HPlace.push (ConstantPreservingAut₃.inv σ) V = V := by
      conv_lhs => rw [← hS V hV]
      exact HPlace.inv_push σ V
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hV']
  rw [map_zsmul, e] at h
  exact h

private theorem reg_sub (S : Finset (HPlace k F)) {f g : F} (hf : IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) f)
    (hg : IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) g) : IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (f - g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have ha' := reg_mono S ha (Nat.le_add_right a b)
  have hb' := reg_mono S hb (Nat.le_add_left b a)
  refine ⟨a + b, fun V t ht => ?_⟩
  rw [sub_eq_add_neg]
  refine (Valuation.map_add _ _ _).trans (max_le (ha' V t ht) ?_)
  rw [Valuation.map_neg]
  exact hb' V t ht

end RegularOffDivisorTraceUnit

open RegularOffDivisorTraceUnit in
theorem frobeniusDifferencesUnitIdeal_holds (q : ℕ) : FrobeniusDifferencesUnitIdeal.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m _ _ hNull hSep S hS
  classical
  have hSfix : ∀ V ∈ S, HPlace.push m.pi V = V := fun V hV => (hS V).1 hV
  have hPh : ∀ c : F, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) c → IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (m.InverseAutPow c) := by
    rintro c ⟨a, hc⟩
    refine ⟨m.Q * a, ?_⟩
    unfold FrobeniusModel.InverseAutPow
    exact reg_pow S (reg_inv m.pi S hSfix hc) m.Q
  let 𝓕 : Set F := {f | ∃ c, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) c ∧ f = m.InverseAutPow c - c}
  have h1 : ∀ f ∈ 𝓕, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) f := by
    rintro f ⟨c, hc, rfl⟩
    exact reg_sub S (hPh c hc) hc
  have hSne : ReducedDivisorOfFinset₃ S ≠ 0 := by
    intro h0
    have hP : m.P0 ∈ S := (hS m.P0).2 m.P0_rat
    have := (sd_apply_mem S m.P0).1 (by rw [h0]; rfl)
    exact this hP
  have h2 : ∀ V : HPlace k F, ReducedDivisorOfFinset₃ S V = 0 → ∃ f ∈ 𝓕, V.1.valuation f = 1 := by
    intro V hV
    have hVS := (sd_apply_mem S V).1 hV
    have hW : HPlace.push m.pi V ≠ V := fun h => hVS ((hS V).2 h)
    have hWS : ReducedDivisorOfFinset₃ S (HPlace.push m.pi V) = 0 := by
      rw [sd_apply_mem]
      intro hmem
      have h3 := (hS _).1 hmem
      exact hW (HPlace.push_injective m.pi h3)
    obtain ⟨b, hbR, hbV, hbW⟩ := hSep k F hq hk hF g hg hg2 hgq m (ReducedDivisorOfFinset₃ S) (sd_nonneg S) hSne
      V (HPlace.push m.pi V) hV hWS hW.symm
    refine ⟨m.InverseAutPow b - b, ⟨b, hbR, rfl⟩, ?_⟩
    have hinv : V.1.valuation (m.pi.σ.symm b) = 1 := by
      have := (HPlace.push_eq_iff m.pi V b 1).1 (by rw [hbW, map_one])
      simpa using this
    have hPhV : V.1.valuation (m.InverseAutPow b) = 1 := by
      unfold FrobeniusModel.InverseAutPow
      rw [map_pow, hinv, one_pow]
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hPhV]; exact hbV), hPhV]
  obtain ⟨n, f, b, hf, hb, hsum⟩ := hNull k F hq hk hF g hg hg2 hgq m (ReducedDivisorOfFinset₃ S) (sd_nonneg S) 𝓕 h1 h2
  choose c hc hfc using hf
  refine ⟨n, b, c, hb, hc, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ => by rw [hfc j]

end O
end PadicSections
