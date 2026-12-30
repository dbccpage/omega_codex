import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.CentralShift
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.IndicatorFourierTransform
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem one_le_place_degree (hF : Finite ka) (hK : B.IsFunField ka K) (V : P ka K) : 1 ≤ V.deg := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite ka p
  have hpp : p.Prime := (CharP.char_is_prime_or_zero ka p).resolve_right hp0
  exact PadicSections.G.FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hpp hK V

theorem centralElementAtPlace_pow (V₀ : P ka K) (t : Kˣ) (m : ℤ) (n : ℕ) : (CentralElementAtPlace V₀ t m : Fam ka K k) ^ n = CentralElementAtPlace V₀ t (n * m) := by
  induction n with
  | zero => simp [centralElementAtPlace_zero]
  | succ n ih => rw [pow_succ, ih, centralElementAtPlace_add]; congr 1; push_cast; ring

theorem centralElementAtPlace_mem_center (V₀ : P ka K) (t : Kˣ) (m : ℤ) : (CentralElementAtPlace V₀ t m : Fam ka K k) ∈ Subgroup.center (Fam ka K k) :=
  Subgroup.mem_center_iff.2 fun g => (centralElementAtPlace_mul_comm V₀ t m g).symm

theorem cuspForm_of_level_le {N N' : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsFiniteOrderCuspForm N φ) (hl : N ≤ N') : IsCuspFormWithoutCentralCharacter N' φ :=
  ⟨h.1.trans hl, h.2.1, fun g x hg hx => h.2.2.1 g x hg (kn_of_le h.1 hl hx), h.2.2.2.2⟩

theorem au_top_of_isFiniteOrderCuspForm_of_le {N N' : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsFiniteOrderCuspForm N φ) (hl : N ≤ N') : IsLeftRightInvariantOfLevel ⊤ N' φ :=
  au_top_of_isC0 (cuspForm_of_level_le h hl)

theorem automorphic_mul {N : B.HDiv ka K} {φ φ' : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) (h' : IsLeftRightInvariantOfLevel ⊤ N φ') : IsLeftRightInvariantOfLevel ⊤ N (φ * φ') :=
  ⟨h.1, fun g hg γ hγ x hx => congrArg₂ (· * ·) (h.2 g hg γ hγ x hx) (h'.2 g hg γ hγ x hx)⟩

theorem sum_range_periodic_shift (F : ℤ → Om) (e : ℕ) (hF : ∀ d, F (d + e) = F d) (i : ℤ) :
    ∑ d ∈ Finset.range e, F (d + (i + 1)) = ∑ d ∈ Finset.range e, F (d + i) := by
  have h1 := Finset.sum_range_succ' (fun d : ℕ => F (d + i)) e
  have h2 := Finset.sum_range_succ (fun d : ℕ => F (d + i)) e
  have h3 : F ((e : ℕ) + i) = F ((0 : ℕ) + i) := by rw [add_comm, hF]; simp
  have h4 : ∀ d : ℕ, F (((d + 1 : ℕ) : ℤ) + i) = F (d + (i + 1)) := fun d => by congr 1; push_cast; ring
  simp only [h4] at h1
  rw [h3] at h2
  linear_combination h1.symm.trans h2

theorem sum_range_add_int_of_periodic (F : ℤ → Om) (e : ℕ) (hF : ∀ d, F (d + e) = F d) (a : ℤ) :
    ∑ d ∈ Finset.range e, F (d + a) = ∑ d ∈ Finset.range e, F d := by
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih => rw [sum_range_periodic_shift F e hF, ih]
  | pred i ih =>
    have := sum_range_periodic_shift F e hF (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

theorem map_inv_map_inv_pow_mul (A : Multiset Om) (c : Om) (n : ℕ) : (A.map (·⁻¹)).map (c⁻¹ ^ n * ·) = (A.map (c ^ n * ·)).map (·⁻¹) := by
  simp only [Multiset.map_map, Function.comp_def, mul_inv, inv_pow]
end PadicSections.G.FunctionFieldLanglands.B2
