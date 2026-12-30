import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.AutomorphismPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V Polynomial

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_add_eq (X Y : HDiv k F) : (X + Y).deg = X.deg + Y.deg := (degHom k F).map_add X Y

theorem divisor_deg_sub_eq (X Y : HDiv k F) : (X - Y).deg = X.deg - Y.deg := (degHom k F).map_sub X Y

theorem one_mem_riemannRochSpace_of_nonneg₄ {E : HDiv k F} (hE : ∀ V, 0 ≤ E V) : (1 : F) ∈ LSp E := by
  refine Submodule.subset_span ?_
  intro V t ht
  rw [map_one, ← zpow_zero (V.1.valuation t)]
  refine (strictAnti_valuation_uniformizer_zpow V ht).antitone ?_
  have := hE V
  omega

theorem L_move {A D : HDiv k F} (hDA : D - A ∈ Prin k F) (hD : LSp D ≠ ⊥) :
    LSp A ≠ ⊥ := by
  obtain ⟨h, h0, hh⟩ := hDA
  intro hA
  apply hD
  rw [LSp, Submodule.span_eq_bot] at hA ⊢
  intro f hf
  by_contra hf0
  have hin : InL A (f * h) := by
    intro V t ht
    have h1 := hf V t ht
    rw [map_mul, hh V t ht]
    have hne := Voc_unif_ne_zero V ht
    have e : -(A V) = -(D V) + (D - A) V := by rw [Finsupp.sub_apply]; ring
    rw [e, zpow_add₀ hne]
    exact mul_le_mul' h1 le_rfl
  exact mul_ne_zero hf0 h0 (hA _ hin)

theorem pic0ClassOfDegZero_mem_W0_of_frobenius_fixed {q : ℕ} (m : FrobeniusModel q k F) (g : ℤ) (E : HDiv k F) (hE : ∀ V, 0 ≤ E V)
    (h : (E - (g - 1) • Finsupp.single m.P0 1).deg = 0)
    (hfix : m.piP (Pic0ClassOfDegZero _ h) = Pic0ClassOfDegZero _ h) : Pic0ClassOfDegZero _ h ∈ m.W0 g := by
  refine ⟨hfix, _, h, rfl, ?_⟩
  rw [sub_add_cancel]
  intro h0
  have h1 := one_mem_riemannRochSpace_of_nonneg₄ hE
  rw [h0, Submodule.mem_bot] at h1
  exact one_ne_zero h1

theorem not_W0 {q : ℕ} (m : FrobeniusModel q k F) (g : ℤ) (E Ds : HDiv k F)
    (h : (E - (g - 1) • Finsupp.single m.P0 1).deg = 0) (hs : Ds.deg = 0)
    (hL : LSp (E + Ds) = ⊥) : Pic0ClassOfDegZero _ h + Pic0ClassOfDegZero Ds hs ∉ m.W0 g := by
  rintro ⟨-, D, hD, hcl, hLD⟩
  have hsum : (E - (g - 1) • Finsupp.single m.P0 1 + Ds).deg = 0 := by
    rw [divisor_deg_add_eq, h, hs, add_zero]
  rw [← pic0ClassOfDegZero_add _ _ h hs hsum, pic0ClassOfDegZero_eq_iff_sub_mem_prin] at hcl
  refine L_move (A := E + Ds) ?_ hLD hL
  convert hcl using 1
  abel

theorem frobeniusModel_pow_T0_subset {q : ℕ} (hB : TorsionFixedOfCoprimePowFixed.{u}) (m : FrobeniusModel q k F) (hq : 1 ≤ 2 * q)
    (hfix : ∀ x : PicardZero k F, (2 * q) • x = 0 → m.piP x = x) (b : ℕ) (hb : 0 < b)
    (hbc : b.Coprime (2 * q)) : (m.pow b hb).T0 ⊆ m.T0 := by
  rintro x ⟨hx1, n, hn⟩
  rw [piP_pow] at hx1
  exact ⟨hB (PicardZero k F) m.piP (2 * q) b hq hfix hbc x n hn hx1, n, hn⟩

theorem T0_neg {q : ℕ} (m : FrobeniusModel q k F) {t : PicardZero k F} (ht : t ∈ m.T0) :
    -t ∈ m.T0 := by
  obtain ⟨h1, n, hn⟩ := ht
  exact ⟨by rw [map_neg, h1], n, by rw [smul_neg, hn, neg_zero]⟩

theorem divisor_deg_single_eq (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n : HDiv k F) = n * V.deg := by
  unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp)]

theorem deg_single_sub_single_eq_zero [IsAlgClosed k] (hF : IsFunField k F) (V W : HPlace k F) :
    HDiv.deg (Finsupp.single V 1 - Finsupp.single W 1 : HDiv k F) = 0 := by
  rw [divisor_deg_sub_eq, divisor_deg_single_eq, divisor_deg_single_eq, CPDeg1_all k F hF V,
    CPDeg1_all k F hF W]
  simp

theorem place_eq_of_single_sub_single_principal [IsAlgClosed k] (hF : IsFunField k F) (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    {g : ℤ} (hg : IsGenus k F g) (hN : NoFunctionDegreeLeTwo k F) {V W : HPlace k F}
    (h : Finsupp.single V 1 - Finsupp.single W 1 ∈ Prin k F) : V = W := by
  have hdeg : HDiv.deg (Finsupp.single W (1 : ℤ) : HDiv k F) ≤ 2 := by
    rw [divisor_deg_single_eq, CPDeg1_all k F hF W]; norm_num
  have e := effective_eq_of_deg_le_two_of_sub_mem_prin hU hg hN (Finsupp.single W 1) (Finsupp.single V 1)
    (fun X => by classical rw [Finsupp.single_apply]; split_ifs <;> norm_num)
    (fun X => by classical rw [Finsupp.single_apply]; split_ifs <;> norm_num) hdeg h
  exact ((Finsupp.single_left_injective (one_ne_zero (α := ℤ))) e).symm

theorem exists_map_ne_self_of_constants_pow [IsAlgClosed k] {q : ℕ} (hq : q.Prime) (β : ConstantPreservingAut₃ k F) (κ : ℕ) (hκ : 0 < κ)
    (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))) :
    ∃ x : F, β.σ x ≠ x := by
  have h1 : 1 < q ^ κ := Nat.one_lt_pow hκ.ne' hq.one_lt
  have hlt : (X + C (1 : k)).degree < ((X : k[X]) ^ (q ^ κ)).degree := by
    rw [degree_X_pow, degree_X_add_C]; exact_mod_cast h1
  have hdeg : ((X : k[X]) ^ (q ^ κ) - (X + C 1)).degree = ((q ^ κ : ℕ) : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root ((X : k[X]) ^ (q ^ κ) - (X + C 1))
    (by rw [hdeg]; exact_mod_cast (by omega : q ^ κ ≠ 0))
  refine ⟨algebraMap k F c, ?_⟩
  rw [hβ]
  intro h
  have h2 := (algebraMap k F).injective h
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hc
  have : (1 : k) = 0 := by linear_combination h2 - hc
  exact one_ne_zero this

end

end O
end PadicSections
