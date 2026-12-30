import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical Real

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
namespace Exp

def dets {s : ℕ} (n : Fin s → ℕ) : Param (UnitaryGroupProduct n) 1 where
  toFun U := ⟨diagonal fun _ => ∏ i, (U i).val.det, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr; ext
    rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (det_of_mem_unitary (U i).2).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' U V := Subtype.ext (by simp [Finset.prod_mul_distrib])
  continuous_toFun := Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_finsetProd _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).matrix_det)) _

theorem roots_diagonal {n : ℕ} (d : Fin n → ℂ) : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d), Multiset.map_map]; rfl

theorem roots_dets {s : ℕ} {n : Fin s → ℕ} (U : UnitaryGroupProduct n) : (dets n U).val.charpoly.roots = {(∑ i, (U i).val.charpoly.roots).prod} := by
  rw [Multiset.prod_sum]
  simp only [← det_eq_prod_roots_charpoly]
  exact roots_diagonal _

theorem exists_unitary {n : ℕ} (a : Multiset ℂ) (c : a.card = n) (h : ∀ z ∈ a, ‖z‖ = 1) : ∃ U : unitaryGroup (Fin n) ℂ, U.val.charpoly.roots = a := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, l = a := Quot.exists_rep a
  obtain rfl : l.length = n := c
  refine ⟨⟨diagonal l.get, ?_⟩, (roots_diagonal _).trans ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr; ext i
    rw [Pi.star_apply, star_def, mul_conj, normSq_eq_norm_sq, h _ (List.get_mem l i)]; simp
  · exact (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))

theorem norm_ex (z ζ : ℂ) : ‖ex z ζ‖ = 1 := by
  have := norm_exp_ofReal_mul_I (2 * (z.re * ζ.im - z.im * ζ.re))
  push_cast at this; exact this

theorem ex_pos : ex (1 / 2) (π / 2 * I) = I := by
  rw [ex, ← exp_pi_div_two_mul_I]; congr 1; simp
theorem ex_neg : ex (-(1 / 2)) (π / 2 * I) = -I := by
  rw [ex, ← exp_neg_pi_div_two_mul_I]; congr 1; simp; ring

end Exp
open GeneralLinearForms.Examples₂.Exp

theorem s_exp (K : Type) [Field K] [NumberField K] (h8 : St_const K) : St_exp K := by
  rintro H Y t τ _ ⟨u, s⟩ ⟨l, hl, rfl⟩ w
  obtain ⟨⟨θ, -, θs, θi⟩, -⟩ := h8
  simp only [u _, ofReal_zero, add_zero, Multiset.map_id'] at w ⊢
  replace s : ∀ᶠ v in cofinite, ∃ b : Fin Y.r → Multiset ℂ, (∀ i, Sat v (Y.f i).φ (b i)) ∧ two (t v) 1 = ∑ i, b i := by
    filter_upwards [s] with v ⟨b, h, e⟩
    exact ⟨b, h, by simpa [u _] using e⟩
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have cl i := Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (hl i)
  have rk : Y.rank = 2 := by
    obtain ⟨v, b, h, e⟩ := s.exists
    rw [← card_two (t v) 1, e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).1.symm
  have hw : ∀ z ∈ ∑ i, l i, z = 1 / 2 ∨ z = -(1 / 2) := fun z hz => by
    obtain ⟨h, le, rfl⟩ := w z hz
    interval_cases h
    · right; norm_num
    · left; norm_num
  refine ⟨rk, ?_, fun hτ => ?_⟩
  · choose U hU using fun i => exists_unitary ((l i).map (ex · (π / 2 * I))) (by rw [Multiset.card_map, cl]) fun z hz => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hz; exact norm_ex ..
    have := H Y.r Y.f (fun i => s.mono fun v ⟨b, h, _⟩ => ⟨_, h i⟩) 1 (dets _) ⟨1, fun _ => θ, 0⟩ (s.mono fun v ⟨b, h, e⟩ V hV => ⟨fun _ => {1}, fun _ => θs v, by
      rw [roots_dets, Finset.sum_congr rfl fun i _ => satake_uniqueness K _ v _ _ (hV i) (h i), ← e, prod_two]; simp⟩)
      τ l {0} hl ⟨fun _ => {0}, fun _ => θi τ, by simp⟩ _ U hU
    rw [roots_dets, Finset.sum_congr rfl fun i _ => hU i, ← (show (∑ i, l i).map _ = ∑ i, (l i).map _ from map_sum (Multiset.mapAddMonoidHom _) l _)] at this
    obtain ⟨x, y, e⟩ := Multiset.card_eq_two.1 (show (∑ i, l i).card = 2 by rw [← rk, Multiset.card_sum]; exact Finset.sum_congr rfl fun i _ => cl i)
    rw [e] at this hw ⊢
    have z : ex 0 (π / 2 * I) = 1 := by simp [ex]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, z, Multiset.singleton_inj] at this
    rcases hw x (by simp) with rfl | rfl <;> rcases hw y (by simp) with rfl | rfl
    · rw [ex_pos, I_mul_I] at this; norm_num at this
    · rfl
    · exact Multiset.pair_comm ..
    · rw [ex_neg, neg_mul_neg, I_mul_I] at this; norm_num at this
  · have two_le (i) : 2 ≤ (Y.f i).n := by
      by_contra h
      obtain ⟨z, e⟩ := Multiset.card_eq_one.1 ((cl i).trans (show (Y.f i).n = 1 by have := (Y.f i).pos; omega))
      have := s_ExactTransfers_St_trI K _ τ _ _ (hl i) (by rw [ComplexEmbedding.isReal_iff.1 hτ]; exact hl i)
      rw [e] at this
      rcases hw z (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by simp [e]⟩) with rfl | rfl <;> norm_num at this
    have a := Finset.card_nsmul_le_sum Finset.univ _ 2 fun i _ => two_le i
    rw [← RealIsobaricSum.rank, rk] at a
    have : Y.r ≠ 0 := fun z => by
      have : IsEmpty (Fin Y.r) := by rw [z]; infer_instance
      simp [RealIsobaricSum.rank] at rk
    simp at a; omega

end GeneralLinearForms.Examples₂
