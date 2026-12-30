import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.IntegralWeakLimit
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section pairs
variable {F : Type} [Field F] [NumberField F]

theorem conv_sub' {a c : Dat F} (ha : Conv a) (hc : Conv c) : Conv (a - c) := by
  have h := ArtinGaloisProofs.StrongMultiplicityOnePairs.conv_sum ![a, c] ![1, -1] (fun i => by fin_cases i <;> simpa)
  refine conv_of_agreeAtPositivePowers (fun v m _ => ?_) h
  simp [Fin.sum_univ_two, sub_eq_add_neg]

theorem conv_add' {a c : Dat F} (ha : Conv a) (hc : Conv c) : Conv (a + c) := by
  have h := ArtinGaloisProofs.StrongMultiplicityOnePairs.conv_sum ![a, c] ![1, 1] (fun i => by fin_cases i <;> simpa)
  refine conv_of_agreeAtPositivePowers (fun v m _ => ?_) h
  simp [Fin.sum_univ_two]

theorem conv_zero' : Conv (0 : Dat F) := fin_zero.1

theorem pair_sub_left {a c b : Dat F} {α β : ℂ} (h1 : Pair a b α) (h2 : Pair c b β) : Pair (a - c) b (α - β) := by
  refine ⟨conv_sub' h1.1 h2.1, h1.2.1, (h1.2.2.sub h2.2.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← sub_div]; congr 1
  unfold Z
  rw [← (summable_term h1.1 h1.2.1 (pt_re x hx)).tsum_sub (summable_term h2.1 h2.2.1 (pt_re x hx))]
  refine tsum_congr fun p => ?_
  simp only [term, Pi.sub_apply]; ring

theorem pair_add_left {a c b : Dat F} {α β : ℂ} (h1 : Pair a b α) (h2 : Pair c b β) : Pair (a + c) b (α + β) := by
  refine ⟨conv_add' h1.1 h2.1, h1.2.1, (h1.2.2.add h2.2.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← add_div]; congr 1
  unfold Z
  rw [← (summable_term h1.1 h1.2.1 (pt_re x hx)).tsum_add (summable_term h2.1 h2.2.1 (pt_re x hx))]
  refine tsum_congr fun p => ?_
  simp only [term, Pi.add_apply]; ring

theorem pair_zero_left {b : Dat F} (hb : Conv b) : Pair 0 b 0 := by
  refine ⟨conv_zero', hb, tendsto_const_nhds.congr fun x => ?_⟩
  simp [Z, term_zero]

theorem Z_swap (a b : Dat F) (x : ℝ) : Z b a x = star (Z a b x) := by
  simp only [Z, tsum_star]
  refine tsum_congr fun p => ?_
  have hq := qpos p.1
  have e : ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + (x : ℂ)))) =
      (((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + x)) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow hq.le]
    rfl
  rw [term, term, e, star_div₀, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem pair_swap {a b : Dat F} {α : ℂ} (h : Pair a b α) : Pair b a (star α) := by
  refine ⟨h.2.1, h.1, (h.2.2.star).congr fun x => ?_⟩
  rw [Z_swap a b x, star_div₀]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]

theorem pair_list_left {L : List (RamanujanSelberg.Form F)} {b : Dat F} (hb : Conv b) (h : ∀ f ∈ L, ∃ α, Pair (cuspFormDatum f) b α) :
    ∃ α, Pair (dL L) b α := by
  induction L with
  | nil => exact ⟨0, pair_zero_left hb⟩
  | cons f L ih =>
    obtain ⟨α, hα⟩ := h f (List.mem_cons_self ..)
    obtain ⟨β, hβ⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    rw [listDatum_cons]; exact ⟨_, pair_add_left hα hβ⟩

end pairs
end ArtinGaloisProofs.e_core
