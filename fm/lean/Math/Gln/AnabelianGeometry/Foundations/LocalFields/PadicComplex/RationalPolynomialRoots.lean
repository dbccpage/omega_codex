import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Tripod
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.DifferenceOfPowers
noncomputable section
namespace PadicSections.G.SectionDatumSenTheory
open Polynomial

theorem norm_sum_le_of_forall_norm_le_padicComplex {l : ℕ} [Fact l.Prime] {ι' : Type} (s : Finset ι') (g : ι' → ℂ_[l]) (e : ℝ)
    (he : 0 ≤ e) (h : ∀ i ∈ s, ‖g i‖ ≤ e) : ‖∑ i ∈ s, g i‖ ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Dn_A_mprod {l : ℕ} [Fact l.Prime] {α : Type} (s : Multiset α) (f : α → ℂ_[l]) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem Dn_A_nrm {l : ℕ} [Fact l.Prime] (x : ℚ_[l]) : ‖algebraMap ℚ_[l] ℂ_[l] x‖ = ‖x‖ := by
  exact norm_algebraMap' ℂ_[l] x

theorem ringHom_comp_algebraMap_rat_padicComplex {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) :
    ι.comp (algebraMap ℚ Qb) = algebraMap ℚ ℂ_[l] := Subsingleton.elim _ _

theorem Dn_A_root {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (f : ℚ_[l][X]) (hf : f.Monic)
    (y : ℂ_[l]) (hy : aeval y f = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℚ[X], g.Monic ∧ g.natDegree = f.natDegree ∧ ∃ c : Qb, aeval c g = 0 ∧ ‖y - ι c‖ < ε := by
  classical
  set n := f.natDegree with hn
  set B : ℝ := (max 1 ‖y‖) ^ n with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  set δ : ℝ := ε ^ n / (B + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  choose r hr using fun i : ℕ => Padic.rat_dense l (f.coeff i) hδ0
  set p : ℚ[X] := ∑ i : Fin n, C (r i) * X ^ (i : ℕ) with hp
  set g : ℚ[X] := X ^ n + p with hg
  have hgm : g.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hgd : g.natDegree = n := by
    rw [hg, natDegree_add_eq_left_of_degree_lt] <;> simp only [natDegree_X_pow, degree_X_pow]
    exact degree_sum_fin_lt _
  refine ⟨g, hgm, hgd, ?_⟩
  have hval : aeval y g = ∑ i : Fin n, (algebraMap ℚ_[l] ℂ_[l] ((r i : ℚ_[l]) - f.coeff i)) * y ^ (i : ℕ) := by
    have hf' := congrArg (aeval y) hf.as_sum
    rw [hy] at hf'
    have e1 : aeval y g = aeval y g - 0 := (sub_zero _).symm
    rw [e1, hf']
    simp only [hg, hp, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← hn]
    rw [Finset.sum_range (fun i => algebraMap ℚ_[l] ℂ_[l] (f.coeff i) * y ^ i)]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, sub_mul]
    congr 2
    rw [eq_ratCast (algebraMap ℚ ℂ_[l]), map_ratCast]
  have hsmall : ‖aeval y g‖ ≤ δ * B := by
    rw [hval]
    apply norm_sum_le_of_forall_norm_le_padicComplex _ _ _ (by positivity)
    intro i _
    rw [norm_mul, norm_pow, Dn_A_nrm, norm_sub_rev]
    have hyi : ‖y‖ ^ (i : ℕ) ≤ B := by
      rw [hB]
      calc ‖y‖ ^ (i : ℕ) ≤ (max 1 ‖y‖) ^ (i : ℕ) := by gcongr; exact le_max_right _ _
        _ ≤ (max 1 ‖y‖) ^ n := pow_le_pow_right₀ (le_max_left _ _) i.2.le
    exact mul_le_mul (hr i).le hyi (by positivity) hδ0.le
  have hlt : δ * B < ε ^ n := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 < ε ^ n := by positivity
    nlinarith
  set G : Qb[X] := g.map (algebraMap ℚ Qb) with hG
  have hGs : G.Splits := IsAlgClosed.splits _
  have hGm : G.Monic := hgm.map _
  have hGcard : Multiset.card G.roots = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hGs, hG, natDegree_map, hgd]
  have hprod : aeval y g = (G.roots.map fun c => y - ι c).prod := by
    have h1 := Polynomial.Splits.eq_prod_roots_of_monic hGs hGm
    have h2 : aeval y g = eval y (G.map ι) := by
      rw [hG, Polynomial.map_map, ringHom_comp_algebraMap_rat_padicComplex, aeval_def, eval_map]
    rw [h2]
    conv_lhs => rw [h1]
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun c _ => ?_
    simp
  by_contra hcon
  push Not at hcon
  have hall : ∀ x ∈ G.roots.map (fun c => ‖y - ι c‖), ε ≤ x := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
    have hne : G ≠ 0 := hGm.ne_zero
    have hroot : aeval c g = 0 := by
      have := (mem_roots hne).mp hc
      rw [hG, IsRoot, eval_map, ← aeval_def] at this; exact this
    exact hcon c hroot
  have := pow_card_le_multiset_prod₄ _ ε hε.le hall
  rw [Multiset.card_map, hGcard, ← Dn_A_mprod, ← hprod] at this
  linarith

end PadicSections.G.SectionDatumSenTheory
