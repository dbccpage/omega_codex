import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_gam
open GeneralLinearForms.SelbergMembership

def g (u : ℂ) : ℂ := (Gammaℝ u)⁻¹
def dl (u : ℂ) : ℕ := if Gammaℝ u = 0 then 1 else 0
def n (A : Multiset ℂ) (s : ℂ) : ℕ := (A.map fun a => dl (s + a)).sum
def cg (C : Multiset ℂ) (s : ℂ) : ℂ := conj (ig C (1 - conj s))

lemma hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

lemma g_rec (u : ℂ) : g u = u / (2 * Real.pi) * g (u + 2) := by
  unfold g
  by_cases h : u = 0
  · subst h
    have : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
    simp [this]
  · rw [Gammaℝ_add_two h]
    have := hpi
    by_cases h2 : Gammaℝ u = 0
    · simp [h2]
    · field_simp

lemma G_conj (u : ℂ) : Gammaℝ (conj u) = conj (Gammaℝ u) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  have h : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  have := Complex.cpow_conj (Real.pi : ℂ) (-u / 2) h
  rw [conj_ofReal] at this
  rw [← this]; simp [map_ofNat]

lemma g_conj (u : ℂ) : conj (g u) = g (conj u) := by unfold g; rw [G_conj, map_inv₀]
lemma gammaAuxiliary_conj (u : ℂ) : dl (conj u) = dl u := by unfold dl; simp [G_conj]
lemma g_diff : Differentiable ℂ g := differentiable_Gammaℝ_inv
lemma dl_eq_zero_of_re_pos {u : ℂ} (h : 0 < u.re) : dl u = 0 := by simp [dl, Gammaℝ_ne_zero_of_re_pos h]

lemma dl_eq_dl_add_two_add_ite (u : ℂ) : dl u = dl (u + 2) + if u = 0 then 1 else 0 := by
  by_cases h : u = 0
  · subst h
    have : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
    rw [dl_eq_zero_of_re_pos (u := 0 + 2) (by simp)]; simp [dl, this]
  · unfold dl
    rw [Gammaℝ_add_two h]
    simp [h, Real.pi_ne_zero]

lemma analyticOrderAt_eq_zero_of_gammaReal_ne_zero (u : ℂ) (h : Gammaℝ u ≠ 0) : analyticOrderAt g u = 0 := by
  rw [(g_diff.analyticAt u).analyticOrderAt_eq_zero]; exact inv_ne_zero h

lemma ord_sh (f : ℂ → ℂ) (c s : ℂ) : analyticOrderAt (fun z => f (z + c)) s = analyticOrderAt f (s + c) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun z => z + c) (by fun_prop) (by simp)

lemma analyticOrderAt_comp_one_sub₃ (f : ℂ → ℂ) (s : ℂ) : analyticOrderAt (fun z => f (1 - z)) s = analyticOrderAt f (1 - s) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun z => 1 - z) (by fun_prop) (by simp)

lemma ord_rec (u : ℂ) : analyticOrderAt g u = analyticOrderAt g (u + 2) + if u = 0 then 1 else 0 := by
  have e : g = (fun z : ℂ => z / (2 * Real.pi)) * fun z => g (z + 2) := by
    funext z; exact g_rec z
  have a1 : AnalyticAt ℂ (fun z : ℂ => z / (2 * Real.pi)) u := by fun_prop
  have a2 : AnalyticAt ℂ (fun z => g (z + 2)) u := (g_diff.comp (differentiable_id.add_const 2)).analyticAt u
  have := hpi
  conv_lhs => rw [e]
  rw [analyticOrderAt_mul a1 a2, ord_sh, add_comm]
  congr 1
  split_ifs with h
  · exact a1.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [h]) (by simp [Real.pi_ne_zero])
  · rw [a1.analyticOrderAt_eq_zero]; simp [h, Real.pi_ne_zero]

lemma ord_g (u : ℂ) : analyticOrderAt g u = dl u := by
  have key : ∀ j : ℕ, ∀ u : ℂ, 0 < u.re + 2 * j → analyticOrderAt g u = dl u := by
    intro j
    induction j with
    | zero => intro u h; rw [dl_eq_zero_of_re_pos (by simpa using h), analyticOrderAt_eq_zero_of_gammaReal_ne_zero u (Gammaℝ_ne_zero_of_re_pos (by simpa using h))]; simp
    | succ j ih =>
      intro u h
      rw [ord_rec, dl_eq_dl_add_two_add_ite u, ih (u + 2) (by simp at h ⊢; linarith)]
      split_ifs <;> simp
  obtain ⟨j, hj⟩ := exists_nat_gt (|u.re|)
  exact key j u (by have := neg_abs_le u.re; have := abs_nonneg u.re; linarith)

lemma invGammaProd_cons (a : ℂ) (A : Multiset ℂ) (s : ℂ) : ig (a ::ₘ A) s = g (s + a) * ig A s := by simp [ig, g]
lemma n_cons (a : ℂ) (A : Multiset ℂ) (s : ℂ) : n (a ::ₘ A) s = dl (s + a) + n A s := by simp [n]

lemma differentiable_invGammaProd (A : Multiset ℂ) : Differentiable ℂ (ig A) := by
  induction A using Multiset.induction_on with
  | empty => unfold ig; simp
  | cons a A ih =>
    have : ig (a ::ₘ A) = fun s => g (s + a) * ig A s := funext (invGammaProd_cons a A)
    rw [this]; exact (g_diff.comp (differentiable_id.add_const a)).mul ih

lemma analyticOrderAt_invGammaProd (A : Multiset ℂ) (s : ℂ) : analyticOrderAt (ig A) s = n A s := by
  induction A using Multiset.induction_on with
  | empty =>
    have : ig 0 = fun _ => (1 : ℂ) := by funext s; simp [ig]
    rw [this]; simp [n, analyticOrderAt_eq_zero]
  | cons a A ih =>
    have : ig (a ::ₘ A) = (fun s => g (s + a)) * ig A := funext (invGammaProd_cons a A)
    have a1 : AnalyticAt ℂ (fun s => g (s + a)) s := (g_diff.comp (differentiable_id.add_const a)).analyticAt s
    rw [this, analyticOrderAt_mul a1 ((differentiable_invGammaProd A).analyticAt s), ih, n_cons, ord_sh g a s, ord_g]; simp

lemma invGammaProd_ne_zero (A : Multiset ℂ) : ig A ≠ 0 := by
  intro h
  have := analyticOrderAt_invGammaProd A 0
  have h2 : analyticOrderAt (ig A) 0 = ⊤ := analyticOrderAt_eq_top.2 (Eventually.of_forall fun z => congrFun h z)
  rw [h2] at this
  exact absurd this (by simp)

lemma conj_invGammaProd (A : Multiset ℂ) (s : ℂ) : conj (ig A s) = ig (A.map conj) (conj s) := by
  induction A using Multiset.induction_on with
  | empty => simp [ig]
  | cons a A ih => rw [Multiset.map_cons, invGammaProd_cons, invGammaProd_cons, map_mul, ih, g_conj, map_add]

lemma n_conj (A : Multiset ℂ) (s : ℂ) : n (A.map conj) (conj s) = n A s := by
  induction A using Multiset.induction_on with
  | empty => simp [n]
  | cons a A ih => rw [Multiset.map_cons, n_cons, n_cons, ih, ← map_add, gammaAuxiliary_conj]

lemma cg_eq (C : Multiset ℂ) : cg C = fun s => ig (C.map conj) (1 - s) := by
  funext s; simp [cg, conj_invGammaProd]

lemma cg_diff (C : Multiset ℂ) : Differentiable ℂ (cg C) := by
  rw [cg_eq]; exact (differentiable_invGammaProd _).comp (by fun_prop)

lemma ord_cg (C : Multiset ℂ) (s : ℂ) : analyticOrderAt (cg C) s = n C (1 - conj s) := by
  rw [cg_eq, analyticOrderAt_comp_one_sub₃, analyticOrderAt_invGammaProd, ← n_conj C]; simp

lemma eq_of_mul_entire_eq_of_continuous {f p q : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (hp : Continuous p) (hq : Continuous q)
    (e : ∀ s, p s * f s = q s * f s) (s : ℂ) : p s = q s :=
  FiniteOrderEntire.cancel p q f (s.re - 1) hf h0 hp.continuousOn hq.continuousOn (fun s _ => e s) s (by linarith)

end GeneralLinearForms.Proofs₂.SelbergMembership_gam
