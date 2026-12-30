import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.PolynomialVanishing
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness

theorem finite_bad (g : ℝ → ℂ) (hg : Function.Injective g) (p : ℂ[X]) (hp : p ≠ 0) :
    {t : ℝ | p.eval (g t) = 0}.Finite := by
  have hr : {z : ℂ | p.eval z = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun z hz => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hz
  exact hr.preimage hg.injOn

theorem inj_cpow (q : ℕ) (hq : 1 < q) (k : ℝ) (hk : k ≠ 0) :
    Function.Injective (fun t : ℝ => (q : ℂ) ^ (-((k : ℂ) * (t : ℂ)))) := by
  intro a b hab
  have hq0 : (0 : ℝ) < q := by positivity
  have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have h2 := congrArg (fun z : ℂ => Real.log ‖z‖) hab
  have hre : ∀ t : ℝ, (-((k : ℂ) * (t : ℂ))).re = -(k * t) := fun t => by
    simp [Complex.mul_re]
  simp only [Complex.norm_natCast_cpow_of_pos (by omega : 0 < q), hre, Real.log_rpow hq0] at h2
  have : (k * (a - b)) * Real.log q = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hk
    · linarith
  · exact absurd h3 hlq

theorem pol_eq (X Y : ℝ → ℂ) (hX : Function.Injective X) (hY : Function.Injective Y)
    (sl : ℝ → ℤ → ℂ) (d : ℝ → ℂ) (hd : ∀ t, d t ≠ 0) (pa pb ha hb ha' hb' : ℂ[X]) (hpb : pb ≠ 0) (M M' : ℝ)
    (h1 : ∀ t : ℝ, M ≤ t → ∃ J, HasSum (sl t) J ∧
      pa.eval (Y t) * J * hb.eval (X t) = d t * ha.eval (X t) * pb.eval (Y t))
    (h2 : ∀ t : ℝ, M' ≤ t → ∃ J, HasSum (sl t) J ∧
      pa.eval (Y t) * J * hb'.eval (X t) = d t * ha'.eval (X t) * pb.eval (Y t)) :
    ha * hb' = ha' * hb := by
  by_contra hne
  have hD : ha * hb' - ha' * hb ≠ 0 := sub_ne_zero.2 hne
  have f1 := finite_bad X hX _ hD
  have f2 := finite_bad Y hY _ hpb
  have hinf : (Set.Ici (max M M')).Infinite := Set.Ici_infinite _
  obtain ⟨t, ht, hnot⟩ := (hinf.sdiff (f1.union f2)).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  have htM : M ≤ t := le_trans (le_max_left _ _) ht
  have htM' : M' ≤ t := le_trans (le_max_right _ _) ht
  obtain ⟨J, hJ, e1⟩ := h1 t htM
  obtain ⟨J', hJ', e2⟩ := h2 t htM'
  have hJJ : J = J' := hJ.unique hJ'
  subst hJJ
  apply hnot.1
  have key : d t * pb.eval (Y t) * (ha * hb' - ha' * hb).eval (X t) = 0 := by
    simp only [eval_sub, eval_mul]
    linear_combination hb.eval (X t) * e2 - hb'.eval (X t) * e1
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' (hd t)
    · exact absurd h' hnot.2
  · exact h

end ArtinGaloisProofs.LocalDataUniqueness
