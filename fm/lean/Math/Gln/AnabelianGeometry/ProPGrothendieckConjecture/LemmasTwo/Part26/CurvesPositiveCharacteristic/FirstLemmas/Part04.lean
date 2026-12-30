import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ClassGroupPTorsion.C Finset
theorem eq_zero_of_no_prime_field_relation {p r : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] (σ : k →+* k) (s : ∀ a, σ a = a → a ^ p = a) (N : Submodule k (Fin r → k)) (st : ∀ c ∈ N, σ ∘ c ∈ N)
    (h : ∀ c : Fin r → ℕ, (fun i => (c i : k)) ∈ N → ∀ i, p ∣ c i) (c) (m : c ∈ N) : c = 0 := by
  classical
  induction e : #{i | c i ≠ 0} using Nat.strong_induction_on generalizing c with | _ n ih => ?_
  refine funext fun i => by_contra fun o : c i ≠ 0 => ?_
  have a := N.smul_mem (c i)⁻¹ m
  have b := ih _ (e ▸ card_lt_card ⟨fun j u => by_contra fun v => by simp_all, fun u => by simpa [o] using @u i⟩) _ (sub_mem (st _ a) a) rfl
  choose z hz using fun j => show ∃ z : ZMod p, ZMod.castHom dvd_rfl k z = ((c i)⁻¹ • c) j from
    (ZMod.fieldRange_castHom_eq_bot p (K := k)).ge ((Subfield.mem_bot_iff_pow_eq_self k p).2 (s _ (sub_eq_zero.1 (congrFun b j))))
  have y (j) : ((z j).val : k) = ((c i)⁻¹ • c) j := by simp [← hz]
  simpa [o] using (y i).symm.trans ((CharP.cast_eq_zero_iff k p _).2 (h _ (funext y ▸ a) i))
theorem logarithmicFormsIndependent_of (hs : HS) (ca : OperatorOnForms) : LogarithmicFormsIndependent := by
  intro p _ k _ _ _ Y d x dx r f h
  obtain ⟨⟨t, a⟩, ⟨K, b⟩, -⟩ := hs p k Y d x dx
  obtain ⟨g, e⟩ := riemann (k := k) (F := Y.F)
  lift g to ℕ using isGenus_nonneg e
  obtain ⟨c, u, -⟩ := ca p k Y d x dx g t K e a b
  have q := frobeniusEquiv_symm_pow_p k p
  refine Fintype.linearIndependent_iff.2 fun l o => congrFun (eq_zero_of_no_prime_field_relation (frobeniusEquiv k p).symm (fun a o => (congrArg (· ^ p) o).symm.trans (q a)) (Fintype.linearCombination k fun i => d (f i) / f i).ker (fun l o => ?_) (fun l o => h l ?_) l o)
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at o ⊢
    refine .trans (sum_congr rfl fun i _ => ?_) ((map_sum c ..).symm.trans ((congrArg c o).trans c.map_zero))
    rw [← congrArg (fun a => c (a • _)) (q (l i)), Algebra.smul_def (_ ^ p), map_pow, (u _).2.1, (u _).2.2.2.1.2 ⟨_, rfl⟩, Algebra.smul_def]; rfl
  simpa [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul] using o
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
