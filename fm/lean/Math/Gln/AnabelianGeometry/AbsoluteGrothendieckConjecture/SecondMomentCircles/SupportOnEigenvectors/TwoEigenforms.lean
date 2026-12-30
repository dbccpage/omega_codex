import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem e_NN0 (V : Subgroup F) {x : F} (hx : x ∈ V) : x ∈ NN p 0 V := by
  refine ⟨hx, fun lam _ => ?_⟩
  simpa using PadicInt.norm_le_one (lam x)

theorem e_NS0 (V : Subgroup F) : LevelKernelClosure p 0 V = V := by
  apply le_antisymm
  · rw [LevelKernelClosure, Subgroup.closure_le]
    exact fun x hx => hx.1
  · exact fun x hx => Subgroup.subset_closure (e_NN0 p V hx)

theorem e_hom_add {V : Subgroup F} {f g : F → ℤ_[p]} (hf : IsHom p V f) (hg : IsHom p V g) :
    IsHom p V (f + g) := by
  refine ⟨hf.1.add hg.1, fun x hx y hy => ?_⟩
  simp only [Pi.add_apply, hf.2 x hx y hy, hg.2 x hx y hy]
  ring

theorem e_hom_smul {V : Subgroup F} {f : F → ℤ_[p]} (a : ℤ_[p]) (hf : IsHom p V f) :
    IsHom p V (a • f) := by
  refine ⟨hf.1.const_smul a, fun x hx y hy => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hf.2 x hx y hy]
  ring

theorem e_hom_T {V : Subgroup F} (Φ : MulAut F) (hΦ : Continuous Φ) (hK : Keeps Φ V)
    {g : F → ℤ_[p]} (hg : IsHom p V g) :
    IsHom p V (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ g) := by
  show IsHom p V (g ∘ Φ)
  refine ⟨hg.1.comp hΦ.continuousOn (fun x hx => (hK x).mpr hx), fun x hx y hy => ?_⟩
  simp only [Function.comp_apply, map_mul]
  exact hg.2 _ ((hK x).mpr hx) _ ((hK y).mpr hy)

theorem e_hom_aeval {V : Subgroup F} (Φ : MulAut F) (hΦ : Continuous Φ) (hK : Keeps Φ V)
    (q : ℤ_[p][X]) : ∀ g : F → ℤ_[p], IsHom p V g →
      IsHom p V (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ : Module.End ℤ_[p] (F → ℤ_[p])) q g) := by
  induction q using Polynomial.induction_on with
  | C a =>
    intro g hg
    rw [aeval_C, Module.algebraMap_end_apply]
    exact e_hom_smul p a hg
  | add f h hf hh =>
    intro g hg
    rw [map_add, LinearMap.add_apply]
    exact e_hom_add p (hf g hg) (hh g hg)
  | monomial n a ih =>
    intro g hg
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact ih _ (e_hom_T p Φ hΦ hK hg)

theorem e_cont_pow (φ : MulAut F) (hφ : Continuous φ) (n : ℕ) : Continuous (φ ^ n : MulAut F) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    have : ((φ ^ (n + 1) : MulAut F) : F → F) = (φ ^ n : MulAut F) ∘ φ := by
      funext x; rw [pow_succ, MulAut.mul_apply]; rfl
    rw [this]; exact ih.comp hφ

theorem e_lin_apply (Φ : MulAut F) (v : ℤ_[p]) (q : ℤ_[p][X]) (g : F → ℤ_[p]) (x : F) :
    aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ : Module.End ℤ_[p] (F → ℤ_[p])) ((X - C v) * q) g x =
      aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ : Module.End ℤ_[p] (F → ℤ_[p])) q g (Φ x) -
        v * aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ : Module.End ℤ_[p] (F → ℤ_[p])) q g x := by
  rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, Pi.sub_apply, LinearMap.funLeft_apply, Pi.smul_apply,
    smul_eq_mul]

end Group

theorem lagrange_identity_prod_erase [DecidableEq ℤ_[p]] (S : Finset ℤ_[p]) (hS : S.Nonempty) :
    C (∏ v ∈ S, eval v (∏ w ∈ S.erase v, (X - C w))) =
      ∑ v ∈ S, C (∏ v' ∈ S.erase v, eval v' (∏ w ∈ S.erase v', (X - C w))) *
        ∏ w ∈ S.erase v, (X - C w) := by
  apply eq_of_degree_sub_lt_of_eval_finset_eq S
  · have h1 : (C (∏ v ∈ S, eval v (∏ w ∈ S.erase v, (X - C w))) -
        ∑ v ∈ S, C (∏ v' ∈ S.erase v, eval v' (∏ w ∈ S.erase v', (X - C w))) *
          ∏ w ∈ S.erase v, (X - C w)).natDegree ≤ S.card - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
      refine natDegree_sum_le_of_forall_le S _ (fun v hv => ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      refine (Finset.sum_le_sum (fun w _ => natDegree_X_sub_C_le w)).trans ?_
      simp [Finset.card_erase_of_mem hv]
    have h2 : S.card - 1 < S.card := Nat.sub_lt (Finset.card_pos.mpr hS) one_pos
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast lt_of_le_of_lt h1 h2
  · intro x hx
    simp only [eval_C, eval_finsetSum, eval_mul]
    rw [Finset.sum_eq_single x]
    · exact (Finset.prod_erase_mul S _ hx).symm
    · intro v hv hvx
      rw [mul_eq_zero]; right
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hvx, hx⟩) (by simp)
    · intro h; exact absurd hx h

theorem e_cst_ne [DecidableEq ℤ_[p]] (S : Finset ℤ_[p]) :
    (∏ v ∈ S, eval v (∏ w ∈ S.erase v, (X - C w))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro v _
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hw))


theorem eig_thm {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (φ : MulAut F) (hφ : Continuous φ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (hO : HasPrincipalUnitEigenvalues p φ V) (d : F) (hd : d ∈ V)
    (hne : ¬ ∃ (j : ℕ) (u : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
      ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j : MulAut F) d) = u * lam d) :
    ∃ (j : ℕ) (lam lam' : F → ℤ_[p]) (u u' : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
      IsHom p V lam ∧ IsHom p V lam' ∧
      (∀ x ∈ V, lam ((φ ^ p ^ j : MulAut F) x) = u * lam x) ∧
      (∀ x ∈ V, lam' ((φ ^ p ^ j : MulAut F) x) = u' * lam' x) ∧
      u ∈ U2 p ∧ u' ∈ U2 p ∧ u ≠ u' ∧ lam d ≠ 0 ∧ lam' d ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := hO
  obtain ⟨hK, S, hSU, hP⟩ := hc 0
  rw [zero_add] at hK hP
  rw [e_NS0] at hP
  set Φ : MulAut F := φ ^ p ^ c with hΦdef
  have hΦc : Continuous Φ := e_cont_pow φ hφ _
  set T : Module.End ℤ_[p] (F → ℤ_[p]) := LinearMap.funLeft ℤ_[p] ℤ_[p] Φ with hT
  have hP' : ∀ lam, IsHom p V lam → ∀ x ∈ V, aeval T (∏ v ∈ S, (X - C v)) lam x = 0 :=
    fun lam hl x hx => hP lam hl x (e_NN0 p V hx)
  have heig : ∀ v ∈ S, ∀ lam, IsHom p V lam → ∀ x ∈ V,
      aeval T (∏ w ∈ S.erase v, (X - C w)) lam (Φ x) = v * aeval T (∏ w ∈ S.erase v, (X - C w)) lam x := by
    intro v hv lam hl x hx
    have h := hP' lam hl x hx
    have e : ∏ v ∈ S, (X - C v) = (X - C v) * (∏ w ∈ S.erase v, (X - C w)) :=
      (Finset.mul_prod_erase S (fun w => X - C w) hv).symm
    rw [e, hT, e_lin_apply] at h
    exact sub_eq_zero.mp h
  have hhom : ∀ (q : ℤ_[p][X]) lam, IsHom p V lam → IsHom p V (aeval T q lam) :=
    fun q lam hl => e_hom_aeval p Φ hΦc hK q lam hl
  by_contra hcon
  apply hne
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨c, 0, hK, fun lam hl => ?_⟩
    have h0 : ∀ x ∈ V, lam x = 0 := fun x hx => by simpa [hS] using hP' lam hl x hx
    rw [h0 _ ((hK d).mpr hd), h0 d hd, mul_zero]
  · have hpair : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → ∀ lam lam', IsHom p V lam → IsHom p V lam' →
        aeval T (∏ w ∈ S.erase v, (X - C w)) lam d ≠ 0 → aeval T (∏ w ∈ S.erase v', (X - C w)) lam' d ≠ 0 → False := by
      intro v hv v' hv' hvv lam lam' hl hl' h1 h2
      exact hcon ⟨c, _, _, v, v', hK, hhom _ lam hl, hhom _ lam' hl', heig v hv lam hl,
        heig v' hv' lam' hl', hSU v hv, hSU v' hv', hvv, h1, h2⟩
    obtain ⟨u0, hu0⟩ : ∃ u0 : ℤ_[p], ∀ v ∈ S, v ≠ u0 → ∀ lam, IsHom p V lam →
        aeval T (∏ w ∈ S.erase v, (X - C w)) lam d = 0 := by
      by_cases hex : ∃ v ∈ S, ∃ lam, IsHom p V lam ∧ aeval T (∏ w ∈ S.erase v, (X - C w)) lam d ≠ 0
      · obtain ⟨v0, hv0, lam0, hl0, h0⟩ := hex
        exact ⟨v0, fun v hv hvv lam hl => by_contra fun h =>
          hpair v0 hv0 v hv (Ne.symm hvv) lam0 lam hl0 hl h0 h⟩
      · refine ⟨0, fun v hv _ lam hl => ?_⟩
        by_contra h
        exact hex ⟨v, hv, lam, hl, h⟩
    refine ⟨c, u0, hK, fun lam hl => ?_⟩
    have hL : ∀ x, (∏ v ∈ S, eval v (∏ w ∈ S.erase v, (X - C w))) * lam x = ∑ v ∈ S, (∏ v' ∈ S.erase v, eval v' (∏ w ∈ S.erase v', (X - C w))) * aeval T (∏ w ∈ S.erase v, (X - C w)) lam x := by
      intro x
      have h := congrArg (fun q => aeval T q lam x) (lagrange_identity_prod_erase p S hS)
      simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, map_mul, aeval_C,
        Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h
    apply mul_left_cancel₀ (e_cst_ne p S)
    rw [hL, mul_left_comm, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [heig v hv lam hl d hd]
    by_cases h : v = u0
    · subst h; ring
    · rw [hu0 v hv h lam hl]; ring

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
