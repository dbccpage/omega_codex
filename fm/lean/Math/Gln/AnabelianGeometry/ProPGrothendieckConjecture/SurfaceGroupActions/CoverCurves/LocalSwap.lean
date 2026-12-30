import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch MvPolynomial

theorem rad_loc {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {f g : M.F}
    (hg : g ≠ 0) (hg0 : formOrder₂ P g = 0) (hf : f = 0 ∨ 0 ≤ formOrder₂ P f) :
    ∃ c : k, f - c • g = 0 ∨ 0 < formOrder₂ P (f - c • g) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm P
  have hd := dx_ne_zero_of_uniformiser P ht
  rw [ordw_eq_ord_div_dx_uniformizer P ht] at hg0 hf
  obtain ⟨c, hc⟩ := ord_value P (f := f / dx k M.F t) (g := g / dx k M.F t) (n := 0) (div_ne_zero hg hd) hg0
    (hf.imp (fun h => by simp [h]) id)
  refine ⟨c, ?_⟩
  rw [ordw_eq_ord_div_dx_uniformizer P ht]
  have e : f / dx k M.F t - c • (g / dx k M.F t) = (f - c • g) / dx k M.F t := by
    rw [sub_div, smul_div_assoc]
  rw [e] at hc
  rcases hc with h | h
  · left
    rwa [div_eq_zero_iff, or_iff_left hd] at h
  · right
    omega

theorem rad_hom {k : Type} [Field k] {h : ℕ} (F : MvPolynomial (Fin h ⊕ Fin h) k) (hF : IsSymmetricBihomogeneous (2 * h - 2) F) :
    F.IsHomogeneous (4 * h - 4) := by
  intro d hd
  have hw := hF.2.1 hd
  have key : (Finsupp.weight (Sum.elim (fun _ : Fin h => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
      (Finsupp.weight (Sum.elim (fun _ : Fin h => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2 = Finsupp.weight 1 d := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i <;> simp
  rw [← key, hw]
  dsimp only
  omega


theorem rad_tr {k : Type} [Field k] [CharZero k] {h : ℕ} (F : MvPolynomial (Fin h ⊕ Fin h) k) (w : Fin h → k)
    (hw : ∀ a b, eval (Sum.elim (a + w) b) F = eval (Sum.elim a b) F) (a b : Fin h → k) (t : k) :
    eval (Sum.elim (a + t • w) b) F = eval (Sum.elim a b) F := by
  have hN : ∀ n : ℕ, eval (Sum.elim (a + (n : k) • w) b) F = eval (Sum.elim a b) F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hw, ih]
  set Q : Polynomial k := MvPolynomial.aeval (Sum.elim (fun i => Polynomial.C (a i) + Polynomial.C (w i) * Polynomial.X)
    (fun i => Polynomial.C (b i))) F - Polynomial.C (eval (Sum.elim a b) F) with hQ
  have hev : ∀ s : k, Q.eval s = eval (Sum.elim (a + s • w) b) F - eval (Sum.elim a b) F := by
    intro s
    rw [hQ, Polynomial.eval_sub, Polynomial.eval_C, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 1
    rw [← MvPolynomial.coe_aeval_eq_eval]
    refine congrArg (fun g => (MvPolynomial.aeval g) F) (funext fun i => ?_)
    cases i
    · simp only [Sum.elim_inl, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · simp only [Sum.elim_inr, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have h0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q (Set.Infinite.mono ?_ (Set.infinite_range_of_injective Nat.cast_injective))
    rintro x ⟨n, rfl⟩
    change Polynomial.IsRoot Q (n : k)
    rw [Polynomial.IsRoot.def, hev, hN, sub_self]
  have := hev t
  rw [h0, Polynomial.eval_zero] at this
  exact (sub_eq_zero.mp this.symm)

theorem eval_elim_swap_of_rename_swap {k : Type} [Field k] {h : ℕ} (F : MvPolynomial (Fin h ⊕ Fin h) k) (hF : MvPolynomial.rename Sum.swap F = F)
    (a b : Fin h → k) : eval (Sum.elim a b) F = eval (Sum.elim b a) F := by
  conv_lhs => rw [← hF]
  rw [MvPolynomial.eval_rename]
  congr 2
  funext i
  cases i <;> rfl


theorem rad_of_nrm_gen : FunctionAndNormValues₂ → DualisingSheafSections → ChowFormNoRadical := by
  intro _ _ k _ _ _ X h ω _ _ hh hB _ F hF
  refine ⟨rad_hom F hF.1, by omega, hF.1.1, ?_⟩
  intro w hw
  by_contra hw0
  have hS := eval_elim_swap_of_rename_swap F hF.1.2.2
  have hT := rad_tr F w hw
  obtain ⟨x, hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hF.1.1 (MvPolynomial.funext fun x => by simp [hc x])
  set a : Fin h → k := x ∘ Sum.inl
  set b : Fin h → k := x ∘ Sum.inr
  have hab : eval (Sum.elim a b) F ≠ 0 := by rwa [Sum.elim_comp_inl_inr]
  obtain ⟨v, hv⟩ : ∃ v, (∑ j, w j • ω j) v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw0 (funext fun j => Fintype.linearIndependent_iff.mp hB.1 w (funext hc) j)
  have hfin : ((Function.support fun P : Place k (X.C v).F => formOrder₂ P ((∑ j, w j • ω j) v)) ∪
      (fun P : (X.C v).FunctionFieldPlace => (⟨v, P⟩ : X.Pt)) ⁻¹' Set.range X.nd).Finite :=
    (finite_support_ordw _).union ((Set.finite_range X.nd).preimage (sigma_mk_injective (β := fun u : X.V => (X.C u).FunctionFieldPlace) (i := v)).injOn)
  have : Infinite (Place k (X.C v).F) := infinite_places
  obtain ⟨P, hP⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Function.mem_support, not_or, not_not, Set.mem_preimage] at hP
  have hW : ∀ c : Fin h → k, (∑ j, c j • ω j) ∈ X.W := fun c => by
    rw [← hB.2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hZ : ∀ c : Fin h → k, ∃ t : k, NodalCurve.NodalVanishesAt (∑ j, (c + t • w) j • ω j) ⟨v, P⟩ := by
    intro c
    have hf := (hW c).1 ⟨v, P⟩
    simp only [NodalCurve.lo, if_neg hP.2, add_zero] at hf
    obtain ⟨t, ht⟩ := rad_loc P hv hP.1 hf
    refine ⟨-t, ?_⟩
    have e : (∑ j, (c + (-t) • w) j • ω j) v = (∑ j, c j • ω j) v - t • (∑ j, w j • ω j) v := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, add_smul, neg_smul, smul_assoc, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.sum_apply, Finset.smul_sum, sub_eq_add_neg]
    unfold NodalCurve.NodalVanishesAt NodalCurve.lo
    simp only [if_neg hP.2, add_zero]
    rw [e]
    exact ht
  obtain ⟨t, ht⟩ := hZ a
  obtain ⟨s, hs⟩ := hZ b
  have h0 := (hF.2.1 (a + t • w) (b + s • w)).mpr ⟨_, ht, hs⟩
  unfold e2 at h0
  rw [hS, hT b, hS, hT a] at h0
  exact hab h0

end ProPGrothendieck.NodalCurveReduction
