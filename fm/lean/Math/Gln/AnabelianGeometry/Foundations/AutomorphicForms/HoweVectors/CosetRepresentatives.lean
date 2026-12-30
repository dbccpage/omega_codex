import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.WhittakerOnTorus
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.EigenformProjection
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem torus_exponent_sum_eq_zero_and_mem_Icc {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {H : Subgroup (GL (Fin k) K)} {m : ℤ}
    (hb : ∀ h ∈ H, ∀ i j, V.1.valuation (h.val i j) ≤ V.1.valuation (π : K) ^ (-m)) {a : Fin k → ℤ} {x n h : GL (Fin k) K}
    (hx : x ∈ Kx k V) (hh : h ∈ H) (hn : Lo.Up n) (e : Lo.pw π a * x = n * h) :
    ∑ i, a i = 0 ∧ ∀ i, a i ∈ Set.Icc (m - k * m) m := by
  have an := strictAnti_valuation_zpow_of_isUnif hπ
  have p0 : V.1.valuation (π : K) ≠ 0 := by simp
  have hd : ∀ h ∈ H, V.1.valuation h.val.det ≤ V.1.valuation (π : K) ^ (-m * k) := fun h hh => by
    rw [Matrix.det_apply]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    have : V.1.valuation (∏ i, h.val (σ i) i) ≤ V.1.valuation (π : K) ^ (-m * k) := by
      rw [map_prod, zpow_mul, zpow_natCast]
      simpa using Finset.prod_le_pow_card Finset.univ (fun i => V.1.valuation (h.val (σ i) i)) _ fun i _ => hb h hh (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with q | q <;> rw [q]
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, Valuation.map_neg]
  have dn : n.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun p q h => by
      have h' : q < p := h
      rw [hn p q h'.le, if_neg h'.ne'])]
    exact Finset.prod_eq_one fun p _ => by rw [hn p p le_rfl, if_pos rfl]
  have dh : V.1.valuation h.val.det = V.1.valuation (π : K) ^ ∑ i, a i := by
    have := congrArg (fun g : GL (Fin k) K => V.1.valuation g.val.det) e
    simp only [Units.val_mul, Matrix.det_mul, map_mul, dn, valuation_det_eq_one_of_mem_Kx hx, map_one, mul_one, one_mul] at this
    rw [← this, ← map_zpow₀]
    congr 1
    show (Matrix.diagonal fun i => (π : K) ^ a i).det = _
    rw [Matrix.det_diagonal]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ π.ne_zero]
  have s0 : ∑ i, a i = 0 := by
    have all : ∀ r : ℤ, -m * k ≤ (∑ i, a i) * r := fun r => by
      have := hd _ (zpow_mem hh r)
      have q : (h ^ r).val.det = h.val.det ^ r := by
        have := congrArg Units.val (map_zpow Matrix.GeneralLinearGroup.det h r)
        rw [Units.val_zpow_eq_zpow_val] at this
        exact this
      rw [q, map_zpow₀, dh, ← zpow_mul] at this
      exact an.le_iff_ge.1 this
    generalize ∑ i, a i = s at all
    generalize -m * k = c at all
    have c0 := all 0
    by_contra q
    have := all (s * (c - 1))
    have : 1 ≤ s * s := mul_self_pos.2 q
    nlinarith
  have up : ∀ i, a i ≤ m := fun i => by
    have e' : x * h⁻¹ = (Lo.pw π a)⁻¹ * n := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e]; simp
    have q : (x.val * h⁻¹.val) i i = (π : K) ^ (-a i) := by
      rw [← Units.val_mul, e', Units.val_mul]
      show (Matrix.diagonal (fun i => (π : K) ^ (-a i)) * n.val) i i = _
      rw [Matrix.diagonal_mul, hn i i le_rfl, if_pos rfl, mul_one]
    have := valuation_matrix_mul_le (valuation_entry_le_one_of_mem_Kx hx) (hb _ (inv_mem hh)) i i
    rw [q, one_mul, map_zpow₀] at this
    have := an.le_iff_ge.1 this
    omega
  refine ⟨s0, fun i => ⟨?_, up i⟩⟩
  have := Finset.single_le_sum (f := fun i => m - a i) (fun j _ => sub_nonneg.2 (up j)) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, s0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem eq_of_local_unipotent_coset_and_congruent {N : B.HDiv ka K} {H : P ka K → Subgroup (GL (Fin k) K)} {F : Fam ka K k → Om} (au : IsLeftRightInvariantOfLevel ⊥ N F)
    (hu : ∀ n g : Fam ka K k, Up n → IsAdelicFamily g → F (n * g) = F g) {g : Fam ka K k} (hg : IsAdelicFamily g) (S : Finset (P ka K)) :
    (∀ g, IsAdelicFamily g → ∀ z ∈ S, ∀ h ∈ H z, F (g * Pi.mulSingle z h) = F g) → ∀ g' : Fam ka K k, IsAdelicFamily g' →
    (∀ z ∈ S, ∃ n, ∃ h ∈ H z, Lo.Up n ∧ g' z = n * g z * h) → (∀ V, V ∉ S → Cong V (N V) ((g V)⁻¹ * g' V)) → F g' = F g := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ g' _ _ h
    rw [← au.2 g hg 1 (one_mem _) (g⁻¹ * g') fun V => h V (by simp)]
    congr 1
    funext V
    simp [cst]
  | insert z S hz ih =>
    intro hH g' a h1 h2
    obtain ⟨n, h, hh, hn, e⟩ := h1 z (Finset.mem_insert_self _ _)
    have a' : IsAdelicFamily (Function.update g' z (g z)) := (Set.Finite.insert z a).subset fun V hV => by
      by_cases q : V = z
      · exact Or.inl q
      · exact Or.inr (by simpa [q] using hV)
    have un : Up (Pi.mulSingle z n : Fam ka K k) := ⟨adelic_mulSingle z n, fun V a b hab => by
      by_cases hU : V = z
      · subst hU; simpa using hn a b hab
      · simp [Pi.mulSingle_eq_of_ne hU, Matrix.one_apply]⟩
    rw [← ih (fun g a z hz => hH g a z (Finset.mem_insert_of_mem hz)) _ a', ← hu _ _ un a',
      ← hH _ (adelic_mul un.1 a') z (Finset.mem_insert_self _ _) h hh]
    · congr 1
      funext V
      by_cases q : V = z
      · subst q; simpa using e
      · simp [q]
    · intro V hV
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hV hz)]
      exact h1 V (Finset.mem_insert_of_mem hV)
    · intro V hV
      by_cases q : V = z
      · subst q; simpa using cong_one₂ V _
      · rw [Function.update_of_ne q]
        exact h2 V (by simp [q, hV])

theorem finsum_mul_finsum_eq_sum_toFinset {A Q : Type} (p : A → Prop) (r : Q → Prop) (hr : {c | r c}.Finite) (q : A → Om) (g : A → Q → Om)
    (h : {x : A × Q | p x.1 ∧ r x.2 ∧ g x.1 x.2 ≠ 0}.Finite) :
    ∑ᶠ (a) (_ : p a), q a * ∑ᶠ (c) (_ : r c), g a c = ∑ x ∈ h.toFinset, q x.1 * g x.1 x.2 := by
  have sub : Function.support (fun x : A × Q => if p x.1 ∧ r x.2 then q x.1 * g x.1 x.2 else 0) ⊆ h.toFinset := fun x hx => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    simpa using ⟨hx.1.1, hx.1.2, right_ne_zero_of_mul hx.2⟩
  trans ∑ᶠ x : A × Q, if p x.1 ∧ r x.2 then q x.1 * g x.1 x.2 else 0
  · rw [finsum_curry _ (h.toFinset.finite_toSet.subset sub)]
    refine finsum_congr fun a => ?_
    by_cases e : p a
    · simp only [finsum_eq_if, e, if_true, true_and]
      rw [mul_finsum' (fun c => if r c then g a c else 0) _ (hr.subset fun c hc => by_contra fun H => hc (if_neg H))]
      simp
    · simp [e]
  · rw [finsum_eq_sum_of_support_subset _ sub]
    refine Finset.sum_congr rfl fun x hx => if_pos ?_
    have := h.mem_toFinset.1 hx
    exact ⟨this.1, this.2.1⟩

theorem adelicCongruenceSubgroup_quotient_eq_iff {N : B.HDiv ka K} {x y : Fam ka K k} :
    (x : Fam ka K k ⧸ AdelicCongruenceSubgroup k N) = y ↔ ∀ V, Cong V (N V) ((x V)⁻¹ * y V) := QuotientGroup.eq.trans (mem_congruenceSubgroup_iff_level _ _)

theorem exists_adelicCongruence_out_eq_mul (N : B.HDiv ka K) (x : Fam ka K k) : ∃ j, IsInPrincipalCongruenceLevel N j ∧ (x : Fam ka K k ⧸ AdelicCongruenceSubgroup k N).out = x * j := by
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (AdelicCongruenceSubgroup k N) x
  exact ⟨j, (mem_congruenceSubgroup_iff_level _ _).1 j.2, e⟩
end PadicSections.G.FunctionFieldLanglands.B2
