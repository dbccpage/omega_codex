import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RootSubgroups
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
abbrev T (v : Pl F) (μ : Fin n → ℤ) : Sp n (Fv F v) := mS (tμ n v μ)
theorem T_add : T v (μ + ν) = T v μ * T v ν := by rw [T, tμ_add, siegelLevi_mul]
theorem T_val : (T v μ).val = diagonal fun a => ϖ v (wtL μ a) := torusElement_val_eq_diagonal_unif_zpow μ
theorem wt_add (i) : wtL (μ + ν) i = wtL μ i + wtL ν i := by cases i <;> simp [wtL, add_comm]
theorem wt_nsmul (k : ℕ) (i) : wtL (k • μ) i = k * wtL μ i := by cases i <;> simp [wtL]
def Dom (μ : Fin n → ℤ) : Prop := ∀ i j, pp i < pp j → wtL μ i ≤ wtL μ j
theorem Dom.add (h : Dom μ) (h' : Dom ν) : Dom (μ + ν) := fun i j l => by
  rw [wt_add, wt_add]; exact add_le_add (h i j l) (h' i j l)
theorem Mon.T {g : Sp n (Fv F v)} {σ d} (M : Mon g σ d) (h : ∀ i, wtL ν i = wtL μ (σ i)) : g * T v μ = T v ν * g :=
  Subtype.ext (Matrix.ext fun i j => by
    rw [mul_val, mul_val, T_val, T_val, mul_diagonal, diagonal_mul, h, mul_comm]
    by_cases e : j = σ i
    · rw [e]
    · simp [norm_eq_zero.1 ((M.1 i j).trans (if_neg e))])
theorem T_X (h : a ≠ b) (c : Fv F v) : T v μ * SymplecticRootElement h c = SymplecticRootElement h (ϖ v (wtL μ a - wtL μ b) * c) * T v μ :=
  Subtype.ext (Matrix.ext fun i j => by
    rw [mul_val, mul_val, T_val, mul_diagonal, diagonal_mul, rootElement_Xr_val_apply, rootElement_Xr_val_apply, mul_add, add_mul]
    congr 1
    · by_cases e : i = j
      · rw [e, mul_comm]
      · simp [one_apply_ne e]
    · split_ifs with e e
      · rw [e.1, e.2, mul_right_comm, ← ϖ_add, sub_add_cancel]
      · rw [e.1, e.2, doubledWeight_swap, doubledWeight_swap, show -wtL μ b = wtL μ a - wtL μ b + -wtL μ a by ring, ϖ_add]; ring
      · simp)
def IsIwahoriReflectionFixed (π : Representation ℂ (Sp n (Fv F v)) V) (h : a ≠ b) (y : V) : Prop := y ∈ fx π (IwahoriSubgroupSp v n) ∧ π (Sw h 1) y = y
theorem translate_fixed_of_conj_mem_iwahori {g k : Sp n (Fv F v)} {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) (h : g⁻¹ * k * g ∈ IwahoriSubgroupSp v n) : π k (π g y) = π g y := by
  rw [← pi_mul, show k * g = g * (g⁻¹ * k * g) by group, pi_mul, hy _ h]
def IsIntegralUnipotentInvariant (π : Representation ℂ (Sp n (Fv F v)) V) (L : V →ₗ[ℂ] X) : Prop :=
  ∀ u ∈ BorelUnipotentRadicalSp v n, u ∈ IwahoriSubgroupSp v n → ∀ z, L (π u z) = L z
theorem IsIntegralUnipotentInvariant.low {L : V →ₗ[ℂ] X} (h : IsIntegralUnipotentInvariant π L) {w : V} (H : ∀ l ∈ IwahoriSubgroupSp v n, Low l → π l w = w) : L (ej hs I_cpt w) = L w :=
  master hs I_cpt L w fun j hj => by
    obtain ⟨u, a, b, l, c, d, rfl⟩ := fact hj
    rw [pi_mul, h u a b, H l c d]
theorem iwahoriAverage_torus_translate {g : Sp n (Fv F v)} (h : Bd (Pg 1 (wtL (-μ))) g) (z : V) :
    ej hs I_cpt (π (T v μ) (π g z)) = ej hs I_cpt (π (T v μ) z) := by
  have := (mon_t (-μ)).bd h
  rw [tμ_neg, siegelLevi_inv, inv_inv] at this
  rw [← ej_apply_translate hs I_cpt this (π (T v μ) z), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem wt_neg (i) : wtL (-μ) i = -wtL μ i := by cases i <;> simp [wtL]
theorem Dom.kn (h : Dom μ) : IsIntegralUnipotentInvariant π (ej hs I_cpt ∘ₗ π (T v μ)) := fun u hu hI z => iwahoriAverage_torus_translate hs (bd_of fun i j => by
  have N := npos (n := n)
  rcases lt_trichotomy (pp i) (pp j) with l | l | l
  · exact .inl (by rw [mem_unipotentRadicalSp.1 hu i j (indexPosition_le_iff_borelWeight_le.1 l.le), one_apply_ne (eq_iff_indexPosition_eq.not.2 l.ne)])
  · exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i j, by simp [eq_iff_indexPosition_eq.2 l]⟩
  · exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i j, by
      have := h j i l; simp only [Pg, wt_neg, Equiv.Perm.one_apply]; nlinarith⟩) z
theorem low_bd {P : SymplecticIndex₂ n → ℤ} {l : Sp n (Fv F v)} (hl : l ∈ IwahoriSubgroupSp v n) (h : Low l)
    (H : ∀ i j, pp i < pp j → l.val i j = 0 ∨ -(2 * n : ℤ) ≤ P i - P j) : Bd P l := bd_of fun i j => by
  rcases lt_trichotomy (pp i) (pp j) with e | e | e
  · exact (H i j e).imp_right fun x => ⟨-1, by simpa using (mem_I.1 hl).2 i j e, by linarith⟩
  · exact .inr ⟨0, by simpa using (mem_I.1 hl).1 i j, by simp [eq_iff_indexPosition_eq.2 e]⟩
  · exact .inl (h i j e)
theorem Dom.low (h : Dom μ) {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) {L : V →ₗ[ℂ] X} (hL : IsIntegralUnipotentInvariant π L) :
    L (ej hs I_cpt (π (T v μ) y)) = L (π (T v μ) y) := hL.low hs fun l a b => translate_fixed_of_conj_mem_iwahori hy ((mon_t μ).bd
  (low_bd a b fun i j e => .inr (by
    have := h i j e; have := indexPosition_bounds i; have := indexPosition_bounds j; have N := npos (n := n)
    simp only [Pg, Equiv.Perm.one_apply]; nlinarith)))
theorem monomial_rootReflectionElement (h : a ≠ b) : Mon (Sw h (1 : Fv F v)) (τ h) fun _ => 0 := by simpa [ϖ_zero] using mon_S (v := v) h 0
def rf (h : a ≠ b) (μ : Fin n → ℤ) : Fin n → ℤ := fun i => wtL μ (τ h (.inl i))
theorem weight_rootReflection (h : a ≠ b) (i) : wtL (rf h μ) i = wtL μ (τ h i) := by
  cases i with
  | inl i => rfl
  | inr i => exact (doubledWeight_swap μ _).symm.trans (congrArg _ (τ_swap h (.inl i)).symm)
theorem rf_apply_eq_sub_weight_mul (h : a ≠ b) (i) : rf h μ i = μ i - (wtL μ a - wtL μ b) * ε a b (.inl i) :=
  P_τ h (P := wtL μ) (C := 0) (by simp [doubledWeight_swap]) (.inl i)
theorem IsIwahoriReflectionFixed.T {h : a ≠ b} {y : V} (hy : IsIwahoriReflectionFixed π h y) (μ) : π (Sw h 1 * T v μ) y = π (T v (rf h μ)) y := by
  rw [(monomial_rootReflectionElement h).T (weight_rootReflection h), pi_mul, hy.2]
theorem τ_a (h : a ≠ b) : τ h a = b := if_pos rfl
theorem τ_b (h : a ≠ b) : τ h b = a := by simpa only [τ_a] using τ_τ h a
theorem IsSimpleAffineRoot.τlt (r : IsSimpleAffineRoot a b 0) {i j} (l : pp i < pp j) :
    pp (τ r.ne i) < pp (τ r.ne j) ∨ i = b ∧ j = a ∨ i = a.swap ∧ j = b.swap := by
  have t : ∀ i, pp (τ r.ne i) = pp i - ε a b i := fun i => by simpa [CasselmanShalikaSymplectic.Pg] using congrFun r.alcovePoint_simpleReflection i
  have := r.eq
  rcases r.exc i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, e⟩
  · omega
  · simp only [indexPosition_swap] at l; omega
  · rw [t, t]; exact e l
theorem IsSimpleAffineRoot.PS (r : IsSimpleAffineRoot a b 0) (lam : Fin n → ℤ) : ∃ P, (∀ k : Sp n (Fv F v), Bd P k →
    (Sw r.ne 1 * T v lam)⁻¹ * k * (Sw r.ne 1 * T v lam) ∈ IwahoriSubgroupSp v n) ∧ (∀ i, P i.swap = 1 - 2 * n - P i) ∧
    (∀ i, P i = pp (τ r.ne i) - 2 * n * wtL lam (τ r.ne i)) ∧ P b - P a = 1 - 2 * n * (wtL lam a - wtL lam b) :=
  have M := (monomial_rootReflectionElement (v := v) r.ne).mul (mon_t lam)
  ⟨_, fun k => M.bd, M.sym, fun i => by simp [CasselmanShalikaSymplectic.Pg], by have := r.eq; simp only [CasselmanShalikaSymplectic.Pg, one_mul, τ_a, τ_b]; linarith⟩
theorem IsSimpleAffineRoot.torus_translate_fixed_of_weight_le (r : IsSimpleAffineRoot a b 0) (h : Dom lam) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y) {l} (hl : l ∈ IwahoriSubgroupSp v n) (h' : Low l)
    (H : wtL lam a - wtL lam b ≤ 1 ∨ l.val b a = 0 ∧ l.val a.swap b.swap = 0) :
    π l (π (T v (rf r.ne lam)) y) = π (T v (rf r.ne lam)) y := by
  obtain ⟨P, p1, p2, p3, p4⟩ := r.PS (v := v) lam
  have N := npos (n := n)
  rw [← hy.T]
  refine translate_fixed_of_conj_mem_iwahori hy.1 (p1 _ (low_bd hl h' fun i j e => ?_))
  rcases r.τlt e with x | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := h _ _ x; have := indexPosition_bounds (τ r.ne i); have := indexPosition_bounds (τ r.ne j)
    exact .inr (by rw [p3, p3]; nlinarith)
  · exact H.symm.imp And.left fun x => by nlinarith
  · exact H.symm.imp And.right fun x => by rw [p2, p2]; nlinarith
theorem IsSimpleAffineRoot.isIwahoriReflectionFixed_add_smul_average (r : IsSimpleAffineRoot a b 0) {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) :
    IsIwahoriReflectionFixed π r.ne (y + qc v • ej hs I_cpt (π (Sw r.ne 1) y)) :=
  ⟨add_mem hy (Submodule.smul_mem _ _ (ej_mem_fx _ _ _)), by simpa [IsSimpleAffineRoot.R, ϖ_zero] using (r.R v).reflection_fixes_iwahori_symmetrization hs I_cpt hy⟩
theorem IsIwahoriReflectionFixed.smul {h : a ≠ b} {y : V} (hy : IsIwahoriReflectionFixed π h y) (c : ℂ) : IsIwahoriReflectionFixed π h (c • y) :=
  ⟨Submodule.smul_mem _ _ hy.1, by rw [map_smul, hy.2]⟩
theorem IsSimpleAffineRoot.inv (r : IsSimpleAffineRoot a b 0) (e : wtL μ a = wtL μ b) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y) :
    IsIwahoriReflectionFixed π r.ne (ej hs I_cpt (π (T v μ) y)) := by
  have h1 := (r.R v).step hs I_cpt (π (T v μ) y) fun u l => by
    have := T_X (v := v) (μ := μ) r.ne (ϖ v 0 * u)
    rw [e, sub_self, ϖ_zero, one_mul, one_mul] at this
    simp only [IsSimpleAffineRoot.R, ϖ_zero, one_mul]
    rw [← pi_mul, ← this, pi_mul, hy.1 _ (by simpa [ϖ_zero] using r.xI l)]
  have h2 : rf r.ne μ = μ := funext fun i => by simp [rf_apply_eq_sub_weight_mul, e]
  have := r.isIwahoriReflectionFixed_add_smul_average hs (ej_mem_fx hs I_cpt (π (T v μ) y))
  simp only [IsSimpleAffineRoot.R, ϖ_zero] at h1
  rw [h1, ← pi_mul, hy.T, h2] at this
  have q : (1 + qc v) ≠ 0 := by
    have := residueCard_pos₃ v; rw [qc]; exact_mod_cast (show (1 + qv v) ≠ 0 by positivity)
  convert this.smul (1 + qc v)⁻¹ using 1
  rw [eq_inv_smul_iff₀ q]; module
theorem IsSimpleAffineRoot.sum (r : IsSimpleAffineRoot a b 0) (e : 1 ≤ wtL lam a - wtL lam b) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y) :
    IsIwahoriReflectionFixed π r.ne (qc v • ej hs I_cpt (π (T v lam) y) + ej hs I_cpt (π (T v (rf r.ne lam)) y)) := by
  have h1 := (r.R v).iwahoriProjection_reflection_relation hs I_cpt (π (T v lam) y) fun u l => by
    simp only [IsSimpleAffineRoot.R, ϖ_zero]
    rw [reflection_conj_rootElement _ one_ne_zero]
    refine translate_fixed_of_conj_mem_iwahori hy.1 ((mon_t lam).bd (bd_X (m := 0) _ (mon_t (v := v) lam).sym (by simp [l]) ?_))
    have := r.eq; have := npos (n := n); simp only [CasselmanShalikaSymplectic.Pg, Equiv.Perm.one_apply]; nlinarith
  have := r.isIwahoriReflectionFixed_add_smul_average hs (ej_mem_fx hs I_cpt (π (T v lam) y))
  simp only [IsSimpleAffineRoot.R, ϖ_zero] at h1
  rw [h1, ← pi_mul, hy.T] at this
  convert this using 1; module
theorem IsSimpleAffineRoot.short (r : IsSimpleAffineRoot a b 0) (h : Dom lam) (e : wtL lam a - wtL lam b ≤ 1) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y)
    {L : V →ₗ[ℂ] X} (hL : IsIntegralUnipotentInvariant π L) : L (ej hs I_cpt (π (T v (rf r.ne lam)) y)) = L (π (T v (rf r.ne lam)) y) :=
  hL.low hs fun l x z => r.torus_translate_fixed_of_weight_le h hy x z (.inl e)
def ev (a : SymplecticIndex₂ n) : Fin n → ℤ := fun i => if .inl i = a then 1 else if .inl i = a.swap then -1 else 0
theorem wt_ev (a i : SymplecticIndex₂ n) : wtL (ev a) i = if i = a then 1 else if i = a.swap then -1 else 0 := by
  rcases i with i | i <;> rcases a with a | a <;> simp [wtL, ev] <;> split_ifs <;> simp
theorem rep_T (h : a ≠ a.swap) : Rep a a.swap (T v (ev a.swap)) !![(ϖ v 1)⁻¹, 0; 0, ϖ v 1] := Matrix.ext fun i j => by
  have H := nl a
  rw [T_val, Φ_val h, diagonal_apply, wt_ev]
  rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, ϖ_neg, ϖ_zero, one_apply]
theorem X_row (h : a ≠ b) (g : Sp n (Fv F v)) (c) (j) : (SymplecticRootElement h c * g).val a j = g.val a j + c * g.val b j := by
  simp only [mul_val, mul_apply, rootElement_Xr_val_apply, add_mul, Finset.sum_add_distrib]
  rw [← mul_apply, Matrix.one_mul, Finset.sum_eq_single b (fun x _ e => by
    rw [if_neg (fun z => e z.2), if_neg (fun z => e (by rw [z.2, z.1, Sum.swap_swap])), zero_mul]) (by simp)]
  simp
theorem low_iff {l : Sp n (Fv F v)} : l ∈ (spD v n).P (-wtB n) ↔ Low l :=
  forall₂_congr fun i j => by simp only [Pi.neg_apply, neg_lt_neg_iff, indexPosition_lt_iff_borelWeight_lt]; rfl
theorem IsSimpleAffineRoot.long (r : IsSimpleAffineRoot a a.swap 0) (h : Dom (μ + ev a)) (e : wtL μ a = 0) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y)
    {L : V →ₗ[ℂ] X} (hL : IsIntegralUnipotentInvariant π L) {f : Fv F v → X} {B : X} (f0 : ∀ u, ‖u‖ < 1 → f u = B)
    (f1 : ∀ u, ‖u‖ = 1 → L (π (SymplecticRootElement r.ne (ϖ v 1 * u)⁻¹) (π (T v μ) y)) = f u) :
    qc v • L (ej hs I_cpt (π (T v (μ + ev a.swap)) y)) = L (π (T v (μ + ev a.swap)) y) - B + ResidueFieldSum f := by
  have N := npos (n := n); have H := nl a; have ab := r.eq
  have e2 : wtL (μ + ev a) a - wtL (μ + ev a) a.swap = 2 := by simp [wt_add, doubledWeight_swap, e, wt_ev]
  have e3 : rf r.ne (μ + ev a) = μ + ev a.swap := funext fun i => by
    rw [rf_apply_eq_sub_weight_mul, e2]; simp only [Pi.add_apply, ev, ε, Sum.swap_swap, or_self]
    split_ifs with x y
    · exact absurd (x.symm.trans y) H.1
    all_goals ring
  let J := IwahoriSubgroupSp v n ⊓ (spD v n).P (-wtB n)
  have hJ : IsCompact (J : Set (Sp n (Fv F v))) := I_cpt.inter_right ((spD v n).P_closed _)
  have YJ : ∀ u, ‖u‖ ≤ 1 → SymplecticRootElement r.ne.symm (ϖ v 1 * u) ∈ J := fun u l => ⟨bd_X (m := -1) _ indexPosition_swap (by
      rw [norm_mul, nϖ]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le l) (by omega),
    low_iff.2 fun i j z => by
      rw [rootElement_Xr_val_apply, one_apply_ne (eq_iff_indexPosition_eq.not.2 z.ne'), if_neg, if_neg, add_zero]
      · rintro ⟨rfl, rfl⟩; simp only [Sum.swap_swap] at z; omega
      · rintro ⟨rfl, rfl⟩; omega⟩
  generalize hw : π (T v (μ + ev a.swap)) y = w
  have sm : ∀ u, ‖u‖ < 1 → π (SymplecticRootElement r.ne.symm (ϖ v 1 * u)) w = w := fun u l => by
    obtain ⟨P, p1, p2, -, p4⟩ := r.PS (v := v) (μ + ev a)
    rw [← hw, ← e3, ← hy.T]
    refine translate_fixed_of_conj_mem_iwahori hy.1 (p1 _ (bd_X (m := -1 + -1) _ p2 ?_ (by rw [p4, e2]; omega)))
    rw [norm_mul, nϖ, zpow_add₀ (residueCard_ne_zero₄ v)]
    exact mul_le_mul_of_nonneg_left (by simpa using (norm_lt_one_iff _).1 l) (zpow_pos (residueCard_pos₃ v) _).le
  have o := orb hs hJ (fun u => SymplecticRootElement r.ne.symm (ϖ v 1 * u)) (fun _ _ => by rw [mul_add, rootElement_Xr_map_add])
    ((continuous_rootElement_Xr _).comp (continuous_const_mul _)) YJ w sm fun l hl => by
      have d := I_diag hl.1 a
      have d0 : l.val a a ≠ 0 := fun z => by simp [z] at d
      have := ϖ_ne (v := v) 1
      have c : ‖l.val a.swap a / l.val a a / ϖ v 1‖ ≤ 1 := by
        rw [norm_div, norm_div, d, div_one, nϖ, div_le_one (zpow_pos (residueCard_pos₃ v) _)]
        simpa using (mem_I.1 hl.1).2 a.swap a (by omega)
      have hh := mul_mem (YJ _ (by rwa [norm_neg])) hl
      have z : (SymplecticRootElement r.ne.symm (ϖ v 1 * -(l.val a.swap a / l.val a a / ϖ v 1)) * l).val a.swap a = 0 := by
        rw [X_row]; field_simp; ring
      refine ⟨_, c, ?_⟩
      conv_rhs => rw [← hw, ← e3, ← r.torus_translate_fixed_of_weight_le h hy hh.1 (low_iff.1 hh.2) (.inr ⟨z, by simpa using z⟩), e3, hw, ← pi_mul,
        ← mul_assoc, ← rootElement_Xr_map_add, ← mul_add, add_neg_cancel, mul_zero, X_zero, one_mul]
  have e4 : ej hs I_cpt w = ej hs I_cpt (ej hs hJ w) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]; exact ej_eq_zero_of_mem_cv _ _ (cv_mono inf_le_left (ej_sub_mem_cv hs hJ w))
  rw [e4, hL.low hs fun l x z => ej_mem_fx hs hJ w l ⟨x, low_iff.2 z⟩, ← map_smul, o, map_residueSum]
  refine Sm_eq_sub_add_of_eq_on_units (fun u l => by rw [sm u l]) f0 fun u l => ?_
  have u0 : u ≠ 0 := fun z => by simp [z] at l
  have w0 := ϖ_ne (v := v) 1
  have i1 : SymplecticRootElement r.ne.symm (ϖ v 1 * u) * T v (ev a.swap) =
      SymplecticRootElement r.ne (ϖ v 1 * u)⁻¹ * (CorootTorusElement r.ne (-u⁻¹) * (Sw r.ne 1 * SymplecticRootElement r.ne (ϖ v 1 * u⁻¹))) :=
    ((rep_Y r.ne _).mul r.ne (rep_T r.ne)).ext ((rep_X r.ne _).mul r.ne ((rep_H r.ne (by simpa using u0)).mul r.ne
      ((rep_S r.ne one_ne_zero).mul r.ne (rep_X r.ne _)))) (by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring)
  have i2 := T_X (v := v) (μ := μ) r.ne.symm (ϖ v 1 * u)
  have i3 := T_X (v := v) (μ := μ) r.ne (ϖ v 1 * u)⁻¹
  simp only [doubledWeight_swap, e, neg_zero, sub_zero, ϖ_zero, one_mul] at i2 i3
  rw [← f1 u l, ← hw, ← pi_mul, T_add, ← mul_assoc, ← i2, mul_assoc, i1, ← mul_assoc, i3]
  simp only [pi_mul]
  rw [hy.1 _ (by
    refine bd_X (m := -1) _ indexPosition_swap (by simp [nϖ, l]) (by omega)), hy.2,
    hy.1 _ ((mon_H r.ne (by simp [l])).bd0 (by simp) _)]
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
  {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ}
def IsWhittakerFunctionalSp (π : Representation ℂ (Sp n (Fv F v)) V) (ψ : AddChar (Fv F v) Circle) (Λ : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u ∈ BorelUnipotentRadicalSp v n, ∀ z, Λ (π u z) = (ψ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * Λ z
theorem IsSimpleAffineRoot.arg (r : IsSimpleAffineRoot a b 0) (h2 : ‖(2 : Fv F v)‖ = 1) : ∃ η : Fv F v, ‖η‖ = 1 ∧ ∀ c,
    SymplecticRootElement r.ne c ∈ BorelUnipotentRadicalSp v n ∧ genericCharacterArg 2⁻¹ (SymplecticRootElement r.ne c) = η * c := by
  have e := r.eq
  have nd : ∀ a, ‖GelfandKazhdan.dd v n a‖ = 1 := fun a => by cases a <;> simp [GelfandKazhdan.dd]
  have l : wtB n b < wtB n a := indexPosition_lt_iff_borelWeight_lt.1 (by omega)
  refine ⟨GelfandKazhdan.dd v n a * GelfandKazhdan.dd v n b * if b = a.swap then 2⁻¹ else 1, by split_ifs <;> simp [nd, h2], fun c =>
    ⟨rootElement_mem_unipotentRadicalSp _ l _, ?_⟩⟩
  rw [SymplecticRootElement, genericArgument_rootElement _ (ρ_lt.2 l), if_pos (by simp only [pp] at e; omega)]
  split_ifs <;> ring
theorem IsWhittakerFunctionalSp.kn (h : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ) : IsIntegralUnipotentInvariant π Λ := fun u hu hI z => by
  have b := (mem_I.1 hI).1
  have s : ∀ (p : Fin n → Fin n → Prop) [∀ i j, Decidable (p i j)] (f : Fin n → Fin n → Fv F v), (∀ i j, ‖f i j‖ ≤ 1) →
      ‖∑ i, ∑ j, if p i j then f i j else 0‖ ≤ 1 := fun p _ f hf =>
    norm_sum_le_of_le_local _ _ zero_le_one fun i _ => norm_sum_le_of_le_local _ _ zero_le_one fun j _ => by split_ifs; exact hf i j; simp
  rw [h u hu, hψ.2.1 _ (by
    rw [genericArgument_eq_sum]; refine norm_add_le_of_le_local (s _ _ fun _ _ => b _ _) ?_
    rw [norm_mul, norm_inv, hψ.1, inv_one, mul_one]; exact s _ _ fun _ _ => b _ _)]
  simp
theorem IsWhittakerFunctionalSp.van (h : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ) (r : IsSimpleAffineRoot a b 0) (l : wtL μ a < wtL μ b) {y : V}
    (hy : y ∈ fx π (IwahoriSubgroupSp v n)) : Λ (π (T v μ) y) = 0 := by
  obtain ⟨η, h1, h2⟩ := r.arg hψ.1
  obtain ⟨x, hx, h3⟩ := hψ.2.2
  have η0 : η ≠ 0 := fun z => by simp [z] at h1
  have := congrArg (fun g => Λ (π g y)) (T_X (μ := μ) r.ne (ϖ v (wtL μ b - wtL μ a) * (x / η)))
  simp only [pi_mul] at this
  have c : ‖ϖ v (wtL μ b - wtL μ a) * (x / η)‖ ≤ 1 := small_c (by rwa [norm_div, h1, div_one]) (sub_pos.2 l)
  have c' := r.xI c
  rw [ϖ_zero, one_mul] at c'
  rw [hy _ c', h _ (h2 _).1, (h2 _).2,
    ← mul_assoc (ϖ _ _), ← ϖ_add, show wtL μ a - wtL μ b + (wtL μ b - wtL μ a) = 0 by ring, ϖ_zero, one_mul,
    mul_div_cancel₀ _ η0, eq_comm] at this
  exact by_contra fun z => h3 (Circle.ext (inv_eq_one.1 ((mul_eq_right₀ z).1 this)))
theorem extend {L Γ : Type} [AddCommGroup L] [Group Γ] (D : L → Prop) (U : L → Γ) (add : ∀ a b, D a → D b → D (a + b))
    (hU : ∀ a b, D a → D b → U (a + b) = U a * U b) (ex : ∀ a, ∃ b, D b ∧ D (a + b)) :
    ∃ u : Multiplicative L →* Γ, ∀ a, D a → u (.ofAdd a) = U a := by
  choose k k1 k2 using ex
  have cm : ∀ a b, D a → D b → U a * U b = U b * U a := fun a b x y => by rw [← hU a b x y, add_comm, hU b a y x]
  have H : ∀ a b, D b → D (a + b) → U (a + k a) * (U (k a))⁻¹ = U (a + b) * (U b)⁻¹ := fun a b x y => by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, show (U (k a))⁻¹ * U b = U b * (U (k a))⁻¹ from
      (Commute.inv_left (cm _ _ (k1 a) x)), ← mul_assoc, mul_inv_eq_iff_eq_mul, ← hU _ _ (k2 a) x, ← hU _ _ y (k1 a),
      add_right_comm]
  refine ⟨MonoidHom.mk' (fun a => U (a.toAdd + k a.toAdd) * (U (k a.toAdd))⁻¹) fun a b => ?_, fun a h => ?_⟩
  · have e : a.toAdd + b.toAdd + (k a.toAdd + k b.toAdd) = a.toAdd + k a.toAdd + (b.toAdd + k b.toAdd) := by abel
    rw [toAdd_mul, H _ _ (add _ _ (k1 _) (k1 _)) (e ▸ add _ _ (k2 _) (k2 _)), e, hU _ _ (k2 _) (k2 _),
      add_comm (k _), hU _ _ (k1 _) (k1 _), _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (U _) (U _)⁻¹,
      ← mul_assoc (U _)⁻¹, Commute.inv_left (cm _ _ (k1 _) (k2 _))]
  · show U (a + k a) * (U (k a))⁻¹ = _
    rw [hU _ _ h (k1 a), mul_inv_cancel_right]
def hρ (μ : Fin n → ℤ) : ℤ := ∑ i : Fin n, ((n : ℤ) - i) * μ i
theorem hρ_add : hρ (μ + ν) = hρ μ + hρ ν := by simp [hρ, mul_add, Finset.sum_add_distrib]
theorem hρ_ev (a : SymplecticIndex₂ n) : hρ (ev a) = wtB n a := by cases a <;> simp [hρ, ev, wtB]
theorem wt_inj (h : ∀ i, wtL μ i = wtL ν i) : μ = ν := funext fun i => h (.inl i)
theorem IsSimpleAffineRoot.wt (r : IsSimpleAffineRoot a b 0) : if b = a.swap then wtB n a = 1 else wtB n a = wtB n b + 1 := by
  have e := r.eq
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [pp, ρ_l, ρ_r] at e <;> simp [wtB, Fin.ext_iff] <;> (try split_ifs) <;> omega
def ζ (h : a ≠ b) : Fin n → ℤ := lB n + rf h (lB n)
theorem wt_ζ (h : a ≠ b) (i) : wtL (ζ h) i = wtB n i + wtB n (τ h i) := by rw [ζ, wt_add, weight_rootReflection, weight_borelCocharacter]
theorem IsSimpleAffineRoot.dom (r : IsSimpleAffineRoot a b 0) (h : wtL μ b ≤ wtL μ a) : ∀ᶠ k : ℕ in atTop, Dom (k • ζ r.ne + μ) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (wtL μ i - wtL μ j).toNat).mono
    fun k hk l => ?_
  simp only [wt_add, wt_nsmul, wt_ζ]
  rcases r.τlt l with x | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := indexPosition_lt_iff_borelWeight_lt.1 l; have := indexPosition_lt_iff_borelWeight_lt.1 x; have : wtL μ i - wtL μ j ≤ k := by omega
    nlinarith
  · rw [τ_a, τ_b]; linarith
  · simp only [τ_swap, τ_a, τ_b, doubledWeight_swap]; linarith
theorem eventually_dominant_add_smul (μ : Fin n → ℤ) (m : ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i j, pp i < pp j → wtL (k • lB n + μ) i + m ≤ wtL (k • lB n + μ) j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (wtL μ i + m - wtL μ j).toNat).mono
    fun k hk l => ?_
  simp only [wt_add, wt_nsmul, weight_borelCocharacter]
  have := indexPosition_lt_iff_borelWeight_lt.1 l; have : wtL μ i + m - wtL μ j ≤ k := by omega
  nlinarith
def IwahoriTorusOperator (μ : Fin n → ℤ) : Module.End ℂ (fx π (IwahoriSubgroupSp v n)) :=
  qc v ^ hρ μ • LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (T v μ) ∘ₗ (fx π (IwahoriSubgroupSp v n)).subtype) fun _ => ej_mem_fx hs I_cpt _
theorem iwahoriTorusOperator_val (μ) (y : fx π (IwahoriSubgroupSp v n)) : (IwahoriTorusOperator hs μ y : V) = qc v ^ hρ μ • ej hs I_cpt (π (T v μ) y) := rfl
theorem exθ [FiniteDimensional ℂ (fx π (IwahoriSubgroupSp v n))] : ∃ θ : Multiplicative (Fin n → ℤ) →* Module.End ℂ (fx π (IwahoriSubgroupSp v n)),
    ∀ μ, Dom μ → θ (.ofAdd μ) = IwahoriTorusOperator hs μ := by
  have un : ∀ μ, IsUnit (IwahoriTorusOperator hs μ) := fun μ => (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun y e =>
    Subtype.ext ((mon_t μ).inj hs _ y.2 ((smul_eq_zero.1 (congrArg Subtype.val e)).resolve_left (zpow_ne_zero _ qc_ne))))
  obtain ⟨u, hu⟩ := extend Dom (fun μ => (un μ).unit) (fun _ _ => Dom.add) (fun μ ν x y => Units.ext (LinearMap.ext fun z =>
    Subtype.ext (by
      have := y.low hs z.2 (x.kn hs)
      simp only [LinearMap.comp_apply] at this
      simp only [Units.val_mul, IsUnit.unit_spec, Module.End.mul_apply, iwahoriTorusOperator_val, map_smul]
      rw [this, ← pi_mul, ← T_add, hρ_add, zpow_add₀ qc_ne, mul_smul]))) fun μ => by
    obtain ⟨k, x, y⟩ := ((eventually_dominant_add_smul μ 0).and (eventually_dominant_add_smul (n := n) 0 0)).exists
    exact ⟨k • lB n, by simpa only [add_zero, Dom] using y, by rw [add_comm]; simpa only [add_zero, Dom] using x⟩
  exact ⟨(Units.coeHom _).comp u, fun μ h => congrArg Units.val (hu μ h)⟩
def ReflectionFixedSubmodule (π : Representation ℂ (Sp n (Fv F v)) V) (h : a ≠ b) : Submodule ℂ (fx π (IwahoriSubgroupSp v n)) :=
  LinearMap.ker ((π (Sw h 1) - 1) ∘ₗ (fx π (IwahoriSubgroupSp v n)).subtype)
theorem mem_iff_isIwahoriReflectionFixed {h : a ≠ b} {y : fx π (IwahoriSubgroupSp v n)} : y ∈ ReflectionFixedSubmodule π h ↔ IsIwahoriReflectionFixed π h y.1 := by simp [ReflectionFixedSubmodule, IsIwahoriReflectionFixed, sub_eq_zero]
theorem hecke [FiniteDimensional ℂ (fx π (IwahoriSubgroupSp v n))] (hW : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ)
    {θ : (Fin n → ℤ) → Module.End ℂ (fx π (IwahoriSubgroupSp v n))} (ad : ∀ μ ν y, θ (μ + ν) y = θ μ (θ ν y)) (z0 : ∀ y, θ 0 y = y)
    (hθ : ∀ μ, Dom μ → θ μ = IwahoriTorusOperator hs μ) (r : IsSimpleAffineRoot a b 0) :
    (∀ z, wtL z a = wtL z b → ∀ y ∈ ReflectionFixedSubmodule π r.ne, θ z y ∈ ReflectionFixedSubmodule π r.ne) ∧ ∀ y ∈ ReflectionFixedSubmodule π r.ne,
      θ (ev a) y + θ (ev b) y ∈ ReflectionFixedSubmodule π r.ne ∧ Λ (θ (ev b) y) + (if b = a.swap then Λ y else 0) = 0 := by
  have cn : ∀ μ y, θ (-μ) (θ μ y) = y := fun μ y => by rw [← ad, neg_add_cancel, z0]
  have inj : ∀ μ, Function.Injective (θ μ) := fun μ => Function.LeftInverse.injective (cn μ)
  have zi : ∀ k : ℕ, wtL (k • ζ r.ne) a = wtL (k • ζ r.ne) b := fun k => by simp only [wt_nsmul, wt_ζ, τ_a, τ_b, add_comm]
  have i0 : ∀ z, Dom z → wtL z a = wtL z b → ∀ y ∈ ReflectionFixedSubmodule π r.ne, θ z y ∈ ReflectionFixedSubmodule π r.ne := fun z d e y hy => by
    rw [hθ z d, mem_iff_isIwahoriReflectionFixed, iwahoriTorusOperator_val]; exact (r.inv hs e (mem_iff_isIwahoriReflectionFixed.1 hy)).smul _
  have i1 : ∀ z, wtL z a = wtL z b → ∀ y ∈ ReflectionFixedSubmodule π r.ne, θ z y ∈ ReflectionFixedSubmodule π r.ne := fun z e y hy => by
    obtain ⟨k, x, x'⟩ := ((r.dom e.ge).and (r.dom (μ := 0) (by cases a <;> cases b <;> simp [wtL]))).exists
    rw [add_zero] at x'
    obtain ⟨y', e'⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((θ _).restrict (i0 _ x' (zi k))) from
      fun _ _ h => Subtype.ext (inj _ (congrArg Subtype.val h))) ⟨_, i0 _ x (by rw [wt_add, wt_add, zi, e]) y hy⟩
    rw [← inj _ ((congrArg Subtype.val e').trans (ad _ _ _))]; exact y'.2
  refine ⟨i1, ?_⟩
  have H := nl a; have H' := r.ne
  have ea : wtL (ev a) b < wtL (ev a) a := by simp only [wt_ev, if_true, if_neg H'.symm]; split_ifs <;> omega
  have eb : ∀ i, wtL (ev a) (τ r.ne i) = wtL (ev b) i := fun i => by
    simp only [wt_ev, ← (τ r.ne).eq_symm_apply, show (τ r.ne).symm = τ r.ne from rfl, τ_a, τ_swap]
  obtain ⟨k, ⟨d1, d2⟩, d3⟩ := (((r.dom ea.le).and (r.dom (μ := ev a + ev b) (by
    rw [wt_add, wt_add, ← eb, ← eb, τ_a, τ_b, add_comm]))).and
    (r.dom (μ := 0) (by cases a <;> cases b <;> simp [wtL]))).exists
  rw [add_zero] at d3
  have zk := zi k
  have e1 : rf r.ne (k • ζ r.ne + ev a) = k • ζ r.ne + ev b := wt_inj fun i => by
    simp only [weight_rootReflection, wt_add, eb, wt_nsmul, wt_ζ, τ_τ, add_comm]
  generalize k • ζ r.ne = z at *
  have nz : wtL (-z) a = wtL (-z) b := by rw [wt_neg, wt_neg, zk]
  have q0 := qc_ne (v := v)
  have vn : ∀ y : fx π (IwahoriSubgroupSp v n), Λ (π (T v (z + ev b)) y) = 0 := fun y => hW.van hψ r (by
    rw [wt_add, wt_add, ← eb, ← eb, τ_a, τ_b]; omega) y.2
  suffices S : ∀ y ∈ ReflectionFixedSubmodule π r.ne, θ (z + ev a) y + θ (z + ev b) y ∈ ReflectionFixedSubmodule π r.ne ∧
      Λ (θ (z + ev b) y) + (if b = a.swap then Λ (θ z y) else 0) = 0 from fun y hy => by
    have := S _ (i1 _ nz y hy)
    simpa only [← ad, add_neg_cancel_comm, add_neg_cancel, z0] using this
  intro y hy
  have s := r.sum hs (lam := z + ev a) (by rw [wt_add, wt_add]; omega) (mem_iff_isIwahoriReflectionFixed.1 hy)
  have w := r.wt
  rw [e1] at s
  have kl := d1.kn hs
  by_cases e : b = a.swap
  · subst e
    rw [if_pos rfl] at w ⊢
    have za : wtL z a = 0 := by rw [doubledWeight_swap] at zk; omega
    have h1 := r.long hs d1 za (mem_iff_isIwahoriReflectionFixed.1 hy) kl (f := fun _ => _) (fun _ _ => rfl) fun u l => iwahoriAverage_torus_translate hs (bd_X (m := 1) _
      (mon_t (v := v) _).sym (by simp [nϖ, l]) (by
        have := r.eq; have := npos (n := n); simp [Pg, wt_neg, wt_add, doubledWeight_swap, za, wt_ev]; linarith)) _
    obtain ⟨η, η1, η2⟩ := r.arg hψ.1
    obtain ⟨g1, g2⟩ := gauss hψ.2 (c := -(η / ϖ v 1)) (by simp [η1, nϖ])
    have h2 := r.long hs d1 za (mem_iff_isIwahoriReflectionFixed.1 hy) (hW.kn hψ) (B := Λ (π (T v z) y))
      (f := fun u => (ψ (-(η / ϖ v 1) * negInvOnUnits u) : ℂ)⁻¹ * Λ (π (T v z) y)) (fun u l => by
        rw [negInvOnUnits, if_neg l.ne, show (ψ (-(η / ϖ v 1) * u) : ℂ)⁻¹ = (ψ (-(η / ϖ v 1) * 0) : ℂ)⁻¹ from g1 u 0 l.le (by simp) (by simpa using l)]
        simp) fun u l => by
        rw [hW _ (η2 _).1, (η2 _).2, negInvOnUnits, if_pos l]; congr 4; ring
    rw [vn, ResidueFieldSum, ← Finset.sum_mul, show ∑ _ ∈ _, _ = _ from Sm_comp_ninv g1, g2] at h2
    have e2 : ev a + ev a.swap = 0 := wt_inj fun i => by
      simp only [wt_add, wt_ev, Sum.swap_swap, show wtL (0 : Fin n → ℤ) i = 0 by cases i <;> simp [wtL]]
      split_ifs <;> simp_all
    have h3 : (qc v * qc v) • IwahoriTorusOperator hs (z + ev a.swap) y = qc v • θ (z + ev a.swap) y + (qc v - 1) • θ z y := inj (z + ev a) (by
      rw [map_add, map_smul, map_smul, map_smul, ← ad, ← ad, hθ _ d1, hθ _ (d1.add d3), hθ _ (by
        rw [add_add_add_comm, e2, add_zero]; exact d3.add d3)]
      refine Subtype.ext ?_
      simp only [LinearMap.comp_apply, Sm_const_eq_smul] at h1
      simp only [Submodule.coe_smul, Submodule.coe_add, iwahoriTorusOperator_val, map_smul, T_add (μ := z + ev a), pi_mul, hρ_add, hρ_ev,
        borelWeight_swap, w, zpow_add₀ q0, zpow_one, _root_.zpow_neg]
      have i := mul_inv_cancel₀ q0
      rw [eq_inv_smul_iff₀ q0 |>.2 h1]
      match_scalars <;> field_simp <;> ring)
    have h4 := congrArg (fun x : fx π (IwahoriSubgroupSp v n) => Λ x) h3
    have h5 : Λ (θ z y) = qc v ^ hρ z * Λ (π (T v z) y) := by
      rw [hθ z d3, iwahoriTorusOperator_val, map_smul, d3.low hs y.2 (hW.kn hψ), smul_eq_mul]
    simp only [Submodule.coe_smul, Submodule.coe_add, iwahoriTorusOperator_val, map_smul, map_add, smul_eq_mul, hρ_add, hρ_ev, borelWeight_swap, w,
      zpow_add₀ q0, _root_.zpow_neg, zpow_one] at h4 h2
    refine ⟨?_, mul_left_cancel₀ q0 ?_⟩
    · have h6 : θ (z + ev a) y + qc v • IwahoriTorusOperator hs (z + ev a.swap) y ∈ ReflectionFixedSubmodule π r.ne := by
        rw [mem_iff_isIwahoriReflectionFixed]; convert s.smul (qc v ^ hρ z) using 1
        simp only [hθ _ d1, Submodule.coe_smul, Submodule.coe_add, iwahoriTorusOperator_val, hρ_add, hρ_ev, borelWeight_swap, w,
          zpow_add₀ q0, _root_.zpow_neg, zpow_one]
        match_scalars <;> field_simp
      convert sub_mem h6 (Submodule.smul_mem _ ((qc v - 1) / qc v) (i1 z zk y hy)) using 1
      rw [show IwahoriTorusOperator hs (z + ev a.swap) y = _ from (eq_inv_smul_iff₀ (mul_ne_zero q0 q0)).2 h3]
      match_scalars <;> field_simp <;> ring
    · have i := mul_inv_cancel₀ q0
      linear_combination -h4 + h5 + qc v ^ hρ z * h2 +
        qc v * qc v ^ hρ z * Λ (ej hs I_cpt (π (T v (z + ev a.swap)) y)) * i
  · rw [if_neg e] at w ⊢
    have le : wtL (z + ev a) a - wtL (z + ev a) b ≤ 1 := by
      simp only [wt_add, wt_ev, if_true, if_neg H'.symm, if_neg e]; omega
    have h1 := r.short hs d1 le (mem_iff_isIwahoriReflectionFixed.1 hy) kl
    have h2 := r.short hs d1 le (mem_iff_isIwahoriReflectionFixed.1 hy) (hW.kn hψ)
    rw [e1] at h1 h2
    have h3 : θ (z + ev b) y = IwahoriTorusOperator hs (z + ev b) y := inj (z + ev a) (by
      rw [← ad, hθ _ d1, hθ _ (by rw [add_add_add_comm, add_assoc]; exact d3.add d2)]
      refine Subtype.ext ?_
      simp only [LinearMap.comp_apply] at h1
      simp only [iwahoriTorusOperator_val, map_smul, T_add (μ := z + ev a), pi_mul, hρ_add (μ := z + ev a), zpow_add₀ q0, h1, mul_smul])
    refine ⟨?_, by rw [h3, iwahoriTorusOperator_val, map_smul, h2, vn]; simp⟩
    rw [mem_iff_isIwahoriReflectionFixed]; convert s.smul (qc v ^ hρ (z + ev b)) using 1
    simp only [h3, hθ _ d1, Submodule.coe_add, iwahoriTorusOperator_val, hρ_add, hρ_ev, w, zpow_add₀ q0, zpow_one]
    module
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
