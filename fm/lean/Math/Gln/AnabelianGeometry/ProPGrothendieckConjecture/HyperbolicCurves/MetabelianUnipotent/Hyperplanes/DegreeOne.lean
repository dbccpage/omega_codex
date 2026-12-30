import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.MarkedPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.ScalarOnForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {m n h : ℕ} {E : (Fin m ⊕ Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]} {G : Fin n → X.Ω} {ξ : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]}
  {x : Ix h → Y.Q} (st : NodalCurveWithGroup p Y.Q Y.g) (sx : Y.IsSurfaceSystemOf ⊤ x) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V)
include tg
theorem inl_eq_zero_of_weight_one (B : IsWeightedCocycleBasis A E G) {a} (w : A.HasWeight₂ ⊤ 1 (E a)) (i) : a (.inl i) = 0 := by
  obtain ⟨S, f, hS⟩ := nearOne_and (nearOne_and B.ga ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1) w.2
  obtain ⟨U, hU⟩ := p3_op' Y.odd A.mp.rc.1 f
  refine (tt_holds p U _ Y.odd).1 (-1) (fun σ o' => ?_) (by simp)
  obtain ⟨s, o, rfl⟩ := (hU σ).1 o'
  obtain ⟨⟨a1, κ, g, -⟩, a2⟩ := hS s o
  have := congrFun (B.ij (a₁ := cyclotomicScalar (X.res s) • weightedGaloisAction (Sum.elim 0 (-1)) (X.res s) a) (a₂ := a) (funext fun u => by
    obtain ⟨u, rfl⟩ := κ.surjective u
    rw [map_smul, Pi.smul_apply, a1 κ g, a2 κ g u trivial, pow_one]; rfl)) (.inl i)
  rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (cyclotomicScalar_ne_zero _)]
  simpa [weightedGaloisAction] using this
include sx nc
theorem isWeightedCocycleBasis_card_eq_genus (B : IsWeightedCocycleBasis A E G) : n = h := by
  obtain ⟨d, F, li, e, o, -⟩ := exists_basis_eigenforms_dim_eq_genus_or_pred Y.odd nc ⊤ (sx.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sx.1 k.2) (η := 1) rfl (M := 0) (by simp) one_ne_zero (by simp)
  have : Submodule.span (Qb p) (Set.range G) = Submodule.span (Qb p) (Set.range F) := Submodule.ext fun f => by
    rw [← B.lw, ← e]
    simp only [Pi.one_apply, map_one, one_mul]
    rfl
  rw [← o fun _ _ => rfl, ← Fintype.card_fin n, ← finrank_span_eq_card B.li, this, finrank_span_eq_card li, Fintype.card_fin]
include st
theorem orthogonal_formKernel_iff {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : (∀ l', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l' → A.bz 1 l' = 0 → sy (l ∘ x) (l' ∘ x) = 0) ↔ A.bz 1 l = 0 := by
  obtain ⟨Φ, a, -, b⟩ := p5_lin A.mp sx
  have hm := zc_hm_and_hm_comp weightCriterion_sy_holds sx
  have e : A.KernelCocycleValues ⊤ x 1 = Φ.ker := le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨c, z, rfl, o⟩
    exact (b c z).symm.trans o)) fun w o => Submodule.subset_span ⟨_, (hm w).1, (hm w).2, (a w).trans o⟩
  have d := kernelValuesFinrank_holds p Y st ⊤ h x sx (fun _ _ _ => Iff.rfl) X A tg nc ⟨1, d1_zero _, by simp⟩ ⟨0, by simp⟩
  obtain ⟨_, -, -, le⟩ := symplectic_form_of_lemmas j_B koszulCocycleRows_holds kernelValuesFinrank_holds kernelIsotropy_holds pairingMatrixExists_holds p Y st ⊤ h x sx (fun _ _ _ => Iff.rfl) X A tg nc
  rw [e] at d le
  have o : Φ.ker = (standardSymplecticForm ℂ_[p] h).orthogonal Φ.ker := Submodule.eq_of_le_of_finrank_le (le.trans (Submodule.span_le.2 fun y ⟨V, k⟩ w o => standardSymplecticForm_isRefl _ _ ((k w).trans (congrFun ((a w).trans o) V))))
    (by rw [LinearMap.BilinForm.finrank_orthogonal standardSymplecticForm_nondegenerate, d]; simp)
  refine ⟨fun k => (b l z).trans (o.ge fun w q => standardSymplecticForm_isRefl _ _ ?_), fun k l' z' q => standardSymplecticForm_isRefl _ _ (o.le ((b l z).symm.trans k) _ ((b l' z').symm.trans q))⟩
  exact (congrArg _ (hm w).2.symm).trans (k _ (hm w).1 ((a w).trans q))
theorem scalar_on_forms_of_vanishing_at_zeros (lm : IsLinearOnHoms ξ) (fl : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → A.bz 1 (ξ l) = 0) (hk : A.PreservesOrthogonalVanishing x ξ)
    (k : ∃ᶠ W in A.𝓩, ∃ (l : _) (m : ℕ) (V : Fin (m + 1) → A.P), V 0 = W ∧ A.HasDistinguishingStableLine l V ∧ A.bz 1 (ξ l) W = 0) : ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (ξ l) = μ • A.bz 1 l := by
  obtain ⟨_, _, _, _, B⟩ := exists_isWeightedCocycleBasis A tg
  refine scalar_on_forms_of_preserves_hyperplanes B lm (k.mono ?_)
  rintro _ ⟨l, m, V, rfl, lp, o⟩ l' z q
  have := mt (orthogonal_formKernel_iff st sx tg nc lp.1.1).1 (homForm_ne_zero_of_zeros A lp)
  push Not at this
  obtain ⟨e, ze, e1, e2⟩ := this
  have := hk l m V lp o _ (d1_lin (-sy (l ∘ x) (l' ∘ x) / sy (l ∘ x) (e ∘ x)) ze z) (by rw [Pi.add_comp, Pi.smul_comp, symplecticForm_add_right₂, symplecticForm_smul_right₂, div_mul_cancel₀ _ e2, neg_add_cancel])
    (by simpa [homForm_smul_add A _ ze z, e1] using q)
  simpa [(lm e ze).2 _ _ z, homForm_smul_add A _ (lm e ze).1 (lm _ z).1, fl e ze e1] using this
variable (g3 : G3) (nh : A.NonhyperellipticSeparation) (h6 : 6 ≤ h) (lm : IsLinearOnHoms ξ)
include g3 nh h6 lm
theorem scalar_on_forms_degree_zero (ct : ExistsOtherParameter) (wv : ∀ k l, A.HasWeight₂ ⊤ k l → A.HasWeight₂ ⊤ k (ξ l)) (fl : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → A.bz 1 (ξ l) = 0)
    (hk : ∀ A' : Cu X Y.Q, A'.J = A.J → A'.π = A.π → A'.NonhyperellipticSeparation → A'.PreservesOrthogonalVanishing x ξ) : ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (ξ l) = μ • A.bz 1 l := by
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  refine (g3 p Y st ⊤ h x sx ch X A tg nc rfl nh h6 ξ lm wv).elim ?_ (scalar_on_forms_of_vanishing_at_zeros st sx tg nc lm fl (hk A rfl rfl nh))
  rintro ⟨μ, W, v, m, H⟩
  obtain ⟨A', w, e1, e2, nh', m', kr, cv⟩ := ct p Y st ⊤ h x sx ch X A tg nc rfl nh h6 W v
  obtain ⟨tg', nc', wv'⟩ : A'.IsProPGroupOfCurve₂ ∧ (∀ V, ¬ A'.IsCuspPlace V) ∧ ∀ k l, A'.HasWeight₂ ⊤ k l → A'.HasWeight₂ ⊤ k (ξ l) := by
    obtain ⟨t, B, J, π, mp⟩ := A'
    obtain rfl : J = A.J := e1
    obtain rfl : π = A.π := e2
    exact ⟨tg, nc, wv⟩
  have tr : ∀ (a : ℂ_[p]) l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (A.bz 1 (ξ l) = a • A.bz 1 l ↔ A'.bz 1 (ξ l) = a • A'.bz 1 l) := fun a l z => by
    have := kr _ (d1_lin (-a) z (lm l z).1)
    rwa [homForm_smul_add _ _ z (lm l z).1, homForm_smul_add _ _ z (lm l z).1, neg_smul, neg_smul, neg_add_eq_zero, neg_add_eq_zero, eq_comm, eq_comm (a := a • _)] at this
  refine Exists.imp (fun a k l z => (tr a l z).2 (k l z)) ((g3 p Y st ⊤ h x sx ch X A' tg' nc' rfl nh' h6 ξ lm wv').elim ?_
    (scalar_on_forms_of_vanishing_at_zeros st sx tg' nc' lm (fun l z o => (kr _ (lm l z).1).1 (fl l z ((kr l z).2 o))) (hk A' e1 e2 nh')))
  rintro ⟨μ', W', v', n', H'⟩
  obtain ⟨_, _, _, _, B⟩ := exists_isWeightedCocycleBasis A tg
  obtain ⟨_, _, _, _, B'⟩ := exists_isWeightedCocycleBasis A' tg'
  obtain ⟨Φ, -, -, b⟩ := p5_lin A'.mp sx
  have K : ∀ {l f}, CocycleHasForm A' l f → X.ev W f = 0 → l ∈ formEigenspace₂ A' lm μ := fun {l f} k o =>
    mem_submodule_of_cocycleHasForm_hyperplane B (formEigenspace₂ A' lm μ) (LinearMap.proj ⟨W, m'⟩ ∘ₗ Φ ∘ₗ LinearMap.funLeft _ _ x) (fun l f k => ⟨_, (congrFun (b l k.1) _).symm.trans ((cv l f k.1 k.2.1 k.2.2).2.1 _)⟩)
      (fun l f k o => ⟨k.1, (tr μ l k.1).1 (H l f k.1 k.2.1 k.2.2 fun r => ((cv l f k.1 k.2.1 k.2.2).2.2 m).1 r (by
        simpa using ((cv l f k.1 k.2.1 k.2.2).2.1 ⟨W, m'⟩).symm.trans ((congrFun (b l k.1) _).trans o)))⟩) k.1
      ((congrFun (b l k.1) _).symm.trans ((k.2.2 ⟨W, m'⟩).trans (by simpa using o)))
  obtain ⟨⟨f₀, a1, a2, a3⟩, f₁, b1, b2, b3, b4⟩ := hyperplanes_ne_of_unmarked_marked_place sx tg' nc' nh' h6 ⟨W, m'⟩ v' n'
  obtain ⟨l₀, k₀⟩ := exists_cocycleHasForm B' a1
  obtain ⟨l₁, k₁⟩ := exists_cocycleHasForm B' b1
  obtain rfl : μ = μ' := by
    obtain ⟨_, nz⟩ := neBot_and_eventually_eval_ne_zero (A := A') Y.odd
    obtain ⟨V, o⟩ := (nz _ b2).exists
    simpa [k₁.2.2, o] using congrFun ((K k₁ b3).2.symm.trans (H' _ _ k₁.1 b1 k₁.2.2 b4)) V
  refine ⟨μ, fun l z => (mem_submodule_of_cocycleHasForm B' (formEigenspace₂ A' lm μ) (fun l f k => ?_) z).2⟩
  obtain ⟨a, o⟩ := a3 f k.2.1
  have q := cocycleHasForm_sub_smul B' k k₀ a
  exact (add_mem_cancel_left (Submodule.smul_mem _ _ (K k₀ a2))).1 ⟨q.1, H' _ _ q.1 q.2.1 q.2.2 o⟩
omit lm in
theorem frequently_exists_weighted_sum_eq_zero (B : IsWeightedCocycleBasis A E G) (d : Fin n → ℕ) (i : d.Injective) :
    ∃ᶠ W in A.𝓩, ∃ (a : _) (k : ℕ) (V : Fin (k + 1) → A.P), V 0 = W ∧ A.HasDistinguishingStableLine (E a) V ∧ ∑ j, d j * a (.inr j) * X.ev W (G j) = 0 := by
  classical
  obtain rfl := isWeightedCocycleBasis_card_eq_genus sx tg nc B
  let D : Fin m ⊕ Fin n → ℂ_[p] := fun j => (Sum.elim 0 d j : ℕ)
  have e : ∀ a, Function.invFun E (E a) = a := Function.leftInverse_invFun B.ij
  have lm : IsLinearOnHoms fun l => E (D * Function.invFun E l) := fun l z => ⟨B.zc _, fun c l' z' => by
    obtain ⟨a, rfl⟩ := B.su l z
    obtain ⟨a', rfl⟩ := B.su l' z'
    simp only [← map_smul, ← map_add, e, mul_add, mul_smul_comm]⟩
  refine ((g3 p Y st ⊤ n x sx (fun _ _ _ => Iff.rfl) X A tg nc rfl nh h6 _ lm (weight_map_of_galois_equivariant A lm (nearOne_mono B.ga fun s o κ g l z => funext fun u => ?_))).resolve_left ?_).mono ?_
  · obtain ⟨a, rfl⟩ := B.su l z
    rw [show X.res s • E a ∘ κ.symm = E (weightedGaloisAction (Sum.elim 0 (-1)) (X.res s) a) from funext fun u => by simpa using (o κ g a (κ.symm u)).symm, e, e]
    refine Eq.trans (congrArg (E · _) (funext fun j => ?_)) (o κ g _ u)
    simp only [weightedGaloisAction, D, Pi.mul_apply, smul_eq_galoisRingHom, map_mul, map_natCast]
    ring
  · rintro ⟨μ, W, v, o, H⟩
    obtain ⟨V⟩ := (neBot_and_eventually_eval_ne_zero (A := A) Y.odd).1.nonempty
    obtain ⟨⟨f, a1, -, a3⟩, -⟩ := hyperplanes_ne_of_unmarked_marked_place sx tg nc nh h6 V v o
    obtain ⟨l, k⟩ := exists_cocycleHasForm B a1
    obtain ⟨a, rfl⟩ := B.su l k.1
    have : ∀ i, ∃ c : ℂ_[p], ∀ j, d j ≠ μ → c * a (.inr j) = if i = j then 1 else 0 := fun i => by
      have r := cocycleHasForm_basis_sum B fun j => if .inr i = j then 1 else 0
      obtain ⟨c, n⟩ := a3 _ r.2.1
      have q := cocycleHasForm_sub_smul B r k c
      have := H _ _ q.1 q.2.1 q.2.2 n
      rw [← map_smul, ← map_add, e, eq_comm, ← neg_add_eq_zero, ← neg_smul, ← homForm_smul_add A _ (B.zc _) (B.zc _), ← map_smul, ← map_add, homForm_basis_eq_zero_iff B] at this
      refine ⟨c, fun j o => mul_left_cancel₀ (sub_ne_zero.2 o) ?_⟩
      have := this j
      simp only [D, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Sum.elim_inr, Sum.inr.injEq, apply_ite, PadicComplex.coe_eq, map_one, map_zero] at this ⊢
      split_ifs at this ⊢ <;> linear_combination -this
    choose c hc using this
    have k : ∀ i j, i ≠ j → d i = μ ∨ d j = μ := fun i j o => by
      by_contra! q
      have a1 := hc i i q.1
      have a2 := hc i j q.2
      have a3 := hc j j q.2
      rw [if_pos rfl] at a1 a3
      rw [if_neg o] at a2
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one a1) (right_ne_zero_of_mul_eq_one a3) a2
    have u : ∀ {a b}, d a = μ → d b = μ → a.1 = b.1 := fun a b => congrArg _ (i (Nat.cast_injective (a.trans b.symm)))
    rcases k ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) with a | a <;> rcases k ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) with b | b <;> simpa using u a b
  · rintro _ ⟨l, k, V, rfl, lp, o⟩
    obtain ⟨a, rfl⟩ := B.su l lp.1.1
    rw [e, B.bz] at o
    exact ⟨a, k, V, rfl, lp, o⟩
theorem formKernel_preserved_degree_one (w : ∀ l, A.HasWeight₂ ⊤ 1 l → A.bz 1 (ξ l) = 0) (hk : A.PreservesOrthogonalVanishing x ξ) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (o : A.bz 1 l = 0) : A.bz 1 (ξ l) = 0 := by
  classical
  obtain ⟨m, n, E, G, B⟩ := exists_isWeightedCocycleBasis A tg
  obtain ⟨M, hM⟩ := exists_matrix_of_isLinearOnHoms B lm
  let T := LinearEquiv.ofBijective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ E) ⟨fun a b e => B.ij (funext fun u =>
    (hm_comp_apply_of_zc weightCriterion_sy_holds sx (B.zc a) trivial).symm.trans ((congrArg (NodalCurveWithGroup.hm ⊤ x · u) e).trans (hm_comp_apply_of_zc weightCriterion_sy_holds sx (B.zc b) trivial))),
    fun α => (B.su _ (zc_hm_and_hm_comp weightCriterion_sy_holds sx α).1).imp fun a e => (congrArg (· ∘ x) e).trans (zc_hm_and_hm_comp weightCriterion_sy_holds sx α).2⟩
  let β := (standardSymplecticForm ℂ_[p] h).compl₁₂ T.toLinearMap T.toLinearMap
  let F := LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] (Sum.inr : Fin n → Fin m ⊕ Fin n))
  have f : ∀ a, A.bz 1 (E a) = 0 ↔ a ∈ F := fun a => (homForm_basis_eq_zero_iff B a).trans funext_iff.symm
  have pp : ∀ a, (∀ b ∈ F, β a b = 0) ↔ a ∈ F := fun a => Iff.trans ⟨fun k l z o => by
    obtain ⟨b, rfl⟩ := B.su l z
    exact k b ((f b).1 o), fun k b o => k _ (B.zc b) ((f b).2 o)⟩ ((orthogonal_formKernel_iff st sx tg nc (B.zc a)).trans (f a))
  have : ∀ i, ∃ u, ∀ a, β u a = (a ᵥ* M) (.inr i) := fun i => by
    obtain ⟨y, e⟩ := exists_sy_eq_of_linear (fun α => (T.symm α ᵥ* M) (.inr i)) fun c a b => by simp [Matrix.add_vecMul, Matrix.smul_vecMul]
    obtain ⟨u, rfl⟩ := T.surjective y
    exact ⟨u, fun a => (e (T a)).trans (by rw [T.symm_apply_apply])⟩
  choose u hu using this
  let y := fun (W : A.P) i => (X.ev W (G i) : ℂ_[p])
  have cf := isValueCombination_mvPolynomial_eval y fun j => ⟨1, 1, fun _ => G j, fun V => ⟨fun _ => basisForm_mem_place B j V, by simp [y]⟩⟩
  have q : ∀ d : Fin n → ℕ, d.Injective → ∀ W, ∑ j, d j * ((∑ i, u i (.inr j) * y W i) * y W j) = 0 := fun d i W => by
    have cq := cf (∑ j, d j * ((∑ i, .C (u i (.inr j)) * .X i) * .X j))
    simp only [map_sum, map_mul, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X] at cq
    refine congrFun (eq_zero_of_frequently_eq_zero_at_places A cq ((frequently_exists_weighted_sum_eq_zero st sx tg nc g3 nh h6 B d i).mono ?_)) W
    · rintro _ ⟨a, k, V, rfl, lp, o⟩
      obtain ⟨c, e⟩ := exists_eq_mul_of_ker_le (β a ∘ₗ F.subtype) (β (∑ i, y (V 0) i • u i) ∘ₗ F.subtype) fun b r => by
        have := hk _ k V lp (congrFun (w _ lp.2.1) _) _ (B.zc b) r (congrFun ((f b).2 b.2) _)
        rw [hM, B.bz] at this
        simpa [hu, mul_comm] using this
      have := congrFun ((pp (∑ i, y (V 0) i • u i - c • a)).1 fun b r => by rw [map_sub, map_smul]; exact sub_eq_zero.2 (e ⟨b, r⟩))
      simp only [LinearMap.funLeft_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero, mul_comm (y _ _)] at this
      simp only [this]
      rw [← mul_zero c, ← o, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨a, rfl⟩ := B.su l z
  rw [hM, homForm_basis_eq_zero_iff B]
  refine fun i => (hu i a).symm.trans ((pp _).2 (funext fun j => ?_) a ((f a).1 o))
  obtain ⟨_, nz⟩ := neBot_and_eventually_eval_ne_zero (A := A) Y.odd
  refine (homForm_basis_eq_zero_iff B (Sum.elim 0 fun i => u i (.inr j))).1 (eq_zero_of_frequently_eq_zero_at_places A (isSumOfFunctionValues_form A (B.zc _)) ((nz _ (B.li.ne_zero j)).mono fun W o => ?_).frequently) i
  have a1 := q (fun i => 2 * i) (fun a b e => Fin.ext (by simpa using e)) W
  have a2 := q (fun i => 2 * i + if i = j then 1 else 0) (fun a b e => Fin.ext (by beta_reduce at e; split_ifs at e <;> omega)) W
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, a1, zero_add] at a2
  simpa [B.bz, y, o] using a2
end ProPGrothendieck.HyperbolicCurves
