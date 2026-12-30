import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule LinearMap
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {U : Subgroup E} {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : U →* End (PadicAlgCl p) V}
theorem w_min {M K V : Type} [Monoid M] [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V] (ρ : M →* End K V) :
    ∃ (A : Submodule K V) (h : ∀ x, A ≤ A.comap (ρ x)), A ≠ ⊥ ∧ HasNoProperStableSubspace (Representation.subrepresentation ρ A h) := by
  obtain ⟨A, ⟨a, b⟩, c⟩ := wellFounded_lt.has_min {A : Submodule K V | A ≠ ⊥ ∧ ∀ x, A ≤ A.comap (ρ x)} ⟨⊤, top_ne_bot, fun _ => le_top⟩
  refine ⟨A, b, a, fun B h => or_iff_not_imp_left.2 fun n => map_injective_of_injective A.injective_subtype ?_⟩
  rw [map_subtype_top]
  exact (map_subtype_le A B).eq_of_not_lt (c _ ⟨fun e => n (map_injective_of_injective A.injective_subtype (by simpa using e)), by rintro x _ ⟨v, m, rfl⟩; exact ⟨_, h x v m, rfl⟩⟩)
theorem sh_s (s : W.IsSheafRepresentation ρ) (A : Submodule _ V) (h) : W.IsSheafRepresentation (Representation.subrepresentation ρ A h) := sh_sub s A.subtype A.injective_subtype fun _ => rfl
theorem sh_res (s : W.IsSheafRepresentation ρ) {U' : Subgroup E} (h : U' ≤ U) (o : IsOpen (U' : Set E)) : W.IsSheafRepresentation (ρ.comp (Subgroup.inclusion h)) :=
  ⟨o, s.2.1, fun v => ⟨IsWeaklyContinuous.co (s.2.2 v).1 (continuous_inclusion h), ((continuous_inclusion h).tendsto' (1 : U') (1 : U) rfl).eventually (s.2.2 v).2⟩⟩
theorem exists_openNormalSubgroup_of_eventually_nhds_one₂ [Pf E] (o : IsOpen (U : Set E)) {P : U → Prop} (h : ∀ᶠ x in nhds 1, P x) : ∃ (N : OpenNormalSubgroup E) (l : N.toSubgroup ≤ U), ∀ x m, P ⟨x, l m⟩ := by
  obtain ⟨N, n⟩ := exists_openNormalSubgroup_coset_subset_nhds (o.isOpenMap_subtype_val.image_mem_nhds h)
  have := N.isNormal'
  choose y a b using fun x (m : x ∈ N.toSubgroup) => n x ((map_one _).trans ((QuotientGroup.eq_one_iff x).2 m).symm)
  exact ⟨N, fun x m => b x m ▸ (y x m).2, fun x m => (Subtype.ext (b x m) : y x m = ⟨x, _⟩) ▸ a x m⟩
theorem exists_pos_pow_mem_openNormalSubgroup [Pf E] (N : OpenNormalSubgroup E) (x : E) : ∃ k > 0, x ^ k ∈ N.toSubgroup :=
  have := finite_quotient_openNormalSubgroup N; (Subgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x).imp fun _ h => ⟨h.1, h.2.2⟩
theorem w2_holds : W2 := by
  intro p _ E _ _ _ W h2 ax U V _ _ ρ s
  obtain ⟨-, -, -, -, -, -, -, -, ph, wt⟩ := id ax
  have := s.2.1
  refine ⟨?_, fun d h x q α m e => ⟨_, rfl, ?_⟩⟩
  · suffices h : Nontrivial V → ∃ (A : Submodule _ V) (h : ∀ x, A ≤ A.comap (ρ x)) (w : ℝ), A ≠ ⊥ ∧ W.WeightsSatisfy (Representation.subrepresentation ρ A h) (· = w) ∧ W.WeightsSatisfy ρ (w ≤ ·) by
      refine or_iff_not_imp_right.2 fun n x q α m e => ?_
      obtain ⟨A, a, w, b, c, d⟩ := h (e.exists_hasEigenvector.elim fun _ u => nontrivial_of_ne _ _ u.2)
      exact (d x q α m e).imp fun _ u => ⟨(not_lt.1 fun l => n ⟨A, w, b, l, a, fun x q α v f m z e => (c x q α m (w_ev (v := (⟨v, f⟩ : A)) (fun e => z (congrArg Subtype.val e)) (Subtype.ext e))).elim
        fun _ u => u.1 ▸ u.2⟩).trans u.1, u.2⟩
    induction hn : finrank (PadicAlgCl p) V using Nat.strong_induction_on generalizing V with | _ n ih =>
    intro _
    obtain ⟨A, a, a0, ir⟩ := w_min ρ
    obtain ⟨w, hw⟩ := (wt U _ _ (sh_s s A a)).2.1 ir
    let σ := Representation.quotient ρ A a
    have sq : W.IsSheafRepresentation σ := sh_quo s A.mkQ A.mkQ_surjective fun _ => rfl
    have k : ∀ u ≤ w, W.WeightsSatisfy σ (u ≤ ·) → W.WeightsSatisfy ρ (u ≤ ·) := fun u l h x q α m e => by
      obtain ⟨v, c⟩ := e.exists_hasEigenvector
      by_cases f : v ∈ A
      · exact (hw x q α m (w_ev (v := (⟨v, f⟩ : A)) (fun e => c.2 (congrArg Subtype.val e)) (Subtype.ext c.apply_eq_smul))).imp fun _ e => ⟨l.trans_eq (And.left e).symm, And.right e⟩
      · exact h x q α m (w_ev (v := A.mkQ v) (by simpa using f) (congrArg A.mkQ c.apply_eq_smul))
    rcases subsingleton_or_nontrivial (V ⧸ A) with _ | t
    · exact ⟨A, a, w, a0, hw, k w le_rfl fun x q α m e => (e (Subsingleton.elim _ _)).elim⟩
    obtain ⟨B, b, u, b0, hu, l⟩ := ih _ (by
      have := finrank_quotient_add_finrank A
      have := finrank_eq_zero.not.2 a0
      omega) _ σ sq inferInstance rfl t
    rcases le_or_gt w u with c | c
    · exact ⟨A, a, w, a0, hw, k w le_rfl fun x q α m e => (l x q α m e).imp fun _ e => ⟨c.trans e.1, e.2⟩⟩
    obtain ⟨r, r1, r2⟩ := (w1_holds p E W h2 ax U _ _ _ (Representation.subrepresentation ρ (B.comap A.mkQ) fun x v m => b x m) _ _ w u (sh_s s A a) (sh_s sq B b) hw hu).2
      (inclusion (le_comap_mkQ A B)) (A.mkQ.submoduleComap B) (sh_s s _ _) (by linarith) (inclusion_injective _)
      (fun v => ⟨fun e => ⟨⟨v, (Submodule.Quotient.mk_eq_zero A).1 (congrArg Subtype.val e)⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero A).2 v.2)⟩)
      (submoduleComap_surjective_of_surjective _ _ A.mkQ_surjective) fun _ => ⟨rfl, rfl⟩
    have ri : Function.Injective ((B.comap A.mkQ).subtype ∘ₗ r) := Subtype.val_injective.comp (injective_of_comp_eq_id _ _ r1)
    have re : ∀ x v, ρ x (r v) = r _ := fun x v => congrArg Subtype.val (LinearMap.congr_fun (r2 x (.inr c)) v)
    refine ⟨range ((B.comap A.mkQ).subtype ∘ₗ r), by rintro x _ ⟨v, rfl⟩; exact ⟨_, (re x v).symm⟩, u, fun e => b0 (eq_bot_iff.2 fun v m =>
      congrArg Subtype.val (ri ((e.le ⟨⟨v, m⟩, rfl⟩).trans (map_zero _).symm))), fun x q α m e => ?_, k u c.le l⟩
    obtain ⟨⟨_, v, rfl⟩, c⟩ := e.exists_hasEigenvector
    exact hu x q α m (w_ev (v := v) (by rintro rfl; exact c.2 (Subtype.ext (map_zero _))) (ri ((re _ v).symm.trans ((congrArg Subtype.val c.apply_eq_smul).trans (map_smul _ _ _).symm))))
  have q1 := (ph _ _ m).1
  have d := d x q m
  have sp := IsAlgClosed.splits (ρ x⁻¹).charpoly
  have rt : ∀ β, β ∈ (ρ x⁻¹).charpoly.roots ↔ (ρ x⁻¹).HasEigenvalue β := fun β => (Polynomial.mem_roots (charpoly_monic _).ne_zero).trans (End.hasEigenvalue_iff_isRoot_charpoly _ _).symm
  let f : PadicAlgCl p →* ℝ := ⟨⟨fun a => ‖W.ι a‖ ^ 2, by simp⟩, by simp [mul_pow]⟩
  rw [← det_toMatrix (finBasis _ V), Matrix.det_eq_prod_roots_charpoly, charpoly_toMatrix, ← charpoly_natDegree (ρ x⁻¹), sp.natDegree_eq_card_roots, ← Multiset.prod_replicate _ q, ← Multiset.map_const'] at d
  replace d := (map_multiset_prod f _).symm.trans d
  have q0 := zero_lt_one.trans q1
  have lo : W.WeightsSatisfy ρ (1 ≤ ·) → f α = q := fun h => by
    have k : ∀ β ∈ (ρ x⁻¹).charpoly.roots, q ≤ f β := fun β u => (h x q β m ((rt β).1 u)).elim fun w c => (Real.self_le_rpow_of_one_le q1.le c.1).trans_eq c.2.symm
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((rt α).2 e)
    rw [ht] at d k
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at d
    have l := Multiset.prod_map_le_prod_map₀ (s := t) (fun _ => q) f (fun _ _ => q0.le) fun b m => k b (Multiset.mem_cons_of_mem m)
    exact (le_of_mul_le_mul_right (d.trans_le (mul_le_mul_of_nonneg_left l q0.le)) (lt_of_lt_of_le (by simp [pow_pos q0]) l)).antisymm (k α (Multiset.mem_cons_self _ _))
  rw [Real.rpow_one]
  refine h.elim (fun h => ?_) lo
  obtain ⟨w, h⟩ := (wt U _ _ s).2.1 h
  have k : ∀ β ∈ (ρ x⁻¹).charpoly.roots, f β = q ^ w := fun β u => (h x q β m ((rt β).1 u)).elim fun w c => c.1 ▸ c.2
  rw [Multiset.map_congr rfl k, Multiset.map_const', Multiset.map_const', Multiset.prod_replicate, Multiset.prod_replicate,
    pow_left_inj₀ (Real.rpow_nonneg q0.le _) q0.le (Multiset.card_pos_iff_exists_mem.2 ⟨α, (rt α).2 e⟩).ne'] at d
  exact (k α ((rt α).2 e)).trans d
theorem w_det (ax : W.Ax) (s : W.IsSheafRepresentation ρ) (x : U) (h : x.1 ∈ W.G) : IsOfFinOrder (ρ x).det := by
  obtain ⟨o, _, a, b⟩ := sh_iff.1 s
  have c : Continuous fun x => (ρ x).det := (Continuous.matrix_det (A := fun x => toMatrix (finBasis _ V) (finBasis _ V) (ρ x)) (continuous_matrix fun i k =>
    a (Matrix.entryLinearMap _ _ i k ∘ₗ (toMatrix (finBasis _ V) (finBasis _ V)).toLinearMap))).congr fun x => det_toMatrix _ _
  exact (MonoidHom.isOfFinOrder LinearMap.det ((ax.2.2.2.2.2.2.2.2.2 U _ ((algebraMap _ (End _ (PadicAlgCl p))).toMonoidHom.comp (LinearMap.det.comp ρ)) (sh_iff.2 ⟨o, inferInstance, fun l =>
    (c.mul_const (l 1)).congr fun x => by simp [Algebra.algebraMap_eq_smul_one], b.mono fun x u v => by simp [u v]⟩)).1 (finrank_self _) x h)).mono (by simp)
theorem isOfFinOrder_eigenvalue_of_stable_line [Pf E] (ax : W.Ax) (s : W.IsSheafRepresentation ρ) (U' : OpenSubgroup U) (v : V) (l : Dual (PadicAlgCl p) V) (l1 : l v = 1) (ev : ∀ y ∈ U', y.1 ∈ W.G → ∃ ε : PadicAlgCl p, ρ y v = ε • v)
    (x) (x1 : x ∈ U') (x2 : x.1 ∈ W.G) {δ : PadicAlgCl p} (e0 : ρ x v = δ • v) : IsOfFinOrder δ := by
  have := s.2.1
  have v0 : ∀ y, ρ y v ≠ 0 := fun y c => (w_ne y (fun e => by simp [e] at l1) (c.trans (zero_smul _ v).symm)).1 rfl
  have cj : Continuous fun y : U => l (ρ (y⁻¹ * x * y) v) := ((sh_iff.1 s).2.2.1.lin (applyₗ v) l).comp (by fun_prop)
  obtain ⟨N, n, hN⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₂ s.1 (P := fun y => ρ x (ρ y v) = δ • ρ y v) (by
    filter_upwards [U'.isOpen.mem_nhds U'.one_mem, (cj.continuousAt (x := 1)).preimage_mem_nhds
      ((((ρ x).finite_hasEigenvalue.subset (Set.sdiff_subset (t := {δ}))).isClosed.isOpen_compl).mem_nhds (by simp [e0, l1]))] with y a b
    obtain ⟨ε, c⟩ := ev (y⁻¹ * x * y) (mul_mem (mul_mem (inv_mem a) x1) a) (ax.1.conj_mem' _ x2 y)
    have d : ρ x (ρ y v) = ε • ρ y v := by rw [← map_smul, ← c, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]; simp [mul_assoc]
    simp only [Set.mem_preimage, c, map_smul, l1, smul_eq_mul, mul_one] at b
    exact (not_not.1 fun u => b ⟨w_ev (v0 y) d, u⟩ : ε = δ) ▸ d)
  let J := span (PadicAlgCl p) (Set.range fun y : N.toSubgroup => ρ ⟨y, n y.2⟩ v)
  obtain ⟨k, k0, m⟩ := exists_pos_pow_mem_openNormalSubgroup N x
  have st : ∀ y, J ≤ J.comap (ρ.comp (Subgroup.inclusion n) y) := fun y => span_le.2 (by rintro _ ⟨z, rfl⟩; exact subset_span ⟨y * z, LinearMap.congr_fun (map_mul ρ ⟨y, n y.2⟩ ⟨z, n z.2⟩) v⟩)
  have := w_det ax (sh_s (sh_res s n N.isOpen) J st) ⟨_, m⟩ (pow_mem x2 k)
  have pw : ∀ u ∈ (ρ x).eigenspace δ, ∀ k : ℕ, ρ (x ^ k) u = δ ^ k • u := fun u h k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, End.mul_apply, End.mem_eigenspace_iff.1 h, map_smul, ih, pow_succ', mul_smul]
  rw [show Representation.subrepresentation _ J st ⟨_, m⟩ = δ ^ k • .id from LinearMap.ext fun u => Subtype.ext
    (pw _ ((span_le (p := (ρ x).eigenspace δ)).2 (by rintro _ ⟨z, rfl⟩; exact End.mem_eigenspace_iff.2 (hN z z.2)) u.2) k), det_smul, det_id, mul_one] at this
  exact (this.of_pow (finrank_eq_zero.not.2 fun e => v0 _ (e.le (subset_span ⟨1, rfl⟩)))).of_pow k0.ne'
theorem df_holds : GeometricDeterminantsFinite := by
  intro p _ E _ _ _ W _ ax U V _ _ ρ U' A s h x x1 x2
  obtain ⟨o, _, a, b⟩ := sh_iff.1 s
  let e := finBasis (PadicAlgCl p) A
  let σ : U →* End (PadicAlgCl p) (⋀[PadicAlgCl p]^(finrank (PadicAlgCl p) A) V) := ⟨⟨fun x => exteriorPower.map _ (ρ x), by simp [End.one_eq_id]⟩, fun x y => by simp [End.mul_eq_comp]⟩
  have sσ : W.IsSheafRepresentation σ := sh_iff.2 ⟨o, inferInstance, weaklyContinuous_linearMap_of_apply fun v l => span_induction (p := fun v _ => Continuous fun x => l (σ x v)) (by
      rintro _ ⟨v, rfl⟩
      refine (continuous_finsetSum .univ fun r _ => (continuous_finsetProd .univ fun i _ => a.lin (applyₗ (v i)) ((finBasis _ V).coord (r i))).mul_const
        (l (exteriorPower.ιMulti _ _ (finBasis _ V ∘ r)))).congr fun x => ?_
      erw [exteriorPower.map_apply_ιMulti, show ρ x ∘ v = _ from funext fun i => ((finBasis (PadicAlgCl p) V).sum_repr _).symm, MultilinearMap.map_sum, map_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [MultilinearMap.map_smul_univ, map_smul]; rfl) (by simpa using continuous_const) (fun _ _ _ _ u v => by simp only [map_add]; exact u.add v)
      (fun c _ _ u => by simp only [map_smul]; exact u.const_smul c) ((exteriorPower.ιMulti_span _ _ _).ge mem_top), b.mono fun x u v => by simp [σ, u v, End.one_eq_id]⟩
  let ω := (exteriorPower.ιMulti (PadicAlgCl p) (finrank (PadicAlgCl p) A)).compLinearMap A.subtype
  obtain ⟨r, hr⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let l := exteriorPower.alternatingMapLinearEquiv (e.det.compLinearMap r)
  have l1 : l (ω e) = 1 := by simp [l, ω, show ∀ v : A, r v = v from LinearMap.congr_fun hr]; exact e.det_self
  have ev : ∀ y a b, σ y (ω e) = ((ρ y).restrict (h y a b)).det • ω e := fun y a b => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l => by
    have := DFunLike.congr_fun ((l.compAlternatingMap ω).eq_smul_basis_det e) ((ρ y).restrict (h y a b) ∘ e)
    rw [AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self, mul_one, smul_eq_mul, mul_comm] at this
    rw [map_sub, map_smul, sub_eq_zero]
    exact (congrArg l (exteriorPower.map_apply_ιMulti _ _)).trans this)
  exact isOfFinOrder_eigenvalue_of_stable_line ax sσ U' _ l l1 (fun y a b => ⟨_, ev y a b⟩) x x1 x2 (ev x x1 x2)
end ProPGrothendieck.MarkedExtensions₂.B
