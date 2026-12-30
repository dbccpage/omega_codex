import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Multiplicative Module Finset
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem tw_ext {W V : Type} [Group W] [TopologicalSpace W] [CompactSpace W] [CommGroup V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    {A : W →* V} (c : Continuous A) {ζ : W →* ℂ_[p]} (z : ζ ∈ FiniteOrderCharacters₂ p W) (k : ∀ y, A y = 1 → ζ y = 1) : ∃ ψ ∈ FiniteOrderCharacters₂ p V, ψ.comp A = ζ := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((z.isOpen_fiber 1).isClosed_compl.isCompact.image c).isClosed.isOpen_compl fun ⟨y, a, b⟩ => a (k y b)
  have := QuotientGroup.discreteTopology N.isOpen
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let F := (QuotientGroup.mk' N.toSubgroup).comp A
  obtain ⟨φ, e⟩ := MonoidHom.domRestrict_surjective ℂ_[p] F.range (F.rangeRestrict.liftOfSurjective F.rangeRestrict_surjective ⟨ζ.toHomUnits, fun y o => Units.ext (by_contra fun n =>
    hN ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val o)) ⟨y, n, rfl⟩)⟩)
  exact ⟨(Units.coeHom _).comp (φ.comp (QuotientGroup.mk' _)), ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp fun q => (φ q : ℂ_[p]),
    MonoidHom.ext fun y => congrArg Units.val ((DFunLike.congr_fun e (F.rangeRestrict y)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y))⟩
theorem pow_mem_finiteOrderCharacters {V : Type} [Group V] [TopologicalSpace V] {ζ : V →* ℂ_[p]} (z : ζ ∈ FiniteOrderCharacters₂ p V) (n : ℕ) : ζ ^ n ∈ FiniteOrderCharacters₂ p V :=
  show IsLocallyConstant _ from (funext (MonoidHom.pow_apply ζ n)).symm ▸ IsLocallyConstant.comp z (· ^ n)
omit hp in
theorem tw_t2 {X : Type} [TopologicalSpace X] [T2Space X] : T2Space (Multiplicative X) := ‹_›
attribute [local instance] tw_t2
theorem tw_orb {α : Type} (X : Finset α) {σ : α → α} (s : σ^[p] = id) (m : ∀ x ∈ X, σ x ∈ X) {F : α → ℂ_[p]} (i : ∀ x ∈ X, F (σ x) = F x) {M : ℝ} (M0 : 0 ≤ M) (a : ∀ x ∈ X, ‖F x‖ ≤ M)
    (b : ∀ x ∈ X, σ x = x → ‖F x‖ ≤ ‖(p : ℂ_[p])‖ * M) : ‖∑ x ∈ X, F x‖ ≤ ‖(p : ℂ_[p])‖ * M := by
  have j : σ.Injective := .of_comp (f := σ^[p - 1]) (by rw [← Function.iterate_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos, s]; exact Function.injective_id)
  rw [← sum_filter_add_sum_filter_not X fun x => σ x = x]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x o => b x (mem_filter.1 o).1 (mem_filter.1 o).2) ?_)
  refine (congrArg norm (sum_comp id F)).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v o => ?_)
  obtain ⟨x, o', rfl⟩ := mem_image.1 o
  have z : Set.MapsTo σ ((X.filter fun x => ¬ σ x = x).filter fun y => F y = F x) ((X.filter fun x => ¬ σ x = x).filter fun y => F y = F x) := fun y o => by
    simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at o ⊢
    exact ⟨⟨m y o.1.1, fun e => o.1.2 (j e)⟩, (i y o.1.1).trans o.2⟩
  have := Equiv.Perm.card_fixedPoints_modEq (f := z.restrict σ _ _) (p := p) (n := 1) (funext fun y => Subtype.ext (by
    rw [pow_one]; exact (congrArg (fun g => (g y).1) (z.iterate_restrict p)).trans (congrFun s _)))
  rw [Fintype.card_eq_zero_iff.2 (show IsEmpty (Function.fixedPoints (z.restrict σ _ _)) from ⟨fun y => (mem_filter.1 (mem_filter.1 y.1.2).1).2 (congrArg Subtype.val y.2)⟩), Nat.modEq_zero_iff_dvd] at this
  obtain ⟨k, e⟩ := this
  rw [(Fintype.card_coe _).symm.trans ((Fintype.card_congr' rfl).trans e), mul_smul, nsmul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_nsmul_le _ _).trans (a x (mem_filter.1 o').1)) (norm_nonneg _)
omit hp in
theorem tw_lin {k V : Type} [Field k] [AddCommGroup V] [Module k V] (J : Dual k V →ₗ[k] V) (j : Function.Injective J) (r : 2 < finrank k V) {u v : V} (u0 : u ≠ 0) (n : v ∉ k ∙ u) :
    ∃ f g : Dual k V, f u = 0 ∧ f v ≠ 0 ∧ g u ≠ 0 ∧ g (J f) = 0 := by
  have d {S : Submodule k V} {f : Dual k V} (h : S.map f = ⊥) {x} (m : x ∈ S) : f x = 0 := h.le ⟨x, m, rfl⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  obtain ⟨e, e1, e2⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (p := .span k (Set.range ![u, v])) (lt_top_iff_ne_top.2 fun h => r.not_ge ((finrank_top k V).symm.trans_le (h ▸ (finrank_range_le_card _).trans (by simp)))) inferInstance
  have a : e u = 0 := d e2 (Submodule.subset_span ⟨0, rfl⟩)
  have b : e v = 0 := d e2 (Submodule.subset_span ⟨1, rfl⟩)
  have c := d f2 (Submodule.mem_span_singleton_self u)
  by_contra! H
  have K f (a : f u = 0) (b : f v ≠ 0) : ∃ s : k, s • J f = u := Submodule.mem_span_singleton.1 (by_contra fun o =>
    let ⟨g, g1, g2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance; H f g a b g1 (d g2 (Submodule.mem_span_singleton_self _)))
  obtain ⟨s, hs⟩ := K f c f1
  obtain ⟨t, ht⟩ := K (f + e) (by simp [a, c]) (by simpa [b] using f1)
  have q : s • f = t • (f + e) := j (by rw [map_smul, map_smul, hs, ht])
  obtain rfl : s = t := by simpa [b, f1] using LinearMap.congr_fun q v
  rw [smul_add, left_eq_add, smul_eq_zero] at q
  exact q.elim (fun o => u0 (by rw [← hs, o, zero_smul])) e1
variable {I I' : Type} [Fintype I] [Fintype I']
abbrev twW (p : ℕ) [Fact p.Prime] (I : Type) : Type := Submodule ℤ_[p] (I → ℤ_[p]) × (Multiplicative (I → ℤ_[p]) →* ℂ_[p])
abbrev twS (B : Submodule ℤ_[p] (I → ℤ_[p])) : Prop := IsCutOutByPadicHoms p (ofAdd '' (B : Set (I → ℤ_[p])))
abbrev twI (M B : Submodule ℤ_[p] (I → ℤ_[p])) : ℕ := M.toAddSubgroup.relIndex B.toAddSubgroup
def twF (c : twW p I →₀ ℤ) (B : Submodule ℤ_[p] (I → ℤ_[p])) (t : I → ℤ_[p]) : ℂ_[p] := ∑ w ∈ c.support with w.1 = B, c w * w.2 (ofAdd (-t))
variable {B M : Submodule ℤ_[p] (I → ℤ_[p])} {t : I → ℤ_[p]} {c : twW p I →₀ ℤ}
omit [Fintype I] in
theorem tw_sat (s : twS B) {n : ℕ} (n0 : n ≠ 0) (m : n • t ∈ B) : t ∈ B := by_contra fun o => by
  obtain ⟨l, -, a, b⟩ := s (ofAdd t) fun ⟨_, x, e⟩ => o (ofAdd.injective e ▸ x)
  have := congrArg toAdd (b _ ⟨_, m, rfl⟩)
  rw [ofAdd_nsmul, map_pow, toAdd_pow, toAdd_one, smul_eq_zero_iff_right n0] at this
  exact a this
omit [Fintype I] in
theorem index_smul_mem₂ (m : t ∈ B) : twI M B • t ∈ M := (M.toAddSubgroup.addSubgroupOf B.toAddSubgroup).nsmul_index_mem ⟨t, m⟩
theorem tw_rk (i : twI M B ≠ 0) : finrank ℤ_[p] B ≤ finrank ℤ_[p] M :=
  LinearMap.finrank_le_finrank_of_injective (f := (twI M B • B.subtype).codRestrict M fun y => index_smul_mem₂ y.2) fun _ _ e => Subtype.ext (nsmul_right_injective i (congrArg Subtype.val e))
omit [Fintype I] in
theorem tw_inj {A : (I' → ℤ_[p]) →ₗ[ℤ_[p]] I → ℤ_[p]} {B : Submodule ℤ_[p] (I' → ℤ_[p])} (h : finrank ℤ_[p] B ≤ finrank ℤ_[p] (B.map A)) : Set.InjOn A B := by
  have := (LinearMap.ker (A.domRestrict B)).finrank_quotient_add_finrank
  rw [(A.domRestrict B).quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict] at this
  exact fun x a y b e => congrArg Subtype.val (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)) (show A.domRestrict B ⟨x, a⟩ = A.domRestrict B ⟨y, b⟩ from e))
omit [Fintype I] in
theorem transform_eq_of_support (s : ∀ w ∈ c.support, twS w.1) (m : t ∈ B) : ph c B t = twF c B t := by
  rw [twF, sum_filter]
  refine sum_congr rfl fun w o => ?_
  by_cases e : w.1 = B
  · simp [e, m]
  rw [if_neg e]
  refine ite_eq_right_iff.2 fun h => ?_
  rw [show w.1.toAddSubgroup.relIndex B.toAddSubgroup = 0 from by_contra fun n => e (h.1.antisymm fun y k => tw_sat (s w o) n (index_smul_mem₂ k))]
  simp
omit [Fintype I] in
theorem tw_nf (h : ∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ twS w.1) : ∃ d : twW p I →₀ ℤ, (∀ w ∈ d.support, (w.2 ∈ FiniteOrderCharacters₂ p _ ∧ twS w.1) ∧ ∃ t ∈ w.1, twF d w.1 t ≠ 0) ∧ ∀ ψ, va d ψ = va c ψ := by
  let R (w v : twW p I) := v.1 = w.1 ∧ v.2 ∈ FiniteOrderCharacters₂ p _ ∧ ∀ b ∈ w.1, v.2 (ofAdd b) = w.2 (ofAdd b)
  have r w (o : w ∈ c.support) : R w (Classical.epsilon (R w)) := Classical.epsilon_spec ⟨w, rfl, (h w o).1, fun _ _ => rfl⟩
  have s v (o : v ∈ (c.mapDomain fun w => Classical.epsilon (R w)).support) := mem_image.1 (Finsupp.mapDomain_support o)
  refine ⟨_, fun v o => ⟨let ⟨w, a, b⟩ := s v o; b ▸ ⟨(r w a).2.1, (r w a).1 ▸ (h w a).2⟩, by_contra fun n => Finsupp.mem_support_iff.1 o ?_⟩, fun ψ => ?_⟩
  · let χ (w : twW p I) : Multiplicative v.1 →* ℂ_[p] := w.2.comp (-v.1.subtype.toAddMonoidHom).toMultiplicative
    generalize c.mapDomain _ = d at s o n
    refine Int.cast_eq_zero (α := ℂ_[p]) |>.1 (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (Multiplicative v.1) ℂ_[p]).comp (fun w : d.support.filter (·.1 = v.1) => χ w) fun x y e => Subtype.ext ?_)
      (fun w => d w) (funext fun t => ?_) ⟨v, mem_filter.2 ⟨o, rfl⟩⟩)
    · obtain ⟨w, a, b⟩ := s _ (mem_filter.1 x.2).1
      obtain ⟨w', a', b'⟩ := s _ (mem_filter.1 y.2).1
      have x1 := b ▸ r w a
      have y1 := b' ▸ r w' a'
      have k : w.1 = w'.1 := x1.1.symm.trans ((mem_filter.1 x.2).2.trans ((mem_filter.1 y.2).2.symm.trans y1.1))
      have l : ∀ q ∈ w.1, w.2 (ofAdd q) = w'.2 (ofAdd q) := fun q m => by
        rw [← x1.2.2 q m, ← y1.2.2 q (k ▸ m), ← neg_neg q]
        exact DFunLike.congr_fun e (ofAdd ⟨-q, neg_mem ((x1.1.symm.trans (mem_filter.1 x.2).2).le m)⟩)
      rw [← b, ← b']
      exact congrArg _ (funext fun u => propext (and_congr (by rw [k]) (and_congr_right' (k ▸ forall₂_congr fun q m => by rw [l q m]))))
    · rw [Finset.sum_apply]
      exact (sum_coe_sort _ fun w : twW p I => (d w : ℂ_[p]) * w.2 (ofAdd (-t.toAdd.1))).trans (by_contra fun e => n ⟨_, t.toAdd.2, e⟩)
  · refine (Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by split_ifs <;> simp).trans (sum_congr rfl fun w o => if_congr ?_ rfl rfl)
    rw [(r w o).1]
    exact forall₂_congr fun b m => by rw [(r w o).2.2 b m]
omit [Fintype I] in
theorem eval_single_eq_ite (w : twW p I) (n : ℤ) (ψ) : va (.single w n) ψ = if ∀ b ∈ w.1, ψ (ofAdd b) = w.2 (ofAdd b) then n else 0 := by simp [va]
theorem sum_transform_eq_of_sum_eval_eq (uq : TransformUniqueRankLeOrder) {J J' : Type} (s : Finset J) (s' : Finset J') (w : J → twW p I) (w' : J' → twW p I) (n : J → ℤ) (n' : J' → ℤ) (h : ∀ j ∈ s, (w j).2 ∈ FiniteOrderCharacters₂ p _) (h' : ∀ j ∈ s', (w' j).2 ∈ FiniteOrderCharacters₂ p _) (sa : twS B)
    (e : ∀ ψ ∈ FiniteOrderCharacters₂ p _, ∑ j ∈ s, va (.single (w j) (n j)) ψ = ∑ j ∈ s', va (.single (w' j) (n' j)) ψ) (t) : ∑ j ∈ s, ph (.single (w j) (n j)) B t = ∑ j ∈ s', ph (.single (w' j) (n' j)) B t := by
  have a ψ (c : twW p I →₀ ℤ) : va c ψ = Finsupp.linearCombination ℤ (fun w => va (.single w 1) ψ) c := by simp [va, Finsupp.linearCombination_apply]
  have b (c : twW p I →₀ ℤ) : ph c B t = Finsupp.linearCombination ℤ (fun w => ph (.single w 1) B t) c := by simp [ph, Finsupp.linearCombination_apply, mul_assoc]
  have k : ∑ j ∈ s, Finsupp.single (w j) (n j) - ∑ j ∈ s', .single (w' j) (n' j) ∈ Finsupp.supported ℤ ℤ {w : twW p I | w.2 ∈ FiniteOrderCharacters₂ p _} :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun j o => Finsupp.single_mem_supported _ _ (h j o)) (Submodule.sum_mem _ fun j o => Finsupp.single_mem_supported _ _ (h' j o))
  have := uq p I _ B t (fun w o => (Finsupp.mem_supported ℤ _).1 k o) sa (.inl fun ψ m => by rw [a, map_sub, map_sum, map_sum]; simp only [← a, e ψ m, sub_self])
  rw [b, map_sub, map_sum, map_sum, sub_eq_zero] at this
  simpa only [← b] using this
def twX (d : twW p I' →₀ ℤ) (A : (I' → ℤ_[p]) →ₗ[ℤ_[p]] I → ℤ_[p]) (B : Submodule ℤ_[p] (I → ℤ_[p])) (t : I → ℤ_[p]) : Finset (Submodule ℤ_[p] (I' → ℤ_[p])) := (d.support.image Prod.fst).filter fun C => C.map A ≤ B ∧ t ∈ C.map A ∧ twI (C.map A) B ≠ 0
theorem tw_push (uq : TransformUniqueRankLeOrder) {d : twW p I' →₀ ℤ} (A : (I' → ℤ_[p]) →ₗ[ℤ_[p]] I → ℤ_[p]) (h : ∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ twS w.1) (h' : ∀ w ∈ d.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ finrank ℤ_[p] w.1 ≤ finrank ℤ_[p] B) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p _) {n : ℕ} (zn : ζ ^ n = 1)
    (e : ∀ ψ ∈ FiniteOrderCharacters₂ p _, va d (ψ.comp A.toAddMonoidHom.toMultiplicative) = ∑ a ∈ range n, va c (ψ * ζ ^ a)) (sa : twS B) (m : t ∈ B) (o : ζ (ofAdd t) = 1) :
    n * twF c B t = ∑ C ∈ twX d A B t, twI (C.map A) B * twF d C (Function.invFunOn A C t) := by
  let R (w : twW p I') (ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]) := ψ ∈ FiniteOrderCharacters₂ p _ ∧ ∀ b ∈ w.1, ψ (ofAdd (A b)) = w.2 (ofAdd b)
  have r w (k : w ∈ d.support.filter fun w => ∃ ψ, R w ψ) : R w (Classical.epsilon (R w)) := Classical.epsilon_spec (mem_filter.1 k).2
  have u := sum_transform_eq_of_sum_eval_eq uq (range n ×ˢ c.support) _ (fun j => (j.2.1, j.2.2 * ζ ^ (n - j.1))) (fun w => (w.1.map A, Classical.epsilon (R w))) (fun j => c j.2) d
    (fun j k => (h _ (mem_product.1 k).2).1.mul (pow_mem_finiteOrderCharacters z _)) (fun w k => (r w k).1) sa (fun ψ k => ?_) t
  · rw [sum_product, sum_filter, ← sum_fiberwise_of_maps_to (s := d.support) (g := Prod.fst) fun w => mem_image_of_mem _] at u
    rw [← transform_eq_of_support (fun w k => (h w k).2) m, twX, sum_filter]
    refine Eq.trans (by simp [ph, o]; exact .inl rfl) (u.trans (sum_congr rfl fun C k => ?_))
    simp only [ph, Finsupp.sum_single_index, Int.cast_zero, zero_mul, ite_self]
    split_ifs with q
    · rw [twF, mul_sum]
      refine sum_congr rfl fun w l' => ?_
      obtain ⟨l, rfl⟩ := mem_filter.1 l'
      have := isCompact_iff_compactSpace.1 (Submodule.isCompact_of_fg (IsNoetherian.noetherian w.1))
      obtain ⟨ψ, a, b⟩ := tw_ext (W := Multiplicative w.1) (A := (A.domRestrict w.1).toAddMonoidHom.toMultiplicative) (A.continuous_on_pi.comp continuous_subtype_val) (ζ := w.2.comp w.1.subtype.toAddMonoidHom.toMultiplicative)
        ((h' w l).1.comp_continuous continuous_subtype_val) fun y j => (congrArg (w.2 ∘ ofAdd) (tw_inj ((h' w l).2.trans (tw_rk q.2.2)) y.toAdd.2 (zero_mem _) (j.trans (map_zero A).symm))).trans (map_one _)
      have x : ∃ ψ, R w ψ := ⟨ψ, a, fun y j => DFunLike.congr_fun b (ofAdd ⟨y, j⟩)⟩
      have y := Function.invFunOn_pos q.2.1
      rw [if_pos x, if_pos ⟨q.1, q.2.1⟩, ← (r w (mem_filter.2 ⟨l, x⟩)).2 _ (neg_mem y.1), A.map_neg, y.2]
      ring
    · refine sum_eq_zero fun w l => ite_eq_right_iff.2 fun _ => ite_eq_right_iff.2 fun j => ?_
      rw [← (mem_filter.1 l).2] at q
      rw [show (w.1.map A).toAddSubgroup.relIndex B.toAddSubgroup = 0 from by_contra fun i => q ⟨j.1, j.2, i⟩]
      simp
  rw [sum_product, sum_filter]
  refine Eq.trans (sum_congr rfl fun a l => sum_congr rfl fun w _ => ?_) ((e ψ k).symm.trans (sum_congr rfl fun w l => ?_))
  · refine (eval_single_eq_ite _ _ _).trans (if_congr (forall₂_congr fun b _ => ?_) rfl rfl)
    have : ζ (ofAdd b) ^ (n - a) * ζ (ofAdd b) ^ a = 1 := by rw [← pow_add, Nat.sub_add_cancel (mem_range.1 l).le, ← MonoidHom.pow_apply, zn, MonoidHom.one_apply]
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply]
    exact ⟨fun j => by rw [j, mul_assoc, this, mul_one], fun j => by rw [← j, mul_assoc, mul_comm (_ ^ a), this, mul_one]⟩
  · split_ifs with x
    · refine (if_congr ?_ rfl rfl).trans (eval_single_eq_ite _ _ _).symm
      refine .trans (forall₂_congr fun b j => ?_) (Set.forall_mem_image (f := A) (s := w.1) (p := fun b => ψ (ofAdd b) = Classical.epsilon (R w) (ofAdd b))).symm
      rw [(r w (mem_filter.2 ⟨l, x⟩)).2 b j]
      rfl
    · exact if_neg fun j => x ⟨ψ, k, j⟩
end ProPGrothendieck.VirtuallySolubleAction
