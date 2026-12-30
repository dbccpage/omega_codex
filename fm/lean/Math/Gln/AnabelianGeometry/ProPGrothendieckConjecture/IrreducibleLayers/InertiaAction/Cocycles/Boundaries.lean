import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
theorem s2_one {C V : Type} [Field C] [AddCommGroup V] [Module C V] (B : Submodule C V) (R : V → V → Prop) (r : ∀ (a : C) c d c' d', R c d → R c' d' → R (c + a • c') (d + a • d'))
    (b : ∀ c d, R c d → c ∈ B → d ∈ B) (e : ∀ c d, R c d → ∃ μ : C, d - μ • c ∈ B) {c₀ d₀ c d} {s : C} (h₀ : R c₀ d₀) (n : c₀ ∉ B) (e₀ : d₀ - s • c₀ ∈ B) (h : R c d) : d - s • c ∈ B := by
  obtain ⟨μ, e1⟩ := e c d h
  obtain ⟨ν, e2⟩ := e _ _ (r 1 _ _ _ _ h h₀)
  have k : (ν - μ) • c + (ν - s) • c₀ ∈ B := by convert sub_mem (add_mem e1 e₀) e2 using 1; module
  by_cases o : ν = μ
  · subst o
    rw [sub_self, zero_smul, zero_add] at k
    exact sub_eq_zero.1 (not_not.1 fun q => n ((B.smul_mem_iff q).1 k)) ▸ e1
  replace o := sub_ne_zero.2 o
  replace k : c + ((ν - μ)⁻¹ * (ν - s)) • c₀ ∈ B := by simpa [smul_smul, inv_mul_cancel₀ o] using B.smul_mem (ν - μ)⁻¹ k
  convert sub_mem (sub_mem (b _ _ (r _ _ _ _ _ h h₀) k) (B.smul_mem ((ν - μ)⁻¹ * (ν - s)) e₀)) (B.smul_mem s k) using 1
  module
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O : OpenSubgroup X.F} {W K Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup K] [Module ℂ_[p] K] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {c c' d d' : X.F → W} {a : X.F →₀ ℂ_[p]}
variable (O ρ) in
def boundarySubmodule : Submodule ℂ_[p] (X.F → W) where
  carrier := {c | Bd O ρ c}
  add_mem' := fun ⟨v, h⟩ ⟨w, k⟩ => ⟨v + w, fun y m => by rw [Pi.add_apply, h y m, k y m, map_add]; abel⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun s _ ⟨v, h⟩ => ⟨s • v, fun y m => by rw [Pi.smul_apply, h y m, map_smul, smul_sub]⟩
theorem s2_tr (s : ℂ_[p]) (h : Tr ζ O c c') (k : Tr ζ O d d') : Tr ζ O (c + s • d) (c' + s • d') := by
  convert isTransform_sub h (isTransform_map (-s • .id) k) using 1 <;> ext <;> simp
theorem isAdmissibleCocycle_smul_add_smul (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (r s : ℂ_[p]) (h : IsAdmissibleCocycle O ρ c) (k : IsAdmissibleCocycle O ρ d) : IsAdmissibleCocycle O ρ (r • c + s • d) :=
  have := h.1.1
  ⟨isAdmissibleFunction_map (r • LinearMap.fst ℂ_[p] W W + s • LinearMap.snd ℂ_[p] W W) (((k3 p g n X O hp W W W c d).2 h.1).2.2.2.2 k.1).1, fun x m y m' => by
    simp only [Pi.add_apply, Pi.smul_apply, h.2 x m y m', k.2 x m y m', map_add, map_smul, smul_add]; abel⟩
theorem s2_two (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (f : (X.F → W) →ₗ[ℂ_[p]] ℂ_[p]) (h : ∃ c : Fin 2 → _, (∀ i, IsAdmissibleCocycle O ρ (c i)) ∧ ∀ a : Fin 2 → ℂ_[p], Bd O ρ (∑ i, a i • c i) → a = 0) :
    ∃ v, IsAdmissibleCocycle O ρ v ∧ ¬ Bd O ρ v ∧ f v = 0 := by
  obtain ⟨c, h, k⟩ := h
  by_cases o : f (c 0) = 0
  · exact ⟨_, h 0, fun b => one_ne_zero (congrFun (k ![1, 0] (by simpa using b)) 0), o⟩
  exact ⟨_, isAdmissibleCocycle_smul_add_smul hp k3 (-f (c 1)) (f (c 0)) (h 0) (h 1), fun b => o (congrFun (k ![-f (c 1), f (c 0)] (by simpa using b)) 1), by simp [mul_comm]⟩
theorem s2_lin (r s : ℂ_[p]) : ex (r • c + s • d) a = r • ex c a + s • ex d a := by
  simp [ex, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r, smul_comm s]
theorem s2_k (h : KillsModuleAndUnit O ρ a) {e : X.F → K} {f : X.F → Q} (u : Q) (t : K →ₗ[ℂ_[p]] Q) (o : ∀ y ∈ O, f y = u + t (e y)) : ex f a = t (ex e a) := by
  have := h.2.2
  simp only [ex, Finsupp.linearCombination_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this ⊢
  rw [Finset.sum_congr rfl fun y m => by rw [o y (h.1 y m)]]
  simp [Finset.sum_add_distrib, ← Finset.sum_smul, this]
theorem s2_kl (R : IsAdmissibleRepresentation₂ O ρ) (h : KillsModuleAndUnit O ρ a) {x} (m : x ∈ O) : ∃ b, KillsModuleAndUnit O ρ b ∧ ∀ v, IsAdmissibleCocycle O ρ v → ex v b = ρ x (ex v a) := by
  classical
  refine ⟨a.mapDomain (x * ·), ⟨fun y o => ?_, ?_, (Finsupp.linearCombination_mapDomain _ _ _).trans h.2.2⟩, fun v o => (Finsupp.linearCombination_mapDomain _ _ _).trans (s2_k h (v x) (ρ x) (o.2 x m))⟩
  · obtain ⟨y, q, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support o)
    exact mul_mem m (h.1 y q)
  refine (Finsupp.linearCombination_mapDomain _ _ _).trans ((s2_k h 0 (LinearMap.mulLeft _ (ρ x)) (e := ρ) fun y o => (R.2.2 x m y o).trans (zero_add _).symm).trans ?_)
  rw [h.2.1, map_zero]
theorem s2_key (pz : IsSemisimplePoint ζ) (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (v3 : ProPGrothendieck.IR.J2.V3) (S : IsSimpleOnOpenSubgroups O ρ) (N : HasNoTrivialFactor O ρ) {v u : X.F → W} {v' u' : X.F → Dual ℂ_[p] W} (h1 : IsAdmissibleCocycle O ρ v) (h2 : IsAdmissibleCocycle O ρ u) (h3 : IsAdmissibleCocycle O (hm ρ o1) v') (h4 : IsAdmissibleCocycle O (hm ρ o1) u')
    (n4 : ¬ Bd O (hm ρ o1) u') (H : ∀ a a', KillsModuleAndUnit O ρ a → KillsModuleAndUnit O ρ a' → ex (fun y => v' y ∘ₗ ρ y) a (ex v a') = ex (fun y => u' y ∘ₗ ρ y) a (ex u a')) :
    ∃ μ : ℂ_[p], Bd O ρ ((1 : ℂ_[p]) • u + -μ • v) ∧ (¬ Bd O ρ v → Bd O (hm ρ o1) (μ • u' + (-1 : ℂ_[p]) • v')) := by
  obtain ⟨A, B⟩ := v3 p g n X O hp ζ W pz ρ S.2.1 N
  replace A : ∀ v, IsAdmissibleCocycle O ρ v → (∀ a, KillsModuleAndUnit O ρ a → ex v a = 0) → Bd O ρ v := fun v a b => (A v ⊥ a b).imp fun _ o y m => sub_eq_zero.1 (o y m)
  replace H : ∀ a a', KillsModuleAndUnit O ρ a → KillsModuleAndUnit O ρ a' → ∀ (l : Dual ℂ_[p] W) w, l (ex v a') * ex (fun y => v' y ∘ₗ ρ y) a w = l (ex u a') * ex (fun y => u' y ∘ₗ ρ y) a w := fun a a' i j l w => by
    have : ∀ t ∈ Submodule.span ℂ_[p] (ρ '' O), ex (fun y => v' y ∘ₗ ρ y) a (t (ex v a')) = ex (fun y => u' y ∘ₗ ρ y) a (t (ex u a')) := fun t m => by
      induction m using Submodule.span_induction with
      | mem t m =>
        obtain ⟨x, m, rfl⟩ := m
        obtain ⟨b, b1, b2⟩ := s2_kl S.2.1 j m
        rw [← b2 v h1, ← b2 u h2, H a b i b1]
      | zero => simp
      | add _ _ _ _ x y => simp only [LinearMap.add_apply, map_add, x, y]
      | smul _ _ _ x => simp only [LinearMap.smul_apply, map_smul, x]
    simpa using this (l.smulRight w) ((S.2.2 O le_rfl).ge trivial)
  obtain ⟨a, i, o⟩ : ∃ a, KillsModuleAndUnit O ρ a ∧ ex (fun y => u' y ∘ₗ ρ y) a ≠ 0 := by simpa using mt (B u' h4) n4
  obtain ⟨w, o⟩ := DFunLike.ne_iff.1 o
  obtain ⟨μ, e⟩ : ∃ μ : ℂ_[p], ∀ a', KillsModuleAndUnit O ρ a' → ex u a' = μ • ex v a' := ⟨ex (fun y => v' y ∘ₗ ρ y) a w / ex (fun y => u' y ∘ₗ ρ y) a w, fun a' j =>
    sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm, H a a' i j, mul_div_cancel_right₀ _ o, sub_self])⟩
  refine ⟨μ, A _ (isAdmissibleCocycle_smul_add_smul hp k3 _ _ h2 h1) fun b j => by rw [s2_lin, e b j, one_smul, neg_smul, add_neg_cancel], fun k => B _ (isAdmissibleCocycle_smul_add_smul hp k3 _ _ h4 h3) fun b j => ?_⟩
  obtain ⟨a', i', o'⟩ : ∃ a, KillsModuleAndUnit O ρ a ∧ ex v a ≠ 0 := by simpa using mt (A v h1) k
  obtain ⟨l, o'⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 o')
  refine (s2_lin (c := fun y => u' y ∘ₗ ρ y) (d := fun y => v' y ∘ₗ ρ y) μ (-1)).trans (LinearMap.ext fun w => mul_left_cancel₀ o' ?_)
  have := H b a' j i' l w
  rw [e a' i', map_smul] at this
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this ⊢
  linear_combination -this
theorem s2_triv (S : IsSimpleOnOpenSubgroups O ρ) (N : 1 ∉ Submodule.span ℂ_[p] ((ρ · - 1) '' O)) : ∀ y ∈ O, ρ y = 1 := fun y m => by_contra fun o => N (by
  have := finite_of_module_finite_end S.2.1.1.1
  obtain ⟨w, o⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 o)
  obtain ⟨l, o⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 o)
  have i : ∀ x ∈ O, ρ x - 1 ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O) := fun x m => Submodule.subset_span ⟨x, m, rfl⟩
  have k : ∀ s ∈ Submodule.span ℂ_[p] (ρ '' O), ∀ t ∈ Submodule.span ℂ_[p] (ρ '' O), s * (ρ y - 1) * t ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O) := fun s a t b => by
    induction a, b using Submodule.span_induction₂ with
    | mem_mem s t a b =>
      obtain ⟨s, a, rfl⟩ := a
      obtain ⟨t, b, rfl⟩ := b
      convert sub_mem (i _ (mul_mem (mul_mem a m) b)) (i _ (mul_mem a b)) using 1
      rw [S.2.1.2.2 _ (mul_mem a m) t b, S.2.1.2.2 s a y m, S.2.1.2.2 s a t b]; noncomm_ring
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ a b => rw [add_mul, add_mul]; exact add_mem a b
    | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul_left r _ _ _ _ a => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ r a
    | smul_right r _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ r a
  let b := finBasis ℂ_[p] W
  rw [S.2.2 O le_rfl] at k
  convert sum_mem (t := Finset.univ) fun j _ => k (l.smulRight ((l ((ρ y - 1) w))⁻¹ • b j)) trivial ((b.coord j).smulRight w) trivial using 1
  ext x
  simp only [LinearMap.sum_apply, End.mul_apply, LinearMap.smulRight_apply, map_smul, smul_inv_smul₀ o, Basis.coord_apply, b.sum_repr, End.one_apply])
theorem s2_of (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts) (v1 : ProPGrothendieck.IR.J2.V1) (v2 : ProPGrothendieck.IR.J2.V2) (v3 : ProPGrothendieck.IR.J2.V3) : ProPGrothendieck.IR.J2.S2 := by
  intro p _ g n X O₀ hp ζ W _ _ pz ρ cf S₀
  obtain ⟨O, le, z, P⟩ := (v1 p g n X O₀ hp ζ W pz ρ cf S₀).1
  have := S₀.1
  have := finite_of_module_finite_end P.1.1.1
  replace P : ∀ V ≤ O, IsSemisimpleConjugatingPair ζ V ρ z := fun V o => (Pr_mono_and_Pi_iff pz hp pk P o).1
  have S : ∀ V ≤ O, IsSimpleOnOpenSubgroups V ρ := fun V o => ⟨S₀.1, (P V o).1, fun U q => S₀.2.2 U (q.trans (o.trans le))⟩
  have P1 : ∀ V : OpenSubgroup X.F, IsSemisimpleConjugatingPair ζ V o1 1 := fun V => ⟨⟨(k3 p g n X V hp W W _ 0 0).1 _ (.inl (.const 1)), rfl, fun _ _ _ _ => (mul_one _).symm⟩, End.isSemisimple_id, Tr_const₂ pz 1⟩
  have P' := fun V o => Pr_hm_hz pz hp pk (P V o) (P1 V)
  have sc : ∀ V ≤ O, ∀ t, (∀ y ∈ V, Commute t (ρ y)) → ∃ s : ℂ_[p], t = s • 1 := fun V o t h => by
    refine ((Algebra.IsCentral.mem_center_iff ℂ_[p]).1 (Subalgebra.mem_center_iff.2 fun b => ?_)).imp fun s e => e.trans (Algebra.algebraMap_eq_smul_one s)
    exact (show Submodule.span ℂ_[p] (ρ '' V) ≤ (Subalgebra.centralizer ℂ_[p] {t}).toSubmodule from Submodule.span_le.2 (by
      rintro _ ⟨y, m, rfl⟩ _ rfl; exact h y m)) (((S V o).2.2 V le_rfl).ge trivial) t rfl |>.symm
  by_cases N : ¬ HasNoTrivialFactor O ρ
  · obtain ⟨V, o, N⟩ : ∃ V ≤ O, 1 ∉ Submodule.span ℂ_[p] ((ρ · - 1) '' V) := by simpa [HasNoTrivialFactor] using N
    have t := s2_triv (S V o) N
    replace sc := fun a => sc V o a fun y m => t y m ▸ Commute.one_right a
    have I := (v1 p g n X V hp ζ W pz ρ cf (S V o)).2 z (P V o)
    have zz : ∀ a, (hz z z).1 a = a := fun a => LinearMap.ext fun w => by
      obtain ⟨s, rfl⟩ := sc a
      exact (congrArg z.1 (map_smul z.inv s w).symm).trans (unit_end_val_apply_inv z _)
    obtain ⟨w, w0⟩ := exists_ne (0 : W)
    obtain ⟨l, l0⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℂ_[p] w).1 w0)
    refine ⟨V, o.trans le, 1, (((pk p g n X V hp ζ _ pz W _ ρ I.1.1 (P V o).1).2 _ 1 I.1).2.2.2 (LinearMap.applyₗ w) (fun y m => ?_) I).2 ⟨(injective_iff_map_eq_zero _).2 fun a e => ?_,
      fun x => ⟨l.smulRight ((l w)⁻¹ • x), smul_inv_smul₀ l0 x⟩⟩ (LinearMap.ext fun a => LinearMap.congr_fun (zz a) w),
      (((pk p g n X V hp ζ _ pz _ _ _ I.1.1 (P' V o).1).2 _ _ I.1).2.2.2 (LinearMap.llcomp _ W W _ l) (fun y m => ?_) I).2 ⟨(injective_iff_map_eq_zero _).2 fun a e => ?_,
      fun x => ⟨x.smulRight ((l w)⁻¹ • w), LinearMap.ext fun y => by simp [l0]⟩⟩ (LinearMap.ext fun a => LinearMap.ext fun x => congrArg (fun b : End ℂ_[p] W => l (b x)) (zz a))⟩
    · ext; simp [hm, t _ (inv_mem m)]
    · obtain ⟨s, rfl⟩ := sc a
      rw [(smul_eq_zero.1 (show s • w = 0 from e)).resolve_right w0, zero_smul]
    · ext; simp [hm, t _ m]
    · obtain ⟨s, rfl⟩ := sc a
      rw [(smul_eq_zero.1 ((map_smul l s w).symm.trans (LinearMap.congr_fun e w))).resolve_right l0, zero_smul]
  replace N : ∀ V ≤ O, HasNoTrivialFactor V ρ := fun V o U q => not_not.1 N U (q.trans o)
  have F := fun V o => fa p g n X V hp ζ W pz W ρ ρ (P V o).1 (P V o).1
  have F' := fun V o => fa p g n X V hp ζ _ pz W _ ρ (P' V o).1 (P V o).1
  have G := fun V o c a => (((pk p g n X V hp ζ W pz W ρ ρ (P V o).1 (P V o).1).2 z z (P V o)).2.1 c a).1
  have G' := fun V o c a => (((pk p g n X V hp ζ _ pz W _ ρ (P' V o).1 (P V o).1).2 _ z (P' V o)).2.1 c a).1
  have rs : ∀ {Q : Type} [AddCommGroup Q] [Module ℂ_[p] Q] {τ} {c : X.F → Q} {V U}, U ≤ V → IsAdmissibleCocycle V τ c → IsAdmissibleCocycle U τ c := fun {Q _ _ τ c V U} q a =>
    ⟨((k3 p g n X V hp Q Q W c c).2 a.1).1 U q, fun x m y m' => a.2 x (q m) y (q m')⟩
  have key : ∀ V ≤ O, ∃ β : (X.F → W) →ₗ[ℂ_[p]] (X.F → Dual ℂ_[p] W) →ₗ[ℂ_[p]] ℂ_[p], ∀ v v' w w', IsAdmissibleCocycle V ρ v → IsAdmissibleCocycle V (hm ρ o1) v' → β v v' = 0 → Tr ζ V v w → Tr ζ V v' w' → ¬ Bd V (hm ρ o1) v' →
      ∃ μ : ℂ_[p], (fun y => z.inv (w y)) - μ • v ∈ boundarySubmodule V ρ ∧ (¬ Bd V ρ v → Bd V (hm ρ o1) (μ • (fun y => (hz z 1).inv (w' y)) + (-1 : ℂ_[p]) • v')) := fun V o => by
    refine (v2 p g n X V hp ζ W pz ρ cf z (P V o) (N V o) (sc V o)).imp fun β h v v' w w' a a' b t t' k => ?_
    obtain ⟨U, q, H⟩ := h v v' w w' a a' b t t'
    have u := (G V o v a w t).1
    have u' := G' V o v' a' w' t'
    obtain ⟨μ, x, y⟩ := s2_key pz hp k3 v3 (S U (q.trans o)) (N U (q.trans o)) (rs q a) (rs q u) (rs q a') (rs q u'.1) (fun e => k (u'.2.2 ((F' V o).2.1 U q _ u'.1 e)))
      fun b b' i j => (H b b' i j).trans (congrArg _ (s2_k j 0 z.inv fun _ _ => (zero_add _).symm).symm)
    refine ⟨μ, ?_, fun e => (F' V o).2.1 U q _ (isAdmissibleCocycle_smul_add_smul hp k3 _ _ u'.1 a') (y (mt ((F V o).2.1 U q _ a) e))⟩
    have := (F V o).2.1 U q _ (isAdmissibleCocycle_smul_add_smul hp k3 _ _ u a) x
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at this
  obtain ⟨V₁, T⟩ := (F O le_rfl).2.2.1
  obtain ⟨V₂, T'⟩ := (F' O le_rfl).2.2.1
  obtain ⟨V, o, T, T'⟩ : ∃ V ≤ O, (∀ U ≤ V, ∀ f : _ →ₗ[ℂ_[p]] ℂ_[p], ∃ v, IsAdmissibleCocycle U ρ v ∧ ¬ Bd U ρ v ∧ f v = 0) ∧ ∀ U ≤ V, ∀ f : _ →ₗ[ℂ_[p]] ℂ_[p], ∃ v, IsAdmissibleCocycle U (hm ρ o1) v ∧ ¬ Bd U (hm ρ o1) v ∧ f v = 0 :=
    ⟨(O ⊓ V₁) ⊓ (O ⊓ V₂), inf_le_left.trans inf_le_left, fun U q f => s2_two hp k3 f (T U (q.trans inf_le_left) ‹_›), fun U q f => s2_two hp k3 f (T' U (q.trans inf_le_right) inferInstance)⟩
  have ei : ∀ U ≤ V, ∀ v w, IsAdmissibleCocycle U ρ v → Tr ζ U v w → ∃ μ : ℂ_[p], (fun y => z.inv (w y)) - μ • v ∈ boundarySubmodule U ρ := fun U q v w a t => by
    obtain ⟨β, h⟩ := key U (q.trans o)
    obtain ⟨v', a', k, b⟩ := T' U q (β v)
    obtain ⟨w', t'⟩ := (k4 p g n X U hp ζ _ pz v' a'.1).2.1
    exact (h v v' w w' a a' b t t' k).imp fun _ => And.left
  obtain ⟨v₀, a₀, k₀, -⟩ := T V le_rfl 0
  obtain ⟨w₀, t₀⟩ := (k4 p g n X V hp ζ _ pz v₀ a₀.1).2.1
  obtain ⟨s, e₀⟩ := ei V le_rfl v₀ w₀ a₀ t₀
  have s0 : s ≠ 0 := fun x => k₀ ((G V o v₀ a₀ w₀ t₀).2.2 (by rwa [x, zero_smul, sub_zero] at e₀))
  have al : ∀ U ≤ V, ∀ v w, IsAdmissibleCocycle U ρ v → Tr ζ U v w → (fun y => z.inv (w y)) - s • v ∈ boundarySubmodule U ρ := fun U q v w a t =>
    s2_one (boundarySubmodule U ρ) (fun c d => IsAdmissibleCocycle U ρ c ∧ ∃ w, Tr ζ U c w ∧ d = fun y => z.inv (w y))
      (by
        rintro r c _ c' _ ⟨a, w, t, rfl⟩ ⟨a', w', t', rfl⟩
        exact ⟨by simpa using isAdmissibleCocycle_smul_add_smul hp k3 1 r a a', _, s2_tr r t t', funext fun y => by simp⟩)
      (by rintro c _ ⟨a, w, t, rfl⟩ b; exact (G U (q.trans o) c a w t).2.1 b) (by rintro c _ ⟨a, w, t, rfl⟩; exact ei U q c w a t)
      ⟨rs q a₀, w₀, fun l y m => t₀ l y (q m), rfl⟩ (mt ((F V o).2.1 U q _ a₀) k₀) (e₀.imp fun _ h y m => h y (q m)) ⟨a, w, t, rfl⟩
  let φ : (End ℂ_[p] W)ˣ := Units.map (algebraMap ℂ_[p] (End ℂ_[p] W)).toMonoidHom (Units.mk0 s s0)
  have Z : IsSemisimpleConjugatingPair ζ V ρ (z * φ) := Pr_mul_of_commute_semisimple (P V o) (End.IsSemisimple_smul s End.isSemisimple_id) (Units.ext (Algebra.commutes s _)) fun y _ => Algebra.commutes s _
  refine ⟨V, o.trans le, z * φ, ⟨Z, fun U q c c' a t => ?_⟩, Pr_hm_hz pz hp pk Z (P1 V), fun U q c c' a t => ?_⟩
  · convert (boundarySubmodule U ρ).smul_mem s⁻¹ (al U q c c' a t) using 1
    rw [smul_sub, inv_smul_smul₀ s0]; rfl
  suffices Bd U (hm ρ o1) (s • (fun y => (hz z 1).inv (c' y)) + (-1 : ℂ_[p]) • c) by
    convert this using 1
    ext y w
    show c' y (z.1 (s • w)) - _ = s • c' y (z.1 w) + _
    simp [sub_eq_add_neg]
  by_cases k : Bd U (hm ρ o1) c
  · exact (boundarySubmodule U _).add_mem ((boundarySubmodule U _).smul_mem _ ((G' U (q.trans o) c a c' t).2.1 k)) ((boundarySubmodule U _).smul_mem _ k)
  obtain ⟨β, h⟩ := key U (q.trans o)
  obtain ⟨v, a', k', b⟩ := T U q (β.flip c)
  obtain ⟨w, t'⟩ := (k4 p g n X U hp ζ _ pz v a'.1).2.1
  obtain ⟨μ, x, y⟩ := h v c w c' a' a b t' t k
  have := sub_mem x (al U q v w a' t')
  rw [sub_sub_sub_cancel_left, ← sub_smul] at this
  exact sub_eq_zero.1 (not_not.1 fun e => k' (((boundarySubmodule U ρ).smul_mem_iff e).1 this)) ▸ y k'
end ProPGrothendieck.IR.J2
