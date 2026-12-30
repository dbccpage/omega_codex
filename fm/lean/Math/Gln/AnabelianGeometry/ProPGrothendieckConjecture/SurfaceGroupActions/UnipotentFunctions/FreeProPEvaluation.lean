import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
section
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V]
variable (p) in
def IsFreeProPOn₄ (z : I → V) : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : I → P, ∃! t : V →* P, IsLocallyConstant t ∧ t ∘ z = α
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {z : I → V} (hP : ProP p V) (h : IsFreeProPOn₄ p z)
include hP h
theorem mem_closed_subgroup_of_generators (D : Subgroup V) (c : IsClosed (D : Set V)) (a : ∀ i, z i ∈ D) (y) : y ∈ D := by
  by_contra hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => y * n) ⁻¹' (D : Set V)ᶜ)
    (c.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  let m := QuotientGroup.mk' N.toSubgroup
  have : Finite (V ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have g : IsPGroup p (V ⧸ N.toSubgroup) := let ⟨_, e⟩ := hP _ N.isOpen N.isNormal'; .of_card e
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := h (D.map m) (g.to_subgroup _) fun i => ⟨m (z i), _, a i, rfl⟩
  have e := (h _ g _).unique (y₁ := (D.map m).subtype.comp t) (y₂ := m) ⟨t1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun t2 i)⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ _ N.isOpen, rfl⟩
  obtain ⟨d, hd, hm⟩ := (t y).2
  exact hN (QuotientGroup.eq.1 ((DFunLike.congr_fun e y).symm.trans hm.symm :)) (by simpa using hd)
theorem mem_closed_submonoid_of_generators₂ (D : Submonoid V) (c : IsClosed (D : Set V)) (a : ∀ i, z i ∈ D) (y) : y ∈ D :=
  mem_closed_subgroup_of_generators hP h ⟨D, fun {x} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem u n) c ((closure_range_zpow_eq_pow x).le (subset_closure ⟨-1, zpow_neg_one x⟩))⟩ c a y
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem mem_closed_subgroup_of_frame_generators (D : Subgroup X.Q) (c : IsClosed (D : Set X.Q)) (h : ∀ i, X.z i ∈ D) (y) : y ∈ D := mem_closed_subgroup_of_generators X.pro X.fr D c h y
theorem ev_nn {M δ : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.2 [] 1)
theorem ev_mono {M δ M' δ' : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) (a : M ≤ M') (b : δ ≤ δ') (c : 0 ≤ δ') : HasAugmentationDecay M' δ' f := by
  refine ⟨h.1, fun l y => (h.2 l y).trans ?_⟩
  have m := ev_nn h
  rcases le_or_gt 0 δ with d | d
  · gcongr; exact m.trans a
  · have := (norm_nonneg _).trans (h.2 [1] 1)
    obtain rfl : M = 0 := by simp only [List.length_singleton, pow_one] at this; nlinarith
    rw [zero_mul]; positivity
theorem hasAugmentationDecay_add {M M' δ : ℝ} {f h : X.F} (a : HasAugmentationDecay M δ f) (b : HasAugmentationDecay M' δ h) : HasAugmentationDecay (M + M') δ (f + h) := ⟨a.1.add b.1, fun l y => by
  rw [show IteratedDifference₂ l (f + h) = IteratedDifference₂ l f + IteratedDifference₂ l h from (iteratedDifferenceLinearMap l).map_add f h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a.2 l y) (b.2 l y))⟩
theorem hasAugmentationDecay_smul {M δ : ℝ} {f : X.F} (c : ℂ_[p]) (a : HasAugmentationDecay M δ f) : HasAugmentationDecay (‖c‖ * M) δ (c • f) := ⟨a.1.const_smul c, fun l y => by
  rw [show IteratedDifference₂ l (c • f) = c • IteratedDifference₂ l f from (iteratedDifferenceLinearMap l).map_smul c f, mul_assoc, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (a.2 l y) (norm_nonneg _)⟩
theorem hasAugmentationDecay_zero (δ : ℝ) : HasAugmentationDecay 0 δ (0 : X.F) := ⟨continuous_const, fun l y => by rw [show IteratedDifference₂ l (0 : X.F) = 0 from (iteratedDifferenceLinearMap l).map_zero]; simp⟩
variable (X) in
def evS : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ M, ∃ δ < 1, HasAugmentationDecay M δ f}
  zero_mem' := ⟨0, 0, zero_lt_one, hasAugmentationDecay_zero 0⟩
  add_mem' := fun ⟨_, δ, a, b⟩ ⟨_, ε, c, d⟩ => ⟨_, max 0 (max δ ε), by simp [a, c], hasAugmentationDecay_add (ev_mono b le_rfl (by simp) (by simp)) (ev_mono d le_rfl (by simp) (by simp))⟩
  smul_mem' c _ := fun ⟨_, δ, a, b⟩ => ⟨_, δ, a, hasAugmentationDecay_smul c b⟩
def evP (O : Subgroup X.Q) (c : ℕ) : Submodule ℂ_[p] X.F where
  carrier := {f | IsKilledByIteratedDifferences O c f}
  zero_mem' := ⟨continuous_const, fun l _ _ => (iteratedDifferenceLinearMap l).map_zero⟩
  add_mem' a b := ⟨a.1.add b.1, fun l u v => ((iteratedDifferenceLinearMap l).map_add _ _).trans (by rw [show iteratedDifferenceLinearMap l _ = 0 from a.2 l u v, show iteratedDifferenceLinearMap l _ = 0 from b.2 l u v, add_zero])⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun l u v => ((iteratedDifferenceLinearMap l).map_smul _ _).trans (by rw [show iteratedDifferenceLinearMap l _ = 0 from a.2 l u v, smul_zero])⟩
theorem unipotent_mono {O N : Subgroup X.Q} {c d : ℕ} {f : X.F} (h : IsKilledByIteratedDifferences O c f) (a : N ≤ O) (b : c ≤ d) : IsKilledByIteratedDifferences N d f := by
  refine ⟨h.1, ?_⟩
  induction b with
  | refl => exact fun l u v => h.2 l u fun x m => a (v x m)
  | step _ i =>
    rintro (_ | ⟨x, l⟩) u v
    · simp at u
    · funext y; simp [IteratedDifference₂, i l (by simpa using u) fun z m => v z (by simp [m])]
structure EvOp (T : X.F → X.F) : Prop where
  add : ∀ f ∈ evS X, ∀ h ∈ evS X, T (f + h) = T f + T h
  smul : ∀ (c : ℂ_[p]), ∀ f ∈ evS X, T (c • f) = c • T f
  bd : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (T f)
  pl : ∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c (T f)
  cop : ∀ (κ : Type) [Fintype κ] (m : X.Q → X.Q → X.Q) (R : X.Q → X.Q → Prop), (∀ e x y, R x y → X.κ e (m x y) = m (X.κ e x) (X.κ e y) ∧ R (X.κ e x) (X.κ e y)) →
    ∀ (u v : κ → X.F) f, (∀ k, u k ∈ evS X ∧ v k ∈ evS X) → f ∈ evS X → (∀ x y, R x y → f (m x y) = ∑ k, u k x * v k y) →
    ∀ x y, R x y → T f (m x y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y)
theorem EvOp.mem {T : X.F → X.F} (h : EvOp T) {f} : f ∈ evS X → T f ∈ evS X := fun ⟨_, δ, a, b⟩ => let ⟨ε, c, _, d⟩ := h.bd δ a; ⟨_, ε, c, d _ _ b⟩
theorem EvOp.lin {T : X.F → X.F} (h : EvOp T) : ∃ L : X.F →ₗ[ℂ_[p]] X.F, ∀ f ∈ evS X, T f = L f := by
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := evS X) ⟨⟨fun f => T f, fun f g => h.add _ f.2 _ g.2⟩, fun c f => h.smul c _ f.2⟩
  exact ⟨L, fun f m => (LinearMap.congr_fun e ⟨f, m⟩).symm⟩
theorem mem_evS_of_unipotent (an : LogarithmConvergenceBounds₂) {O : Subgroup X.Q} {c f} (o : IsOpen (O : Set X.Q)) (h : IsKilledByIteratedDifferences O c f) : f ∈ evS X := ((an p X).2 O c o).1 f h
theorem ev_lim (an : LogarithmConvergenceBounds₂) (e : X.E) {f} (h : f ∈ evS X) (q) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) atTop (nhds (ActionLogarithm₂ e f q)) :=
  let ⟨_, δ, a, b⟩ := h; let ⟨_, _, _, d⟩ := (an p X).1 δ a; (d e _ f b).2.tendsto_at q
theorem tendsto_action_pow_prime_pow₂ (an : LogarithmConvergenceBounds₂) (e : X.E) {f} (h : f ∈ evS X) (q) : Tendsto (fun k : ℕ => f (X.κ (e ^ p ^ k) q)) atTop (nhds (f q)) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  simpa [p0] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul (ev_lim an e h q)).add_const (f q)
theorem evOp_log_action (an : LogarithmConvergenceBounds₂) (e : X.E) : EvOp (ActionLogarithm₂ e) where
  add f a h b := funext fun q => Tendsto.limUnder_eq (((ev_lim an e a q).add (ev_lim an e b q)).congr fun k => by simp only [Pi.add_apply]; ring)
  smul c f a := funext fun q => Tendsto.limUnder_eq (((ev_lim an e a q).const_mul c).congr fun k => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  bd δ a := let ⟨ε, b, C, d⟩ := (an p X).1 δ a; ⟨ε, b, C, fun M f h => (d e M f h).1⟩
  pl O c f o h := ((an p X).2 O c o).2.1 f e h
  cop κ _ m R r u v f a _ d x y s := Tendsto.limUnder_eq ((tendsto_finsetSum _ fun k _ => ((ev_lim an e (a k).1 x).mul (tendsto_action_pow_prime_pow₂ an e (a k).2 y)).add
    ((ev_lim an e (a k).2 y).const_mul (u k x))).congr fun k => by
      rw [(r _ x y s).1, d _ _ (r _ x y s).2, d _ _ s, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
theorem ev_op_zero : EvOp fun _ : X.F => 0 :=
  ⟨by simp, by simp, fun δ a => ⟨δ, a, 0, fun _ _ _ => by simpa using hasAugmentationDecay_zero δ⟩, fun O c _ _ _ => (evP O c).zero_mem, by simp⟩
theorem ev_bd_add {T U : X.F → X.F} (c : ℂ_[p]) (a : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (T f)) (b : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (U f)) :
    ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (T f + c • U f) := fun δ h => by
  obtain ⟨ε, a1, C, a2⟩ := a δ h
  obtain ⟨ε', b1, C', b2⟩ := b δ h
  exact ⟨max 0 (max ε ε'), by simp [a1, b1], C + ‖c‖ * C', fun M f t => by
    rw [add_mul, mul_assoc]; exact hasAugmentationDecay_add (ev_mono (a2 M f t) le_rfl (by simp) (by simp)) (hasAugmentationDecay_smul c (ev_mono (b2 M f t) le_rfl (by simp) (by simp)))⟩
theorem EvOp.comb {T U : X.F → X.F} (a : EvOp T) (b : EvOp U) (c : ℂ_[p]) : EvOp fun f => T f + c • U f where
  add f s h t := by rw [a.add f s h t, b.add f s h t]; module
  smul d f s := by rw [a.smul d f s, b.smul d f s]; module
  bd := ev_bd_add c a.bd b.bd
  pl O d f o h := (evP O d).add_mem (a.pl O d f o h) ((evP O d).smul_mem c (b.pl O d f o h))
  cop κ _ m R r u v f s t d x y w := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a.cop κ m R r u v f s t d x y w, b.cop κ m R r u v f s t d x y w, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem EvOp.br {T U : X.F → X.F} (a : EvOp T) (b : EvOp U) : EvOp fun f => U (T f) - T (U f) := by
  have bd : ∀ {T U : X.F → X.F}, EvOp T → EvOp U → ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (U (T f)) := fun a b δ h => by
    obtain ⟨ε, a1, C, a2⟩ := a.bd δ h
    obtain ⟨ε', b1, C', b2⟩ := b.bd ε a1
    exact ⟨ε', b1, C' * C, fun M f t => mul_assoc C' C M ▸ b2 _ _ (a2 M f t)⟩
  refine ⟨fun f s h t => ?_, fun d f s => ?_, ?_, fun O d f o h => (evP O d).sub_mem (b.pl O d _ o (a.pl O d f o h)) (a.pl O d _ o (b.pl O d f o h)), fun κ _ m R r u v f s t d x y w => ?_⟩
  · rw [a.add f s h t, b.add f s h t, a.add _ (b.mem s) _ (b.mem t), b.add _ (a.mem s) _ (a.mem t)]; abel
  · rw [a.smul d f s, b.smul d f s, a.smul d _ (b.mem s), b.smul d _ (a.mem s), smul_sub]
  · simpa [sub_eq_add_neg] using ev_bd_add (-1) (bd a b) (bd b a)
  have k : ∀ {T U : X.F → X.F}, EvOp T → EvOp U → U (T f) (m x y) = ∑ k, (U (T (u k)) x * v k y + T (u k) x * U (v k) y + (U (u k) x * T (v k) y + u k x * U (T (v k)) y)) := fun {T U} a b => by
    rw [b.cop (κ ⊕ κ) m R r (Sum.elim (T ∘ u) u) (Sum.elim v (T ∘ v)) (T f) (by rintro (k | k); exacts [⟨a.mem (s k).1, (s k).2⟩, ⟨(s k).1, a.mem (s k).2⟩]) (a.mem t)
      (fun x y w => by rw [a.cop κ m R r u v f s t d x y w, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl) x y w, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  simp only [Pi.sub_apply, k a b, k b a, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ev_wd (an : LogarithmConvergenceBounds₂) (w : FreeMagma X.E) : EvOp (wd w) := by
  induction w with
  | ih1 e => exact evOp_log_action an e
  | ih2 u v a b => exact a.br b
theorem ev_sum {ι : Type} {T : ι → X.F → X.F} (h : ∀ i, EvOp (T i)) (x : ι →₀ ℚ_[p]) : EvOp fun f => x.sum fun u c => c • T u f := by
  classical
  unfold Finsupp.sum
  induction x.support using Finset.induction_on with
  | empty => simpa using ev_op_zero
  | insert i s n a => simpa [Finset.sum_insert n, add_comm] using a.comb (h i) (algebraMap _ _ (x i))
theorem ev_ev (an : LogarithmConvergenceBounds₂) (w : WordCombination X) : EvOp (ev w) := ev_sum (fun u => ev_wd an u.1) w
theorem EvOp.co {T : X.F → X.F} (h : EvOp T) {κ : Type} [Fintype κ] {u v : κ → X.F} {f} (a : ∀ k, u k ∈ evS X ∧ v k ∈ evS X) (b : f ∈ evS X)
    (c : ∀ x y, f (x * y) = ∑ k, u k x * v k y) (x y) : T f (x * y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y) :=
  h.cop κ (· * ·) (fun _ _ => True) (fun _ _ _ _ => ⟨map_mul _ _ _, trivial⟩) u v f a b (fun x y _ => c x y) x y trivial
theorem EvOp.mul {T : X.F → X.F} (h : EvOp T) {u v : X.F} (a : u ∈ evS X) (b : v ∈ evS X) (c : u * v ∈ evS X) : T (u * v) = T u * v + u * T v := funext fun x => by
  simpa using h.cop Unit (fun x _ => x) Eq (fun _ _ _ e => ⟨rfl, e ▸ rfl⟩) (fun _ => u) (fun _ => v) _ (fun _ => ⟨a, b⟩) c (fun x y e => by simp [e]) x x rfl
theorem ev_wd_inv (w : FreeMagma X.E) (f : X.F) : wd w (fun q => f q⁻¹) = fun q => wd w f q⁻¹ := by
  induction w generalizing f with
  | ih1 e => funext q; simp [wd, ActionLogarithm₂]
  | ih2 u v a b => exact funext fun q => show wd v (wd u _) q - wd u (wd v _) q = wd v (wd u f) q⁻¹ - wd u (wd v f) q⁻¹ by simp only [a, b]
theorem ev_ev_inv (w : WordCombination X) (f : X.F) (q) : ev w (fun q => f q⁻¹) q = ev w f q⁻¹ := by simp [ev, Finsupp.sum, ev_wd_inv]
variable {σ n : Type} [Fintype n] [DecidableEq n]
variable (X σ) in
def evR (S : Submodule ℂ_[p] X.F) : Submodule (PS p σ) (X.Q → PS p σ) where
  carrier := {a | ∀ I, (fun q => a q I) ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' a b I := S.add_mem (a I) (b I)
  smul_mem' r a h I := by
    classical
    show (fun y => MvPowerSeries.coeff I (r * a y)) ∈ S
    simp only [MvPowerSeries.coeff_mul]
    rw [show (fun y => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, MvPowerSeries.coeff x.1 r * MvPowerSeries.coeff x.2 (a y)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, MvPowerSeries.coeff x.1 r • fun y => a y x.2 from funext fun y => by rw [Finset.sum_apply]; rfl]
    exact S.sum_mem fun x _ => S.smul_mem _ (h _)
variable (X σ n) in
def evM (S : Submodule ℂ_[p] X.F) : Submodule (PS p σ) (X.Q → Matrix n n (PS p σ)) where
  carrier := {D | ∀ k l I, (fun q => D q k l I) ∈ S}
  zero_mem' _ _ _ := S.zero_mem
  add_mem' a b k l I := S.add_mem (a k l I) (b k l I)
  smul_mem' r _ h k l := (evR X σ S).smul_mem r (h k l)
omit [DecidableEq n] in
theorem ev_ent (P P' : Matrix n n (PS p σ)) (D : X.Q → Matrix n n (PS p σ)) (k l) : (fun q => (P * D q * P') k l) = ∑ m, ∑ r, (P k r * P' m l) • fun q => D q r m := by
  funext q
  simp only [mul_apply, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem ev_m_mul {S : Submodule ℂ_[p] X.F} {D} (h : D ∈ evM X σ n S) (P P' : Matrix n n (PS p σ)) : (fun q => P * D q * P') ∈ evM X σ n S := fun k l =>
  show (fun q => (P * D q * P') k l) ∈ evR X σ S from ev_ent P P' D k l ▸ Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (h r m)
def evL (L : X.F →ₗ[ℂ_[p]] X.F) : (X.Q → Matrix n n (PS p σ)) →ₗ[PS p σ] X.Q → Matrix n n (PS p σ) where
  toFun := cw L
  map_add' a b := funext fun q => Matrix.ext fun k l => congrFun ((M.mkL L).map_add (a · k l) (b · k l)) q
  map_smul' r a := funext fun q => Matrix.ext fun k l => congrFun ((M.mkL L).map_smul r (a · k l)) q
theorem ev_l_mul (L : X.F →ₗ[ℂ_[p]] X.F) (D : X.Q → Matrix n n (PS p σ)) (P P' : Matrix n n (PS p σ)) (q) : cw L (fun q => P * D q * P') q = P * cw L D q * P' := Matrix.ext fun k l => by
  refine (congrArg (M.mkL L · q) (ev_ent P P' D k l)).trans (.trans ?_ (congrFun (ev_ent P P' (cw L D) k l) q).symm)
  simp only [map_sum, map_smul]
  rfl
theorem EvOp.exists_linearMap_cw_eq_evL {T : X.F → X.F} (h : EvOp T) : ∃ L : X.F →ₗ[ℂ_[p]] X.F, ∀ D ∈ evM X σ n (evS X), cw T D = evL L D ∧ cw T D ∈ evM X σ n (evS X) :=
  let ⟨L, e⟩ := h.lin; ⟨L, fun _ m => ⟨funext fun q => Matrix.ext fun k l => funext fun I => congrFun (e _ (m k l I)) q, fun k l I => h.mem (m k l I)⟩⟩
theorem EvOp.cw_mul_left_right {T : X.F → X.F} (h : EvOp T) {D} (m : D ∈ evM X σ n (evS X)) (P P' : Matrix n n (PS p σ)) (q) : cw T (fun q => P * D q * P') q = P * cw T D q * P' := by
  obtain ⟨L, e⟩ := h.exists_linearMap_cw_eq_evL (σ := σ) (n := n)
  rw [(e _ m).1, (e _ (ev_m_mul m P P')).1]
  exact ev_l_mul L D P P' q
theorem integralFamily_mem_evM (rp : FamiliesFromGenerators₂) [Finite σ] [Nonempty n] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) : ⇑ρ ∈ evM X σ n (evS X) ∧ ∀ D, IsFamilyDerivation ρ D → D ∈ evM X σ n (evS X) :=
  let ⟨δ, a, b⟩ := (rp.2 p X σ n ρ f).1 2⁻¹ (by norm_num) (by norm_num); ⟨fun k l I => ⟨_, δ, a, b k l I⟩, (rp.2 p X σ n ρ f).2.2.1⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
