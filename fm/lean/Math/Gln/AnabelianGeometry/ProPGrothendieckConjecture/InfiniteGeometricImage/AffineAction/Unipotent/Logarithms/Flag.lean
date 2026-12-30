import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootHomomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.RationalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Multiplicative ProPGrothendieck.SO.F ProPGrothendieck.SO.C Submodule Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {F : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {σ : MulAut Y.Q} {l : Y.Q → ℂ_[p]}
variable (U F) in
def CommonKernelOfForms₄ : Subgroup Y.Q := ⟨⟨⟨{y | y ∈ U ∧ ∀ l ∈ F, IsZeroExtendedHom U l → l y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun l m o => by rw [o.2.2 _ a.1 _ b.1, a.2 l m o, b.2 l m o, add_zero]⟩⟩, one_mem U, fun _ _ => form_apply_one_eq_zero⟩, fun a => ⟨inv_mem a.1, fun l m o => by rw [form_apply_inv o a.1, a.2 l m o, neg_zero]⟩⟩
theorem common_kernel_saturated : IsSaturatedLatticePreimage U (CommonKernelOfForms₄ U F) := fun _ => ⟨fun a => ⟨a.1, fun _ _ z => z _ a⟩, fun a => ⟨a.1, fun l m o => a.2 l o fun _ b => b.2 l m o⟩⟩
theorem bf_eq {a b} (h : a⁻¹ * b ∈ CommonKernelOfForms₄ U F) (u : a ∈ U) (v : b ∈ U) (m : l ∈ F) (o : IsZeroExtendedHom U l) : l b = l a := by have := h.2 l m o; rw [o.2.2 _ (inv_mem u) _ v, form_apply_inv o u] at this; linear_combination this
theorem common_kernel_ne_of_ne_zero (m : l ∈ F) (o : IsZeroExtendedHom U l) (n : l ≠ 0) : CommonKernelOfForms₄ U F ≠ U := fun e => n (funext fun y => (em (y ∈ U)).elim (fun u => (e.ge u).2 l m o) (o.2.1 y))
variable (cr : IsOpenCharacteristicSubgroup U) (c : Continuous σ)
include cr c
theorem Kb_flag_of_invariant (h : ∀ l ∈ F, l ∘ σ = l) : Kb U σ (CommonKernelOfForms₄ U F) := ⟨c, fun y => ⟨(Ke_of_Cr cr c).2 y, fun u => ⟨mul_mem (cr.2 _ c y u) (inv_mem u), fun l m o => by rw [o.2.2 _ (cr.2 _ c y u) _ (inv_mem u), form_apply_inv o u, show l _ = _ from congrFun (h l m) y, add_neg_cancel]⟩⟩⟩
theorem apply_mem_common_kernel_iff (f : FiniteDimensional ℂ_[p] F) (h : ∀ l ∈ F, l ∘ σ ∈ F) (y) : σ y ∈ CommonKernelOfForms₄ U F ↔ y ∈ CommonKernelOfForms₄ U F := ⟨fun a => ⟨((Ke_of_Cr cr c).2 y).1 a.1, fun l m o => by simpa using a.2 _ (comp_inv_mem_of_comp_mem h l m) (isForm_comp_of_isOpenInvariant o (continuous_inv_mulAut_of_t2 c) (Ke_of_Cr cr (continuous_inv_mulAut_of_t2 c)))⟩,
  fun a => ⟨cr.2 _ c y a.1, fun l m o => a.2 _ (h l m) (isForm_comp_of_isOpenInvariant o c (Ke_of_Cr cr c))⟩⟩
omit c
theorem lg_pow_eq_smul_and_mem (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ σ) (o : IsZeroExtendedHom U l) (n : ℕ) : lg (σ ^ n) l = (n : ℂ_[p]) • lg σ l ∧ ∀ [FiniteDimensional ℂ_[p] F], (∀ i : ℕ, l ∘ ⇑((σ ^ n) ^ i) - l ∈ F) → (n : ℂ_[p]) • lg σ l ∈ F := by
  obtain ⟨_, t⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero s cr 2
  replace t := (t l (VirtuallySolubleAction.matrixLog_ho o)).2.1 n
  exact ⟨funext fun y => (t y).limUnder_eq, fun h => F.closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 t) (.of_forall fun i => F.smul_mem _ (h _))⟩
omit cr
theorem log_eq_comp_sub_of_fixed (h : (l ∘ σ - l) ∘ σ = l ∘ σ - l) : lg σ l = l ∘ σ - l := funext fun y => (tendsto_const_nhds.congr fun i => by
  have : ∀ n : ℕ, ∀ y, l ((σ ^ n) y) - l y = n * (l ∘ σ - l) y := fun n => n.rec (by simp) fun n i y => by rw [pow_succ, MulAut.mul_apply, ← sub_add_sub_cancel _ (l (σ y)), i, show (l ∘ σ - l) (σ y) = _ from congrFun h y]; simp; ring
  rw [this, Nat.cast_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _))]).limUnder_eq
theorem exists_norm_bound_of_continuous (o : Continuous l) : ∃ C, 0 ≤ C ∧ ∀ y, ‖l y‖ ≤ C := (isCompact_univ.exists_bound_of_continuousOn o.continuousOn).imp fun _ h => ⟨(norm_nonneg _).trans (h 1 trivial), fun y => h y trivial⟩
end
theorem mem_normalizer_inf {G : Type} [Group G] {A B : Subgroup G} {g} (a : g ∈ Subgroup.normalizer (A : Set G)) (b : g ∈ Subgroup.normalizer (B : Set G)) : g ∈ Subgroup.normalizer (A ⊓ B : Subgroup G) := fun n => and_congr (a n) (b n)
set_option maxHeartbeats 1600000 in
theorem pl_of (k1 : K1) (rh : RootsAreHomomorphisms) (zp : PadicPowersOfAutomorphisms) : LastStepWeightPlanes := by
  classical
  intro p _ Y G s q U mo ju sm ss hq nm fl cr φ κ o gc ev kφ r r0 bt
  obtain ⟨g2, ω, rfl⟩ := k1 p Y G s q U mo ju sm ss hq nm fl cr φ κ o gc ev kφ
  replace rh := rh p Y G s q U mo ju sm ss hq nm fl cr
  obtain ⟨c, lq⟩ := exists_isPadicUnitLog_of_hasMultiplier ss hq
  rw [lq.lm] at g2 bt kφ ⊢
  obtain ⟨n₀, n0, a₀, b₀, la, lb⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ a b, Lq p a (n * (r * (ω * c))) ∧ Lq p b (n * (r * (ω * c) + ω * c)) := by
    have t : ∀ x : ℚ, (x.num : ℚ_[p]) = x * x.den := fun x => by exact_mod_cast (Rat.mul_den_eq_num x).symm
    exact ⟨_, mul_ne_zero r.den_ne_zero ω.den_ne_zero, _, _, by convert lq.zp (r.num * ω.num) using 1; push_cast; rw [t, t]; ring, by convert lq.zp ((r.num + r.den) * ω.num) using 1; push_cast; rw [t, t]; ring⟩
  rw [← map_ratCast (algebraMap ℚ_[p] ℂ_[p]) ω, ← map_mul] at g2 bt kφ ⊢
  generalize ω * c = κ at *
  have κ0 : κ ≠ 0 := fun z => by simp [z] at kφ
  obtain ⟨w, Z, W, m, z0, w0, zm, w2, w1, wt, z1, fd, hw⟩ := exists_rational_chain_flag_filtration p Y G s q U mo ju sm ss hq nm fl cr _ (r * κ + κ) _ (by simp) g2 bt
  simp only [add_sub_cancel_right] at hw
  obtain ⟨j, pa, pb'⟩ := ((eventually_pow_acts_by_scalar cr ss la (n := n₀) (γ := r * algebraMap _ _ κ) (by simp)).and (eventually_pow_acts_by_scalar cr ss lb (n := n₀) (γ := r * algebraMap _ _ κ + algebraMap _ _ κ) (by simp))).exists
  obtain ⟨N, N0, a, b, pa, pb', la, lb⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∃ a b, ActsByScalarOnLogEigenquotients U s (s ^ N) a _ ∧ ActsByScalarOnLogEigenquotients U s (s ^ N) b _ ∧ Lq p a (N * (r * κ)) ∧ Lq p b (N * (r * κ + κ)) := ⟨_, mul_ne_zero n0 (NeZero.ne _), _, _, pa, pb', by convert la.pow (p ^ j) using 1; push_cast; ring, by convert lb.pow (p ^ j) using 1; push_cast; ring⟩
  have bκ : (r * algebraMap _ _ κ + algebraMap _ _ κ) - r * algebraMap _ _ κ = algebraMap _ ℂ_[p] κ := add_sub_cancel_left ..
  generalize r * algebraMap _ ℂ_[p] κ + algebraMap _ _ κ = β at *
  generalize r * algebraMap _ ℂ_[p] κ = α at *
  have ct := fun k m => (sm k m).1.1
  have zh : ∀ {i l}, l ∈ Z i → IsZeroExtendedHom U l := fun m => (zm _).1 ((hw _).2.2.2.2.2.2.1 m)
  have zl := fun i => (hw i).2.2.2.2.1
  have fz : ∀ {F}, F ≤ Z 2 → FiniteDimensional ℂ_[p] F := fun h => finiteDimensional_of_le (h.trans (hw _).2.2.2.2.2.2.1)
  have fZ := fun i => finiteDimensional_of_le (hw i).2.2.2.2.2.2.1
  have wz : ∀ j, w j ∈ Z 2 := fun j => j.rec w2 fun j _ => zl 1 (hw j).2.2.1
  have li : ∀ {S : Set _} {F : Submodule ℂ_[p] _} {γ : ℂ_[p]}, (∀ l ∈ S, l ∈ Z 2 ∧ lg s l - γ • l ∈ F) → ∀ l ∈ span ℂ_[p] S, IsZeroExtendedHom U l ∧ lg s l - γ • l ∈ F := fun {S F γ} h l m => span_induction (fun l m => (h l m).imp_left zh) ⟨zh (Z 0).zero_mem, by simp [log_zero_form]⟩
    (fun x y _ _ u v => ⟨zh (add_mem ((zm _).2 u.1) ((zm _).2 v.1)), by convert add_mem u.2 v.2 using 1; rw [show lg s (x + y) = lg s x + lg s y by simpa using lg_add_smul_of_form ss cr.1 u.1 v.1 1]; module⟩)
    (fun c x _ u => ⟨zh (smul_mem _ c ((zm _).2 u.1)), by convert F.smul_mem c u.2 using 1; rw [← zero_add (c • x), lg_add_smul_of_form ss cr.1 (zh (Z 0).zero_mem) u.1, log_zero_form]; module⟩) m
  have sb : ∀ {σ b}, ActsByScalarOnLogEigenquotients U s σ b β → ∀ F : Submodule ℂ_[p] _, (∀ l ∈ F, IsZeroExtendedHom U l ∧ lg s l - β • l ∈ F) → ∀ l ∈ F, l ∘ σ ∈ F := fun {_ b} h F o l m => by simpa using add_mem (h F F le_rfl o l m) (F.smul_mem (zC p b) m)
  obtain ⟨P, hP⟩ : ∃ P, P = G ⊓ ⨅ i, TrivialOnQuotientGroup (Z (i + 1)) (Z i) := ⟨_, rfl⟩
  have mP : ∀ k, k ∈ P ↔ k ∈ G ∧ ∀ i, ∀ l ∈ Z (i + 1), l ∘ k - l ∈ Z i := fun k => hP ▸ and_congr_right' (Subgroup.mem_iInf.trans (forall_congr' fun i => mem_trivial_mod_group_iff (zl i) (fZ _)))
  have PG : P ≤ G := hP ▸ inf_le_left
  have p1 : ∀ k ∈ P, ∀ l ∈ Z 1, l ∘ k = l := fun k m l o => sub_eq_zero.1 (z0.le (((mP k).1 m).2 0 l o))
  have pu : ∀ k ∈ P, ∃ N, IsUnipotentLogarithm U k N := fun k o => ⟨_, m, fun l h => (show ∀ i, ∀ l ∈ Z i, ((pb k - 1) ^ i) l = 0 from fun i => i.rec (fun l h => z0.le h) fun i j l h => by rw [pow_succ]; exact j _ (((mP k).1 o).2 i l h)) m l ((zm l).2 h), rfl⟩
  have d1 : ∀ k ∈ P, w 0 ∘ k - w 0 ∈ Z 1 := fun k m => ((mP k).1 m).2 1 _ w2
  have dl : ∀ k ∈ P, lg k (w 0) = w 0 ∘ k - w 0 := fun k m => log_eq_comp_sub_of_fixed (p1 k m _ (d1 k m))
  have da : ∀ k ∈ P, ∀ k' ∈ P, ∀ y, w 0 ((k * k') y) - w 0 y = (w 0 (k y) - w 0 y) + (w 0 (k' y) - w 0 y) := fun k m k' m' y => by have := congrFun (p1 k' m' _ (d1 k m)) y; simp at this ⊢; linear_combination this
  obtain ⟨C₀, -, wb⟩ := exists_norm_bound_of_continuous (zh w2).1
  have db : ∀ y y', ‖w 0 y - w 0 y'‖ ≤ C₀ + C₀ := fun y y' => (norm_sub_le ..).trans (add_le_add (wb _) (wb _))
  have pz : ∀ k ∈ P, ∃ τ : Multiplicative ℤ_[p] →* MulAut Y.Q, τ (ofAdd 1) = k ∧ (Continuous fun z : _ × Y.Q => τ z.1 z.2) ∧ ∀ z, τ z ∈ P := fun k m => (zp p Y G mo.1 ⟨k, PG m⟩ (sm k (PG m)).1).elim fun τ t =>
    ⟨G.subtype.comp τ, congrArg Subtype.val t.1, t.2, fun z => hP ▸ ⟨(τ z).2, Subgroup.mem_iInf.2 fun i => one_parameter_mem_trivial_mod_group (zl i) (fZ _) (fun _ m => (zh m).1) t.2 (show (τ _).1 ∈ _ from t.1 ▸ Subgroup.mem_iInf.1 (hP.le m).2 i) z⟩⟩
  have nP : s ^ N ∈ Subgroup.normalizer (P : Set (MulAut Y.Q)) := have := fun i => sb pb' (Z i) fun l m => ⟨zh m, sub_mem ((hw i).2.2.2.2.2.2.2.2.1 l m) (smul_mem _ _ m)⟩
    hP ▸ mem_normalizer_inf (pow_mem nm N) fun k => Subgroup.mem_iInf.trans ((forall_congr' fun i => mem_normalizer_trivial_mod_group (zl i) (fZ _) (this _) (this _) k).trans Subgroup.mem_iInf.symm)
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Submodule ℂ_[p] _, ∀ j, E j = span ℂ_[p] (w '' Set.Ici j) := ⟨_, fun _ => rfl⟩
  have we : ∀ j i, j ≤ i → w i ∈ E j := fun j i h => hE j ▸ subset_span ⟨i, h, rfl⟩
  have el : ∀ j, E (j + 1) ≤ E j := fun j => hE _ ▸ span_le.2 (by rintro _ ⟨i, h, rfl⟩; exact we _ _ (Nat.le_of_succ_le h))
  have pe : ∀ {σ b}, ActsByScalarOnLogEigenquotients U s σ b β → ∀ j, ∀ l ∈ E j, l ∘ σ - zC p b • l ∈ E (j + 1) := fun h j => h _ _ (el j) (hE j ▸ li (by rintro _ ⟨i, h, rfl⟩; exact ⟨wz i, by simpa [(hw i).2.1] using we _ _ (Nat.succ_le_succ h)⟩))
  have cj : ∀ {σ b}, ActsByScalarOnLogEigenquotients U s σ b β → ∀ k ∈ P, ∀ y, w 0 ((σ * k * σ⁻¹) (σ y)) - w 0 (σ y) = zC p b * (w 0 (k y) - w 0 y) := fun h k m y => by
    have := congrFun (p1 k m _ ((hE 1 ▸ span_le.2 (by rintro _ ⟨_ | i, h, rfl⟩; exacts [absurd h (by simp), (hw i).2.2.1]) : E 1 ≤ Z 1) (pe h 0 _ (we 0 0 le_rfl)))) y
    simp at this ⊢; linear_combination this
  have wl : ∀ i, ∀ l ∈ W (i + 1), IsZeroExtendedHom U l ∧ lg s l - α • l ∈ W i := fun i l m => ⟨zh ((hw _).2.2.2.2.2.2.2.1 m), (hw i).2.2.2.2.2.2.2.2.2.2 l m⟩
  obtain ⟨t₀, tP, x, hx, x0, xs⟩ : ∃ k ∈ P, ∃ x, x = w 0 ∘ k - w 0 ∧ x ≠ 0 ∧ x ∘ ⇑(s ^ N) = zC p a • x := by
    obtain ⟨t, t1, t2⟩ : ∃ t ∈ G, lg t (w 0) ≠ 0 := by_contra fun h => w1 (z1 _ (zh w2) fun t m => not_not.1 fun n => h ⟨t, m, n⟩)
    obtain ⟨j, u⟩ := (eventually_pow_acts_by_scalar cr (sm t t1).1 (show Lq p 1 0 from MarkedExtensions₂.B.log_one_eq_zero) (n := 1) (γ := 0) (by simp)).exists
    have kP := (mP _).2 ⟨pow_mem t1 _, fun i l m => by simpa using u _ _ (zl i) (fun l m => ⟨zh m, by simpa using (hw i).2.2.2.2.2.2.2.2.2.1 l m t t1⟩) l m⟩
    refine (?_ : ∀ i, ∀ k ∈ P, w 0 ∘ k - w 0 ∈ W i → w 0 ∘ k - w 0 ≠ 0 → _) m _ kP (dl _ kP ▸ wt _ (PG kP)) (by rw [← dl _ kP, (lg_pow_eq_smul_and_mem (F := ⊥) cr (sm t t1).1 (zh w2) _).1]; exact smul_ne_zero (by simp [NeZero.ne p]) t2)
    refine fun i => i.rec (fun k _ u v => (v (w0.le u)).elim) fun i ih k kP u v => by_contra fun n => n ?_
    obtain ⟨τ, t1, -, t3⟩ := pz k kP
    have k' : (s ^ N)⁻¹ * k * s ^ N ∈ P := (nP _).2 (by simpa [mul_assoc] using kP)
    have e : zC p b • (w 0 ∘ ⇑((s ^ N)⁻¹ * k * s ^ N * τ (ofAdd (-(a * b⁻¹).1))) - w 0) = (w 0 ∘ k - w 0) ∘ ⇑(s ^ N) - zC p a • (w 0 ∘ k - w 0) := funext fun y => by
      have := cj pb' _ k' y
      rw [show s ^ N * ((s ^ N)⁻¹ * k * s ^ N) * (s ^ N)⁻¹ = k by group] at this
      have e : zC p b * zC p (-(a * b⁻¹).1) = -zC p a := by rw [← map_mul, ← map_neg]; simp [mul_left_comm]
      show _ * (w 0 _ - w 0 y) = (w 0 (k _) - w 0 _) - _ * (w 0 (k y) - w 0 y)
      rw [da _ k' _ (t3 _), bounded_additive_eq_mul (f := fun z => w 0 (τ z y) - w 0 y) (fun _ _ => map_mul τ .. ▸ da _ (t3 _) _ (t3 _) y) ⟨_, fun _ => db ..⟩, t1]
      linear_combination e * (w 0 (k y) - w 0 y) - this
    exact ih _ (mul_mem k' (t3 _)) ((smul_mem_iff _ (b.isUnit.map (zC p)).ne_zero).1 (e ▸ pa _ _ (hw i).2.2.2.2.2.1 (wl i) _ u)) fun z => n ⟨k, kP, _, rfl, v, sub_eq_zero.1 (by rw [← e, z, smul_zero])⟩
  have x1 : x ∈ Z 1 := hx ▸ d1 _ tP
  have xp : ∀ (i : ℕ) y, x (((s ^ N) ^ i) y) = zC p a ^ i * x y := fun i => i.rec (by simp) fun i j y => by rw [pow_succ, MulAut.mul_apply, j, show x _ = _ from congrFun xs y, pow_succ, mul_assoc]; rfl
  have xx := mem_span_singleton_self (R := ℂ_[p]) x
  have xa : lg s x = α • x := by
    obtain ⟨c, e⟩ := mem_span_singleton.1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 N0)).1 ((lg_pow_eq_smul_and_mem cr ss (zh x1) N).2 fun i => sub_mem (mem_span_singleton.2 ⟨_, funext fun y => (xp i y).symm⟩) xx))
    exact by_contra fun n => (show ∀ i, x ∉ W i from fun i => i.rec (fun o => x0 (w0.le o)) fun i j o => j ((smul_mem_iff _ (sub_ne_zero.2 fun z : c = α => n (z ▸ e.symm))).1 (by rw [sub_smul, e]; exact (wl i x o).2))) m (hx ▸ dl _ tP ▸ wt _ (PG tP))
  obtain ⟨F, hF⟩ : ∃ F, F = span ℂ_[p] (insert x (Set.range w)) := ⟨_, rfl⟩
  have xF : x ∈ F := hF ▸ subset_span (.inl rfl)
  have wF : ∀ i, w i ∈ F := fun i => hF ▸ subset_span (.inr ⟨i, rfl⟩)
  have FZ : F ≤ Z 2 := hF ▸ span_le.2 (by rintro _ (rfl | ⟨i, rfl⟩); exacts [zl 1 x1, wz i])
  have XF : ℂ_[p] ∙ x ≤ F := (span_singleton_le_iff_mem ..).2 xF
  have EF : E 0 ≤ F := hE 0 ▸ span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact wF i)
  have sF := sb pb' F fun l m => li (by rintro _ (rfl | ⟨i, rfl⟩); exacts [⟨FZ xF, xa ▸ sub_mem (smul_mem _ _ xF) (smul_mem _ _ xF)⟩, ⟨wz i, by simpa [(hw i).2.1] using wF _⟩]) l (hF ▸ m)
  have sX := sb pb' (ℂ_[p] ∙ x) (li (by rintro _ rfl; exact ⟨FZ xF, xa ▸ sub_mem (smul_mem _ _ xx) (smul_mem _ _ xx)⟩))
  have gp : ∀ I ≤ F, ∀ k ∈ P, w 0 ∘ k - w 0 ∈ I → k ∈ TrivialOnQuotientGroup F I := fun I i k m o => (mem_trivial_mod_group_iff i (fz FZ)).2 fun l h => (span_le (p := I.comap (pb k - 1))).2 (by
    rintro _ (rfl | ⟨_ | j, rfl⟩); exacts [(congrArg (· ∈ I) (sub_eq_zero.2 (p1 k m _ x1))).mpr I.zero_mem, o, (congrArg (· ∈ I) (sub_eq_zero.2 (p1 k m _ (hw j).2.2.1))).mpr I.zero_mem]) (hF ▸ h)
  obtain ⟨H, hH⟩ : ∃ H, H = P ⊓ TrivialOnQuotientGroup F (ℂ_[p] ∙ x) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = P ⊓ TrivialOnQuotientGroup F ⊥ := ⟨_, rfl⟩
  have HP : H ≤ P := hH ▸ inf_le_left
  have DP : D ≤ P := hD ▸ inf_le_left
  have hm := fun k (m : k ∈ H) => (mem_trivial_mod_group_iff XF (fz FZ)).1 (hH.le m).2
  have dm : ∀ k ∈ D, ∀ l ∈ F, l ∘ k = l := fun k m l o => sub_eq_zero.1 ((mem_trivial_mod_group_iff bot_le (fz FZ)).1 (hD.le m).2 l o)
  have DH : D ≤ H := fun k m => hH.ge ⟨DP m, gp _ XF k (DP m) (by simp [dm k m _ (wF 0)])⟩
  have kd := fun k (m : k ∈ D) => Kb_flag_of_invariant cr (ct k (PG (DP m))) (dm k m)
  obtain ⟨r₁, n₁, c₁, n1, h₁⟩ := rh H (HP.trans PG) _ common_kernel_saturated (common_kernel_ne_of_ne_zero xx (zh x1) x0) fun k m => ⟨Kb_flag_of_invariant cr (ct k (PG (HP m))) fun l o => p1 k (HP m) l ((span_singleton_le_iff_mem ..).2 x1 o), pu k (HP m)⟩
  obtain ⟨r₂, n₂, c₂, n2, h₂⟩ := rh D (DP.trans PG) _ common_kernel_saturated (common_kernel_ne_of_ne_zero xF (zh x1) x0) fun k m => ⟨kd k m, pu k (DP m)⟩
  have b1 : ∀ y : U, y.1 ∈ CommonKernelOfForms₄ U (ℂ_[p] ∙ x) ↔ x y = 0 := fun y => ⟨fun o => o.2 x xx (zh x1), fun o => ⟨y.2, fun l m _ => (mem_span_singleton.1 m).elim fun c e => by simp [← e, o]⟩⟩
  have lk : ∀ k : D, (∀ i, x (c₁ ⟨k, DH k.2⟩ i) = 0) ↔ ∀ i, x (c₂ k i) = 0 := fun k => by
    simp only [← b1]; exact ((h₁ _).2.2.1 _ le_rfl common_kernel_saturated).trans ((h₂ k).2.2.1 (CommonKernelOfForms₄ U (ℂ_[p] ∙ x)) (fun y o => ⟨o.1, fun l m => o.2 l (XF m)⟩) common_kernel_saturated).symm
  have nD : ∀ g ∈ Subgroup.normalizer (P : Set (MulAut Y.Q)), (∀ l ∈ F, l ∘ g ∈ F) → g ∈ Subgroup.normalizer (D : Set (MulAut Y.Q)) := fun g u v => hD ▸ mem_normalizer_inf u (mem_normalizer_trivial_mod_group bot_le (fz FZ) v (by rintro _ rfl; rfl))
  have e2 : ∀ g ∈ Subgroup.normalizer (P : Set (MulAut Y.Q)), Continuous g → (∀ l ∈ F, l ∘ g ∈ F) → ∀ (k k' : D) i, k' = g ^ n₂ * k * (g ^ n₂)⁻¹ → ∀ l ∈ F, l (c₂ k' i) = l ((g ^ n₂) (c₂ k i)) := fun g u c v k k' i e l m =>
    bf_eq ((h₂ k).2.2.2 g (nD g u v) c (apply_mem_common_kernel_iff cr c (fz FZ) v) k' i e) (cr.2 _ (continuous_mulAut_pow c _) _ (c₂ k i).2) (c₂ k' i).2 m (zh (FZ m))
  have pw : ∀ {I : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {g : MulAut Y.Q}, (∀ l ∈ I, l ∘ g ∈ I) → ∀ n : ℕ, ∀ l ∈ I, l ∘ ⇑(g ^ n) ∈ I := fun h n l m => n.rec m fun n i => by rw [pow_succ]; exact h _ i
  have hF' : ∀ g ∈ H, ∀ l ∈ F, l ∘ g ∈ F := fun g m l o => by simpa using add_mem (XF (hm g m l o)) o
  have cs := continuous_mulAut_pow ss.1 N
  have nH : s ^ N ∈ Subgroup.normalizer (H : Set (MulAut Y.Q)) := hH ▸ mem_normalizer_inf nP (mem_normalizer_trivial_mod_group XF (fz FZ) sF sX)
  have e1 := fun k => (h₁ k).2.2.2 _ (pow_mem nH n₂) (continuous_mulAut_pow cs _) (apply_mem_common_kernel_iff cr (continuous_mulAut_pow cs _) (fz (XF.trans FZ)) (pw sX _))
  have e3 := e2 _ (pow_mem nP n₁) (continuous_mulAut_pow cs _) (pw sF _)
  have e4 := e2 _ (inv_mem (pow_mem nP n₁)) (continuous_inv_mulAut_of_t2 (continuous_mulAut_pow cs _)) (have := fz FZ; comp_inv_mem_of_comp_mem (pw sF _))
  replace nP := nD _ (pow_mem nP (n₁ * n₂)) (pw sF _)
  replace nH := pow_mem nH (n₁ * n₂)
  replace pb' := pb'.pow (n₁ * n₂)
  replace xp := xp (n₁ * n₂)
  replace sF := pw sF (n₁ * n₂)
  replace la := la.pow (n₁ * n₂)
  replace lb := lb.pow (n₁ * n₂)
  rw [← mul_assoc, ← Nat.cast_mul, mul_comm _ N] at la lb
  simp only [inv_pow, ← pow_mul, mul_assoc N, mul_comm n₂, ← map_pow, ← Units.val_pow_eq_pow_val] at e1 e3 e4 nP nH pb' xp sF
  have M0 := mul_ne_zero N0 (mul_ne_zero n1 n2)
  clear pa xs sX cs
  generalize N * (n₁ * n₂) = M at *
  generalize a ^ (n₁ * n₂) = a at *
  generalize b ^ (n₁ * n₂) = b at *
  have lq := lb.mul la.inv
  rw [show ∀ x y z : ℚ_[p], x * (y + z) + -(x * y) = x * z from fun _ _ _ => by ring] at lq
  have qa : zC p (b * a⁻¹).1 * zC p a = zC p b := by rw [← map_mul]; simp
  have M1 : (M : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 M0
  have qb : zC p ((b * a⁻¹).1 - b) ≠ 0 := fun z => mul_ne_zero (Rat.cast_ne_zero.2 r0.ne') κ0 (right_eq_add.1 (mul_left_cancel₀ M1 (tendsto_nhds_unique (Units.ext (sub_eq_zero.1 (zC_injective (z.trans (map_zero _).symm))) ▸ lq : Lq p b _) lb)))
  have q1 : zC p ((b * a⁻¹).1 - a) = 0 → r = 1 := fun z => by exact_mod_cast (mul_eq_right₀ κ0).1 (mul_left_cancel₀ M1 (tendsto_nhds_unique la (Units.ext (sub_eq_zero.1 (zC_injective (z.trans (map_zero _).symm))) ▸ lq : Lq p a _)))
  generalize b * a⁻¹ = u at *
  obtain ⟨y₀, y0⟩ := Function.ne_iff.1 x0
  obtain ⟨Λ, hl⟩ : ∃ Λ : H → ℂ_[p], ∀ k y, w 0 (k.1 y) - w 0 y = Λ k * x y := (Classical.skolem (p := fun (k : H) c => ∀ y, w 0 (k.1 y) - w 0 y = c * x y)).1 fun k => (mem_span_singleton.1 (hm k k.2 _ (wF 0))).imp fun c e y => (congrFun e y).symm
  let σ : H →* H := (H.normalizerMonoidHom ⟨_, nH⟩).toMonoidHom
  let μ : Option (Fin r₁) → H → ℂ_[p] := fun o k => o.elim (Λ k) fun i => x (c₁ k i)
  let ρ : Fin r₂ × E 0 → H → ℂ_[p] := fun j k => if h : k.1 ∈ D then j.2.1 (c₂ ⟨k, h⟩ j.1) else 0
  let T : Fin r₂ × E 0 → Fin r₂ × E 0 := fun j => (j.1, ⟨_, el 0 (pe pb' 0 _ j.2.2)⟩)
  have mD : ∀ k : H, (∀ i, μ i k = 0) → k.1 ∈ D := fun k o => hD.ge ⟨HP k.2, gp _ bot_le _ (HP k.2) (funext fun y => (hl k y).trans (mul_eq_zero_of_left (o none) _))⟩
  have m1 : ∀ i, (∀ g h, μ i (g * h) = μ i g + μ i h) ∧ (∃ C, ∀ g, ‖μ i g‖ ≤ C) ∧ ∀ g, μ i (σ g) = i.elim (zC p u) (fun _ => zC p a) * μ i g := fun i => i.rec ⟨fun g h => mul_right_cancel₀ y0 (by rw [add_mul]; exact (hl ..).symm.trans ((da _ (HP g.2) _ (HP h.2) _).trans (congrArg₂ _ (hl ..) (hl ..)))),
    ⟨_, fun g => (le_div_iff₀ (norm_pos_iff.2 y0)).2 ((norm_mul ..).symm.trans_le (hl g y₀ ▸ db ..))⟩, fun g => mul_right_cancel₀ (mul_ne_zero (a.isUnit.map (zC p)).ne_zero y0) (show Λ _ * _ = zC p u * Λ g * _ by
      rw [← xp, ← hl, xp, show w 0 ((σ g).1 _) - _ = _ from cj pb' _ (HP g.2) y₀, hl, ← qa]; ring)⟩ fun i => ⟨fun g h => (bf_eq ((h₁ g).2.1 h i) (c₁ g i * c₁ h i).2 (c₁ _ i).2 xx (zh x1)).trans ((zh x1).2.2 _ (c₁ g i).2 _ (c₁ h i).2), (exists_norm_bound_of_continuous (zh x1).1).imp fun _ o _ => o.2 _,
      fun g => (bf_eq (e1 g (σ g) i rfl) (cr.2 _ (continuous_mulAut_pow ss.1 M) _ (c₁ g i).2) (c₁ _ i).2 xx (zh x1)).trans (xp _)⟩
  have r1 : ∀ j, (∃ C, ∀ g, ‖ρ j g‖ ≤ C) ∧ ∀ g, (∀ i, μ i g = 0) → ρ j (σ g) = ρ (T j) g + zC p b * ρ j g ∧ ∀ h, (∀ i, μ i h = 0) → ρ j (g * h) = ρ j g + ρ j h := fun j => have f := zh (FZ (EF j.2.2))
    ⟨(exists_norm_bound_of_continuous f.1).imp fun _ o g => by unfold ρ; split_ifs; exacts [o.2 _, norm_zero.trans_le o.1], fun g o => ⟨by
      simp only [ρ, dif_pos (mD g o), dif_pos (show (σ g).1 ∈ D from (nP _).1 (mD g o))]; rw [e3 ⟨g, mD g o⟩ _ _ rfl _ (EF j.2.2)]; simp [T], fun h v => by
      simp only [ρ, dif_pos (mD g o), dif_pos (mD h v), dif_pos (show (g * h).1 ∈ D from mul_mem (mD g o) (mD h v))]
      exact (bf_eq ((h₂ ⟨g, mD g o⟩).2.1 ⟨h, mD h v⟩ _) (c₂ _ _ * c₂ _ _).2 (c₂ ..).2 (EF j.2.2) f).trans (f.2.2 _ (c₂ ..).2 _ (c₂ ..).2)⟩⟩
  have hz : ∀ h : H, ∃ τ : Multiplicative ℤ_[p] →* H, (Continuous fun z : _ × Y.Q => (τ z.1).1 z.2) ∧ τ (ofAdd 1) = h := fun h => (pz h (HP h.2)).elim fun τ t =>
    ⟨τ.codRestrict H fun z => hH.ge ⟨t.2.2 z, one_parameter_mem_trivial_mod_group XF (fz FZ) (fun l m => (zh (FZ m)).1) t.2.1 (t.1 ▸ (hH.le h.2).2) z⟩, t.2.1, Subtype.ext t.1⟩
  have ml : ∀ i (τ : _ →* H) z, μ i (τ (ofAdd z)) = zC p z * μ i (τ (ofAdd 1)) := fun i τ => bounded_additive_eq_mul (f := μ i ∘ τ) (fun _ _ => (congrArg _ (map_mul ..)).trans ((m1 i).1 ..)) ((m1 i).2.1.imp fun _ o _ => o _)
  have gD := fun g : H => nD g (Subgroup.le_normalizer (HP g.2)) (hF' g g.2)
  obtain ⟨h, h1, h2⟩ : ∃ h, μ none h ≠ 0 ∧ ∀ i, (r ≠ 1 → μ (some i) h = 0) ∧ zC p a * μ (some i) h = zC p u * μ (some i) h := by
    obtain ⟨τ, -, t⟩ := hz ⟨t₀, hH.ge ⟨tP, gp _ XF _ tP (hx ▸ xx)⟩⟩
    have t1 : μ none (τ (ofAdd 1)) ≠ 0 := fun z => y0 ((congrFun hx y₀).trans ((hl ⟨t₀, _⟩ y₀).trans (mul_eq_zero_of_left (t ▸ z :) _)))
    refine (em (zC p (u - a) = 0)).elim (fun e => ⟨_, t1, fun i => ⟨(· (q1 e) |>.elim), by rw [sub_eq_zero.1 ((map_sub ..).symm.trans e)]⟩⟩) fun e => ⟨σ (τ (ofAdd 1)) * τ (ofAdd (-a)), ?_, fun i => ?_⟩ <;> rw [(m1 _).1, (m1 _).2.2, ml _ τ (-a), map_neg, ← add_mul]
    exacts [mul_ne_zero (by simpa [sub_eq_add_neg] using e) t1, by simp]
  obtain ⟨τ₁, t1, rfl⟩ := hz h
  have mn : ∀ i, μ i (τ₁.comp (powMonoidHom n₂) (ofAdd 1)) = n₂ * μ i (τ₁ (ofAdd 1)) := fun i => by simpa [← ofAdd_nsmul] using ml i τ₁ n₂
  obtain ⟨τ, tc, tn, tm, tr⟩ := oneParameterSubgroup_conj_defect σ (q := u) _ hz m1 r1 (τ := τ₁.comp (powMonoidHom n₂)) (t1.comp (((continuous_pow n₂).comp continuous_fst).prodMk continuous_snd)) (fun z j k o => by
    obtain ⟨g, e⟩ : ∃ g : H, τ₁.comp (powMonoidHom n₂) z = g ^ n₂ := ⟨_, map_pow τ₁ z n₂⟩
    simp only [e, ρ, dif_pos (mD k o), dif_pos (show (g ^ n₂ * k * (g ^ n₂)⁻¹).1 ∈ D from (gD (g ^ n₂) _).1 (mD k o))]
    obtain ⟨c, v⟩ := mem_span_singleton.1 (hm _ (g ^ n₂).2 _ (EF j.2.2))
    exact (e2 g (Subgroup.le_normalizer (HP g.2)) (ct _ (PG (HP g.2))) (hF' g g.2) ⟨k, mD k o⟩ _ _ rfl _ (EF j.2.2)).trans (sub_eq_zero.1 ((congrFun v _).symm.trans (mul_eq_zero_of_right c ((lk ⟨k, mD k o⟩).1 (fun i => o (some i)) _)))))
    (fun i => by rw [mn]; cases i; exacts [rfl, by rw [mul_left_comm, mul_left_comm (zC p u)]; exact congrArg _ (h2 _).2]) m
  have bF : ∀ y : U, y.1 ∈ CommonKernelOfForms₄ U F ↔ x y = 0 ∧ ∀ l ∈ E 0, l y = 0 := fun y => ⟨fun o => ⟨o.2 x xF (zh x1), fun l m => o.2 l (EF m) (zh (FZ (EF m)))⟩, fun o => ⟨y.2, fun l m _ => (span_le (p := LinearMap.ker (.proj y.1))).2 (by
    rintro _ (rfl | ⟨i, rfl⟩); exacts [o.1, o.2 _ (we 0 i i.zero_le)]) (hF ▸ m)⟩⟩
  have m0 : ∀ i, μ i 1 = 0 := fun i => by simpa using (m1 i).1 1 1
  have mi : ∀ i g, μ i g⁻¹ = -μ i g := fun i g => eq_neg_of_add_eq_zero_left (((m1 i).1 ..).symm.trans (by rw [inv_mul_cancel, m0]))
  have ρ0 : ∀ j, ρ j 1 = 0 := fun j => by simpa using ((r1 j).2 1 m0).2 1 m0
  let K : Subgroup H := ⟨⟨⟨{g | (∀ i, μ i g = 0) ∧ ∀ j, ρ j g = 0}, fun a b => ⟨fun i => by rw [(m1 i).1, a.1, b.1, add_zero], fun j => by rw [((r1 j).2 _ a.1).2 _ b.1, a.2, b.2, add_zero]⟩⟩, m0, ρ0⟩, fun {g} a =>
    have o := fun i => (mi i g).trans (neg_eq_zero.2 (a.1 i))
    ⟨o, fun j => by simpa [a.2 j, ρ0] using (((r1 j).2 _ a.1).2 _ o).symm⟩⟩
  have mK : ∀ k, k ∈ K.map H.subtype ↔ ∃ h : k ∈ D, ∀ i, (c₂ ⟨k, h⟩ i).1 ∈ CommonKernelOfForms₄ U F := fun k => ⟨fun ⟨g, o, e⟩ => e ▸ ⟨mD g o.1, fun i => (bF _).2 ⟨(lk ⟨g, mD g o.1⟩).1 (fun i => o.1 (some i)) i, fun l m => (dif_pos (mD g o.1)).symm.trans (o.2 (i, ⟨l, m⟩))⟩⟩,
    fun ⟨h, o⟩ => ⟨⟨k, DH h⟩, ⟨fun i => i.rec ((mul_eq_zero.1 ((hl ⟨k, DH h⟩ y₀).symm.trans (sub_eq_zero.2 (congrFun (dm k h _ (wF 0)) y₀)))).resolve_right y0) ((lk ⟨k, h⟩).2 fun i => ((bF _).1 (o i)).1), fun j => (dif_pos h).trans (((bF _).1 (o _)).2 _ j.2.2)⟩, rfl⟩⟩
  have tP := HP (τ (ofAdd 1)).2
  have L0 : Λ (τ (ofAdd 1)) ≠ 0 := (tm none).1.trans_ne (mul_ne_zero (pow_ne_zero _ qb) (mn none ▸ mul_ne_zero (Nat.cast_ne_zero.2 n2) h1))
  have ex : w 0 ∘ (τ (ofAdd 1)).1 - w 0 = Λ (τ (ofAdd 1)) • x := funext (hl _)
  have ls : ∀ {k l} (c : ℂ_[p]), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → l ∈ Z 2 → lg k (c • l) = c • lg k l := fun c h o => by simpa [log_zero_form] using lg_add_smul_of_form h cr.1 (zh (Z 0).zero_mem) (zh o) c
  have l1 : ∀ l ∈ Z 1, lg (τ (ofAdd 1)).1 l = 0 := fun l o => z0.le ((hw 0).2.2.2.2.2.2.2.2.2.1 l o _ (PG tP))
  obtain ⟨A, co, dg⟩ : ∃ A : Y.Q → ℂ_[p][X], (∀ y n, (A y).coeff n = (n.factorial : ℂ_[p])⁻¹ * w n y) ∧ ∀ y, (A y).natDegree ≤ m := ⟨fun y => ∑ j ∈ Finset.range m, monomial j ((j.factorial : ℂ_[p])⁻¹ * w j y), fun y n => by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left_iff.2 fun i => by rw [← Nat.add_sub_cancel' (not_lt.1 i), (hw _).2.2.2.1]; simp, fun y => natDegree_sum_le_of_forall_le _ _ fun j i => (natDegree_monomial_le _).trans (Finset.mem_range.1 i).le⟩
  have nz : ∀ g : MulAut Y.Q, (∀ k ∈ K.map H.subtype, g * k * g⁻¹ ∈ K.map H.subtype) → (∀ k ∈ K.map H.subtype, g⁻¹ * k * g⁻¹⁻¹ ∈ K.map H.subtype) → g ∈ Subgroup.normalizer (K.map H.subtype : Set (MulAut Y.Q)) := fun g u v k => ⟨u k, fun m => by simpa [mul_assoc] using v _ m⟩
  have ns : ∀ g ∈ Subgroup.normalizer (D : Set (MulAut Y.Q)), (∀ l ∈ F, l ∘ g ∈ F) → (∀ (k k' : D) i, k' = g * k * g⁻¹ → ∀ l ∈ F, l (c₂ k' i) = l (g (c₂ k i))) → ∀ k ∈ K.map H.subtype, g * k * g⁻¹ ∈ K.map H.subtype := fun g n f e k m =>
    ((mK k).1 m).elim fun h o => (mK _).2 ⟨(n k).1 h, fun i => ⟨(c₂ ..).2, fun l m _ => (e ⟨k, h⟩ _ i rfl l m).trans ((o i).2 _ (f l m) (zh (FZ (f l m))))⟩⟩
  have nt : ∀ z, ∀ k ∈ K.map H.subtype, (τ z).1 * k * (τ z).1⁻¹ ∈ K.map H.subtype := fun z _ ⟨g, o, e⟩ => ⟨τ z * g * (τ z)⁻¹, ⟨fun i => by rw [(m1 i).1, (m1 i).1, mi, o.1]; ring, fun j => (tn z j g o.1).trans (o.2 j)⟩, e ▸ rfl⟩
  refine ⟨τ (ofAdd 1), Λ (τ (ofAdd 1)) • x, A, ⟨⟨zh (smul_mem _ _ x1), smul_ne_zero L0 x0, by rw [SO.P.twistedBracket_single_one, ls _ ss (FZ xF), xa, smul_comm], (SO.P.twistedBracket_single_one ..).trans (l1 _ (smul_mem _ _ x1)), ⟨m, dg⟩, fun n f i => ?_⟩, pu _ tP,
    fun y n => ⟨ex ▸ sub_mem ((hw 0).1 _) ((hw 0).1 _), co y n ▸ mul_mem ⟨(n.factorial : ℚ_[p])⁻¹, by simp⟩ ((hw n).1 y)⟩, (Subgroup.inclusion (HP.trans PG)).comp τ, _, CommonKernelOfForms₄ U F, M, u, K.map H.subtype,
    (Subgroup.map_subgroupOf_eq_of_le ((Subgroup.map_subtype_le _).trans (HP.trans PG))).symm, rfl, tc, fun y => ⟨fun o => ⟨o.1, mul_eq_zero_of_right _ (o.2 x xF (zh x1)), Polynomial.ext fun n => by simp [co, o.2 _ (wF n) (zh (wz n))]⟩, fun o => (bF ⟨y, o.1⟩).2
      ⟨(mul_eq_zero.1 o.2.1).resolve_left L0, fun l m => (span_le (p := LinearMap.ker (.proj y))).2 (by rintro _ ⟨i, -, rfl⟩; simpa [o.2.2, Nat.factorial_ne_zero] using co y i) (hE 0 ▸ m)⟩⟩, M0, by simp [lq.lm, bκ], ⟨_, ⟨fun i => (tm i).2, fun j => (tr j).trans ?_⟩, rfl⟩, ?_,
    (Subgroup.closure_le _).2 (by rintro _ (rfl | rfl); exacts [nz _ (ns _ nP sF e3) (ns _ (inv_mem nP) (have := fz FZ; comp_inv_mem_of_comp_mem sF) e4), nz _ (nt _) (by simpa only [map_inv, Subgroup.coe_inv] using nt (ofAdd 1)⁻¹)]), fun k m => kd k ((mK k).1 m).1,
    fun ψ c o k m => ((mK k).1 m).elim fun h v => ((h₂ ⟨k, h⟩).2.2.1 _ le_rfl common_kernel_saturated).1 v ψ c o k (Subgroup.mem_zpowers k)⟩, fun n ψ c o => ((h₁ _).2.2.1 _ le_rfl common_kernel_saturated).1 (fun i => (b1 _).2 ((tm (some i)).1.trans (by rw [mn, (h2 i).1 n]; simp))) ψ c
      fun y v => o y (mul_eq_zero_of_right _ ((b1 y).1 v))⟩
  · obtain rfl : f = (n.factorial : ℂ_[p])⁻¹ • w n := i.trans (funext fun y => co y n)
    refine ⟨zh (smul_mem _ _ (wz n)), by rw [SO.P.twistedBracket_single_one, ls _ (sm _ (PG tP)).1 (wz n)]; cases n; exacts [by simp [dl _ tP, ex], by simp [l1 _ (hw _).2.2.1]], funext fun y => ?_⟩
    have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
    simp [SO.P.twistedBracket_single_one, ls _ ss (wz n), (hw n).2.1, coeff_derivative, co, Nat.factorial_succ]; field_simp
  · have : (T^[m] j).2.1 = 0 := (hE m ▸ span_le.2 (by rintro _ ⟨i, h, rfl⟩; exact Nat.add_sub_cancel' h ▸ (hw _).2.2.2.1) : E m ≤ ⊥) ((show ∀ n, (T^[n] j).2.1 ∈ E n from fun n => n.rec j.2.2 fun n i => by rw [Function.iterate_succ_apply']; exact pe pb' n _ i) m)
    simp [ρ, this]
  rintro _ ⟨g, o, rfl⟩
  have cf : ∀ l, IsZeroExtendedHom U l → l ∘ MulAut.conj g = l := fun l h => funext fun y => (em (y ∈ U)).elim (fun v => show l (g * y * g⁻¹) = l y by rw [h.2.2 _ (mul_mem o.1 v) _ (inv_mem o.1), h.2.2 _ o.1 _ v, form_apply_inv h o.1]; ring)
    fun v => (h.2.1 _ fun z => v ((mul_mem_cancel_left o.1).1 ((mul_mem_cancel_right (inv_mem o.1)).1 z))).trans (h.2.1 y v).symm
  have gP := (mP _).2 ⟨mo.1.1 ⟨g, rfl⟩, fun i l m => by simp [cf l (zh m)]⟩
  refine (mK _).2 ⟨hD.ge ⟨gP, gp _ bot_le _ gP (by simp [cf _ (zh w2)])⟩, ((h₂ _).2.2.1 _ le_rfl common_kernel_saturated).2 fun ψ _ v _ ⟨i, e⟩ k e' d z => ⟨2, funext fun y => ?_⟩⟩
  obtain ⟨g', v, e⟩ : ∃ g' : U, ψ g' = 1 ∧ ∀ y, k y * g' = g' * y := ⟨⟨g, o.1⟩ ^ i, v (zpow_mem (show (⟨g, o.1⟩ : U) ∈ (CommonKernelOfForms₄ U F).subgroupOf U from o) i), fun y => Subtype.ext (by simp [e', ← e, ← map_zpow])⟩
  have f : ∀ y, ψ (k y) = ψ y := fun y => by simpa [v] using congrArg ψ (e y)
  have t : ∀ y, d (k y) - d y = d g' * (1 - ψ y) := fun y => by have := congrArg d (e y); rw [(mem_Zc_iff_continuous_cocycle.1 z).2, (mem_Zc_iff_continuous_cocycle.1 z).2, f, v] at this; linear_combination this
  show d (k (k y)) - d (k y) - (d (k y) - d y) = 0
  rw [t, t, f, sub_self]
end ProPGrothendieck.SO.A.U
