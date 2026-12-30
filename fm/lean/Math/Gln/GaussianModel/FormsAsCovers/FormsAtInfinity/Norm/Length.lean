import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.EvenFormsSpan

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Finset
open Newton (tw idx wirtingerDeriv)
open scoped ContDiff

variable {n k j : ℕ} {S : Set (Idx n → ℂ)} {v w : ExteriorFockSpace (Idx n)} {c d K : ℝ} {x y : Point n}

theorem Size.of_le (h : Size S k w c) (l : c ≤ d) : Size S k w d := by simpa using h.add .zero (by simpa)

theorem Size.plus (h : Size S k v c) (g : Size S k w d) : Size S k (v + w) (c + d) := h.add g le_rfl

theorem Size.map {S' : Set (Idx n → ℂ)} (h : Size S k w c) (T : Module.End ℂ (ExteriorFockSpace (Idx n))) (p : 0 ≤ K)
    (r : ∀ v : List _, v.length = k → (∀ a ∈ v, a ∈ S) → ∀ c : ℂ, Size S' j (c • T (v.foldr (by₁ · ·) exteriorUnit)) (K * ‖c‖)) : Size S' j (T w) (K * c) := by
  induction h with
  | zero => simpa using .zero
  | prod c v e m => rw [map_smul]; exact r v e m c
  | add _ _ le a b => rw [map_add]; exact a.add b (by rw [← mul_add]; gcongr)

theorem Size.smul (h : Size S k w c) (t : ℂ) : Size S k (t • w) (‖t‖ * c) :=
  h.map (t • 1) (norm_nonneg t) fun v e m c => by simpa [mul_smul, smul_comm t c] using Size.prod (t * c) v e m

theorem Size.neg (h : Size S k w c) : Size S k (-w) c := by simpa using h.smul (-1)

theorem Size.sub (h : Size S k v c) (g : Size S k w d) : Size S k (v - w) (c + d) := h.plus g.neg

theorem Size.sum {ι} [Fintype ι] {w : ι → ExteriorFockSpace (Idx n)} (h : ∀ i, Size S k (w i) c) : Size S k (∑ i, w i) (Fintype.card ι * c) := by
  rw [← card_univ]
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using .zero
  | cons i s _ ih => rw [sum_cons]; exact (h i).add ih (by simp; linarith)

theorem Size.cons {a} (h : Size S k w c) (m : a ∈ S) : Size S (k + 1) (by₁ a w) c := by
  simpa using h.map (j := k + 1) (S' := S) (by₁ a) zero_le_one fun v e r c => by
    simpa using Size.prod (k := k + 1) c (a :: v) (by simp [e]) (List.forall_mem_cons.2 ⟨m, r⟩)

theorem Size.mul {a} (h : Size S k w d) (g : Size S 1 (by₁ a exteriorUnit) c) : Size S (k + 1) (by₁ a w) (c * d) := by
  let V : ExteriorFockSpace (Idx n) →ₗ[ℂ] Idx n → ℂ := .pi fun b => LinearMap.proj ∅ ∘ₗ (contract b).toLinearMap
  have e (a) : V (by₁ a exteriorUnit) = a := by
    have (a b : Idx n) : contract a (wedge b exteriorUnit) = if a = b then exteriorUnit else 0 := by simpa using ExteriorFockSpace.contract_wedge a b exteriorUnit
    ext b
    show contract b (by₁ a exteriorUnit) ∅ = _
    simp only [by₁_apply, map_sum, map_smul, this, smul_ite, smul_zero, sum_ite_eq]; simp [exteriorUnit]
  rw [← e a]
  generalize by₁ a exteriorUnit = u at g
  induction g with
  | zero => simpa using .zero
  | prod c v l m =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 l
    simpa [e] using (h.cons (m a (by simp))).smul c
  | add _ _ le p q => rw [map_add, map_add]; exact p.add q (by have := h.nonneg; rw [← add_mul]; gcongr)

def unitOf (x : Point n) : Idx n → ℝ
  | .inl (.inr _) | .inr (.inr _) => ‖x.2.2‖
  | _ => 1

theorem unitOf_nonneg (a) : 0 ≤ unitOf x a := by unfold unitOf; split <;> positivity

def lower (x : Point n) (i : Fin n) (a : Idx n) : Idx n → ℂ :=
  Pi.single a 1 - Pi.single (idx a.isRight (.inl i)) (tw a.isRight (euler x (a.elim id id) / x.2.1 i))

variable {i : Fin n}

theorem sum_lower {u} (m : u ∈ horizontal x) : ∑ a, u a • lower x i a = u := by
  have r (e) : ∑ a, u (idx e a) • (Pi.single (idx e (.inl i)) (tw e (euler x a / x.2.1 i)) : Idx n → ℂ) = 0 := by
    ext b
    have := mem_horizontal.1 m e
    by_cases h : b = idx e (.inl i) <;> simp [-Fintype.sum_sum_type, h, mul_comm (u _), div_mul_eq_mul_div, ← sum_div, this]
  simp only [lower, smul_sub, sum_sub_distrib]
  rw [← pi_eq_sum_univ' u, Fintype.sum_sum_type, sub_eq_self]
  exact (congrArg₂ (· + ·) (r false) (r true)).trans (add_zero 0)

theorem by₁_lower {u} (m : u ∈ horizontal x) (i w) : by₁ u w = ∑ a, u a • by₁ (lower x i a) w := by
  conv_lhs => rw [← sum_lower (i := i) m]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem by₂_lower {H : Idx n → Idx n → ℂ} (p : ∀ a, H a ∈ horizontal x) (q : ∀ b, (H · b) ∈ horizontal x) (i w) :
    by₂ H w = (2⁻¹ : ℂ) • ∑ b, ∑ a, H a b • by₁ (lower x i a) (by₁ (lower x i b) w) := by
  simp only [← by₁_lower (q _), by₁_apply (H · _)]
  rw [sum_comm]
  simp only [by₂, mul_smul, ← smul_sum]
  congr! 2 with a
  simp only [← (wedge a).map_smul, ← map_sum, ← by₁_lower (p a), ← by₁_apply]

theorem subst_lower (ne : x.2.1 i ≠ 0) (h : ∀ e, radial x e w = 0) : subst (lower x i) w = w := by
  have a : onChart i (subst (lower x i) w) = onChart i w := ExteriorFockSpace.induction (P := fun w => onChart i (subst _ w) = onChart i w) w (by simp)
    (by simp +contextual) (by simp +contextual) fun a w e => by simp [subst_wedge, lower, by₁, onChart_wedge, wedge_onChart, e]
  have b (e) : radial x e (subst (lower x i) w) = 0 := ExteriorFockSpace.induction (P := fun w => radial x e (subst _ w) = 0) w (by simp [radial_apply])
    (by simp +contextual) (by simp +contextual) fun a w z => by
      rw [subst_wedge]
      generalize subst _ w = u at z
      rcases e <;> rcases a with (a | a) | (a | a) <;> simp [lower, by₁, radial_wedge, z, idx, euler, smul_smul, ne]
  have z : onChart i (subst (lower x i) w - w) = 0 := by rw [map_sub, a, sub_self]
  have r (e) : radial x e (subst (lower x i) w - w) = 0 := by rw [map_sub, b, h, sub_self]
  rw [← sub_eq_zero]
  generalize subst (lower x i) w - w = v at z r
  simpa [onChart, radial_wedge, r, euler, ne] using congrArg (fun v => radial x true (radial x false v)) z

variable (S) in
structure Frame (x : Point n) (i : Fin n) (K : ℝ) : Prop where
  ne : x.2.1 i ≠ 0
  nonneg : 0 ≤ K
  size (a) : Size S 1 (by₁ (lower x i a) exteriorUnit) (unitOf x a * K)

theorem Frame.form (f : Frame S x i K) (h : ∀ e, radial x e w = 0) (deg : HasDegree k w) (l : ∀ s, ‖w s‖ * ∏ a ∈ s, unitOf x a ≤ c) :
    Size S k w (Fintype.card (Finset (Idx n)) * (c * K ^ k)) := by
  have r (s : Finset (Idx n)) : Size S #s (subst (lower x i) (Pi.single s 1)) ((∏ a ∈ s, unitOf x a) * K ^ #s) := by
    induction s using Finset.induction_on with
    | empty => simpa [single_empty] using Size.prod (S := S) 1 [] rfl nofun
    | insert a s m ih =>
      rw [card_insert_of_notMem m, single_insert m, map_smul, subst_wedge, prod_insert m]
      refine ((ih.mul (f.size a)).smul _).of_le ?_
      rcases mul_self_eq_one_iff.1 (ExteriorFockSpace.sortSign_sq a (insert a s)) with e | e <;> simp [e, pow_succ] <;> linarith
  have := f.nonneg
  rw [← subst_lower f.ne h, pi_eq_sum_univ' w, map_sum]
  refine .sum fun s => ?_
  rw [map_smul]
  by_cases e : #s = k
  · exact e ▸ ((r s).smul _).of_le (by rw [← mul_assoc]; grw [l s])
  · have : 0 ≤ c := (norm_nonneg _).trans (by simpa using l ∅)
    rw [deg s e, zero_smul]; exact Size.zero.of_le (by positivity)

variable {u : Point n → ExteriorFockSpace (Idx n)} {h : Point n → ℂ}

theorem exists_global {N} (m : N ∈ 𝓝 x) (s : ∀ y ∈ N, ContDiffAt ℝ ∞ u y) : ∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨δ, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 m
  let β : ContDiffBump x := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  refine ⟨fun y => β y • u y, contDiff_iff_contDiffAt.2 fun y => ?_, β.eventuallyEq_one.mono fun y e => by simp [e]⟩
  by_cases h : y ∈ tsupport β
  · exact β.contDiffAt.smul (s y (sub (β.tsupport_eq ▸ h)))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 h).mono fun _ e => by simp [e])

theorem contDiff_wedge (f : ContDiff ℝ ∞ u) (a) : ContDiff ℝ ∞ fun x => wedge a (u x) := ((wedge a).restrictScalars ℝ).contDiff.comp f

theorem contDiff_Dif (f : ContDiff ℝ ∞ u) (s) : ContDiff ℝ ∞ (Dif s u) := .sum fun a _ => contDiff_wedge (contDiff_der f s a) a

theorem Dif_Dif_smul (f : ContDiff ℝ ∞ h) (g : ContDiff ℝ ∞ u) : Dif false (Dif true fun x => h x • u x) x =
    h x • Dif false (Dif true u) x + by₁ (der false · h x) (Dif true u x) + (by₂ (hessianMatrix h x) (u x) - by₁ (der true · h x) (Dif false u x)) := by
  have s (a) : ContDiff ℝ ∞ fun x => der true a h x • wedge a (u x) := (contDiff_der f true a).smul (contDiff_wedge g a)
  have w (a) : Dif false (fun x => wedge a (u x)) x = -wedge a (Dif false u x) := by
    simp only [Dif, der, Newton.wirtinger_clm_comp _ (diff g), ExteriorFockSpace.wedge_wedge _ a, sum_neg_distrib, ← map_sum]
  have add {u v : Point n → ExteriorFockSpace (Idx n)} (f : ContDiff ℝ ∞ u) (g : ContDiff ℝ ∞ v) : Dif false (fun x => u x + v x) x = Dif false u x + Dif false v x := by
    simp only [Dif, der, Newton.wirtingerDeriv_add (diff f) (diff g), map_add, sum_add_distrib]
  rw [funext (Dif_smul f g true), ← Dif_smul f (contDiff_Dif g _), show by₂ (hessianMatrix h x) _ = _ from (sum_wedge_wedge _ _).symm, sum_comm]
  simp only [by₁_apply]
  rw [add (u := fun x => h x • Dif true u x) (f.smul (contDiff_Dif g _)) (.sum fun a _ => s a), Dif_sum fun a _ => s a]
  simp only [Dif_smul (contDiff_der f true _) (contDiff_wedge g _), w, by₁_apply, smul_neg, neg_add_eq_sub, sum_sub_distrib]

namespace Atlas

variable {P : Type} {Y : Space P} {F : Fibre Y} {A : Atlas n F} {m : ℕ}

theorem small_iff : A.Small x m u c ↔ Size (A.short x) (2 * m) (u x) c ∧ (∀ s, Size (A.short x) (2 * m + 1) (Dif s u x) c) ∧
    Size (A.short x) (2 * m + 2) (Dif false (Dif true u) x) c := by
  rw [Bool.forall_bool, ← D₁_eq, ← D₂_eq]; exact ⟨fun h => ⟨h.1, ⟨h.2, h.3⟩, h.4⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

theorem Small.congr {v} (s : A.Small x m v c) (e : v =ᶠ[𝓝 x] u) : A.Small x m u c := by
  simpa only [small_iff, e.self_of_nhds, (Dif_congr e _).self_of_nhds, (Dif_congr (Dif_congr e true) false).self_of_nhds] using s

theorem Small.of_le (s : A.Small x m u c) (l : c ≤ d) : A.Small x m u d := ⟨s.1.of_le l, s.2.of_le l, s.3.of_le l, s.4.of_le l⟩

theorem Small.smul (s : A.Small x m u c) (g : ContDiff ℝ ∞ u) (f : Frame (A.short x) x i K) {h : Fn n} (l₀ : ‖cx h x‖ ≤ d)
    (l₁ : ∀ s a, ‖der s a (cx h) x‖ * unitOf x a ≤ d) (l₂ : ∀ a b, ‖hessianMatrix (cx h) x a b‖ * unitOf x a * unitOf x b ≤ d) :
    A.Small x m (fun x => cx h x • u x) (d * (1 + Fintype.card (Idx n) * K) ^ 2 * c) := by
  have := f.nonneg; have := s.1.nonneg; have := (norm_nonneg _).trans l₀
  have zero {k w} (s : Size (A.short x) k w c) := (s.smul (cx h x)).of_le (d := d * c) (by gcongr)
  have one {k w} (t) (s : Size (A.short x) k w c) : Size (A.short x) (k + 1) (by₁ (der t · (cx h) x) w) (Fintype.card (Idx n) * (d * (K * c))) := by
    rw [by₁_lower (der_mem (smooth h) (phase_invariant h) t) i]
    exact .sum fun a => ((s.mul (f.size a)).smul _).of_le (by grw [← l₁ t a]; linarith)
  have two : Size (A.short x) (2 * m + 2) (by₂ (hessianMatrix (cx h) x) (u x)) (Fintype.card (Idx n) * (Fintype.card (Idx n) * (d * (K ^ 2 * c)))) := by
    have r := hessianMatrix_mem_horizontal (x := x) (smooth h) (phase_invariant h)
    rw [by₂_lower r (fun b => by convert neg_mem (r b) using 1; exact funext fun _ => (neg_sub ..).symm) i]
    exact (Size.smul (.sum fun b => .sum fun a => (((s.1.mul (f.size b)).mul (f.size a)).smul _).of_le (by grw [← l₂ a b]; linarith)) _).of_le
      (mul_le_of_le_one_left (by positivity) (by norm_num))
  have p : 0 ≤ Fintype.card (Idx n) * (d * (K * c)) := by positivity
  rw [small_iff] at s ⊢
  simp only [Dif_Dif_smul (smooth h) g, Dif_smul (smooth h) g]
  exact ⟨(zero s.1).of_le (by linarith [two.nonneg]), fun t => (zero (s.2.1 t)).add (one t s.1) (by linarith [two.nonneg]),
    ((zero s.2.2).plus (one _ (s.2.1 _))).add (two.sub (one _ (s.2.1 _))) (by linarith)⟩

theorem Small.move {γ} {a b ε : ℂ} (one : a * b = 1) (unit : ‖ε‖ = 1) (mem : γ ∈ A.Γ) (g : ContDiff ℝ ∞ u)
    (s : A.Small (translateRescaleCLM γ.1 (ε * a) (ε * b) x) m u c) : A.Small x m (fun x => subst (translateRescaleMatrix γ.1 a b) (u (translateRescaleCLM γ.1 (ε * a) (ε * b) x))) c := by
  have der_move {h} := der_move (γ := γ.1) (h := h) one unit
  have same (y) : Same A.Γ y (translateRescaleCLM γ.1 (ε * a) (ε * b) y) := ⟨γ, mem, _, _, by rw [mul_mul_mul_comm, one]; simp [unit], rfl⟩
  have comm (c d y) : translateRescaleCLM γ.1 (ε * a) (ε * b) (rescale c d y) = rescale c d (translateRescaleCLM γ.1 (ε * a) (ε * b) y) := by
    simp only [translateRescaleCLM_apply, rescale, translate, Matrix.smul_vecMul, smul_comm c, smul_comm d]
  generalize translateRescaleCLM γ.1 (ε * a) (ε * b) = L, translateRescaleMatrix γ.1 a b = M at *
  have sL := (L.restrictScalars ℝ).contDiff (n := ∞)
  have dif {u} (g : ContDiff ℝ ∞ u) (s) : Dif s (fun x => subst M (u (L x))) = fun x => subst M (tw s ε • Dif s u (L x)) := by
    ext1 x
    have c {u : Point n → ExteriorFockSpace (Idx n)} (g : ContDiff ℝ ∞ u) (a t x) : der s a u x t = der s a (u · t) x :=
      (Newton.wirtinger_clm_comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) t) (diff g) ..).symm
    have e (a) : der s a (fun x => subst M (u (L x))) x = subst M (∑ b, (tw s ε * M b a) • der s b u (L x)) := by
      refine (Newton.wirtinger_clm_comp (LinearMap.toContinuousLinearMap (subst M)) (diff (g.comp sL)) ..).trans (congrArg (subst M) (funext fun t => ?_))
      simp only [Finset.sum_apply, Pi.smul_apply, c g]
      exact (c (g.comp sL) ..).trans (congrFun (der_move (contDiff_pi.1 g t) s a) x)
    simp only [Dif, e, map_sum, map_smul, subst_wedge, by₁_apply, smul_sum, mul_smul]; exact sum_comm
  have size {k w c} (s : Size (A.short (L x)) k w c) : Size (A.short x) k (subst M w) c := by
    refine one_mul c ▸ s.map (subst M) zero_le_one fun v e r c => mul_comm ‖c‖ 1 ▸ Size.smul ?_ c
    clear s; subst e
    induction v with
    | nil => simpa using Size.prod (S := A.short x) 1 [] rfl nofun
    | cons a v ih =>
      obtain ⟨⟨s, f, ⟨N, hN, t, cov, k⟩, rfl⟩, rest⟩ := List.forall_mem_cons.1 r
      let f' : Fn n := ⟨fun y => f.1 (L y), f.2.1.comp sL, fun c d e y => by simp only [comm, f.2.2 c d e]⟩
      have := ((ih rest).cons (a := derivLinearMap x s f') ⟨s, f', ⟨_, L.continuous.tendsto x hN, t, fun p y m a => cov p _ m (A.same a (same y)),
        fun E m => (k E m).imp_right fun ⟨v, c, e⟩ => ⟨v, c, fun p y m a => e p _ m (A.same a (same y))⟩⟩, rfl⟩).smul (tw s ε)⁻¹
      rw [← LinearMap.smul_apply, ← map_smul] at this
      rw [List.foldr_cons, subst_by₁]
      convert! this with a
      · show _ = _ * der s a (fun y => cx f (L y)) x
        simp only [der_move (smooth f), mul_assoc, ← mul_sum]
        exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (by simp [unit])) _).symm
      · simp [unit]
  have turn {k w} (t) (s : Size (A.short (L x)) k w c) : Size (A.short (L x)) k (tw t ε • w) c := by simpa [unit] using s.smul (tw t ε)
  rw [small_iff] at s ⊢
  simp only [dif g, dif ((contDiff_Dif g true).const_smul _)]
  refine ⟨size s.1, fun t => size (turn t (s.2.1 t)), size (turn _ ?_)⟩
  simpa only [Dif_smul contDiff_const (contDiff_Dif g true), der_const, by₁_apply, zero_smul, sum_const_zero, add_zero] using turn true s.2.2

theorem Small.same (s : A.Small y m u c) (e : Same A.Γ x y) (leaf : IsLeafForm u) (fixed : ∀ γ ∈ A.Γ, FixedBy γ.1 u)
    (g : ∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 y] u) : A.Small x m u c := by
  have step {γ x} {a b ε : ℂ} (one : a * b = 1) (unit : ‖ε‖ = 1) (mem : γ ∈ A.Γ) (e : ∀ x, subst (translateRescaleMatrix γ.1 a b) (u (translateRescaleCLM γ.1 (ε * a) (ε * b) x)) = u x) :
      (∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 (translateRescaleCLM γ.1 (ε * a) (ε * b) x)] u) ∧ A.Small (translateRescaleCLM γ.1 (ε * a) (ε * b) x) m u c →
      (∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 x] u) ∧ A.Small x m u c := fun ⟨⟨v, g, k⟩, s⟩ =>
    have r := (((translateRescaleCLM ..).continuous.tendsto x).eventually k).mono fun y k => (congrArg _ k).trans (e y)
    ⟨⟨_, (((LinearMap.toContinuousLinearMap (subst _)).restrictScalars ℝ).contDiff.comp g).comp ((translateRescaleCLM ..).restrictScalars ℝ).contDiff, r⟩,
      ((s.congr k.symm).move one unit mem g).congr r⟩
  obtain ⟨γ, mem, a, b, e, rfl⟩ := e
  obtain ⟨ε, unit, e⟩ := exists_root e
  have ne : ε ≠ 0 := by rintro rfl; simp at unit
  have l (x : Point n) : translateRescaleCLM (1 : Matrix.SpecialLinearGroup (Fin n) ℂ).1 (ε * (a / ε)) (ε * (b / ε)) x = rescale a b x := by
    simp [translateRescaleCLM_apply, mul_div_cancel₀ _ ne]
  have l' (x : Point n) : translateRescaleCLM γ.1 (1 * 1) (1 * 1) x = translate γ.1 x := by simp [translateRescaleCLM_apply]
  refine (step (mul_one 1) norm_one mem (by simp only [l']; exact fixed γ mem) (step (a := a / ε) (b := b / ε) (by field_simp; exact e) unit (one_mem _) (fun x => ?_)
    (by rw [l, l']; exact ⟨g, s⟩))).2
  rw [l, Matrix.SpecialLinearGroup.coe_one, translateRescaleMatrix_one, subst_diag]
  exact funext (leaf.1 a b ε unit e x)

end Atlas

end FormsAsCovers.Infinity.Norm
