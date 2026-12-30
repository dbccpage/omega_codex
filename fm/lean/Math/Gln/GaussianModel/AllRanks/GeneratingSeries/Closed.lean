import Gln.GaussianModel.AllRanks.GeneratingSeries.Schwartz

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset 𝔸
open Grand.Cusp (detNorm)
open Zeta (theta thetas)
open Zero (Space pullTest mapSlices cellSum chartTest push value Mat StepMeetsChart OneLeg Regular Family Uniform term upTo straight)

variable {n k M M' : ℕ} [HasField n] {P ι : Type} [Setting n P] [NeZero n] [NeZero M] [NeZero M'] {N : Window} {j : ℤ} {B : Space P} {ℓ : Fin 2 → ℕ}
  {Ψ : Test (Fin n × Fin (k + 1)) ℂ} {c : Class P}

def HasChainStep (U : Chart n N) (j : ℤ) : Prop := ∃ c : Chain n, c.IsFixed ∧ ∃ t x, U.Meets c t x ∧ U.box.ω x ≠ 0 ∧ rise U j x ≠ 0

theorem weightedExceptionalDivisor_of_not_alive {U : Chart n N} (h : ¬HasChainStep U j) (W) : weightedExceptionalDivisor (P := P) U j W = 0 := funext fun p => by_contra fun z => h ⟨_, isFixed p, exists_of_eAt z⟩

theorem mainMap_eq_zero_of_not_alive {U : Chart n (.sym M)} (h : ¬HasChainStep U j) (Φ) : (weightedDivisorKind k P j).mainMap U B Φ = 0 := Kind.mainMap_eq fun e _ l => by
  have dead (U') (m : U' ∈ U.sheets (.sym (M ^ (e + 1)))) : ¬HasChainStep U' j := fun ⟨c, f, t, x, a, b, z⟩ =>
    have s := Chart.mem_sheets.1 m
    h ⟨c, f, t, x, s.meets a, s.box ▸ b, by simpa [rise, s.density_ball] using z⟩
  rw [((weightedDivisorKind k P j).lin_W U).ext .zero (fun φ l => ?_) (l.dvd Φ)]
  · simp [hasSum_zero]
  rw [Kind.W_prod _ _ l, Kind.rest, sum_eq_zero fun U' m => by simp [weightedDivisorKind, singleStepPoly_zero, weightedExceptionalDivisor_of_not_alive (dead U' m)],
    sum_eq_zero fun U' m => by simp [Kind.S, weightedDivisorKind, weightedExceptionalDivisor_of_not_alive (dead U' m)]]
  simp [Kind.S, weightedDivisorKind, weightedExceptionalDivisor_of_not_alive h]

theorem auto_label {U : Chart n (.sym M)} {D : P → ℂ} (s : U.Supports D) (Ψ : Test (Fin n × Fin k) ℂ) : Auto fun γ => cls (value U (theta (chartTest U Ψ).mat γ) * D) :=
  (auto_theta _).map (Zero.labelMap s).continuous

theorem Kind.auto_logPart (K : Kind P k) (U : Chart n (.sym M)) (Ψ) : Auto (K.logPart U Ψ) := ((auto_label (K.supports U) Ψ).map (continuous_mul_const _)).mul _

theorem Kind.IsMain.mul_eq {K : Kind P k} {U : Chart n (.sym M)} {𝓕} (m : K.IsMain Ψ U 𝓕) (b : Base M ℓ Ψ)
    (z : ∀ {M'} [NeZero M'] {U' : Chart n (.sym M')} {Φ}, U'.IsSheet U → Φ.level ∣ M' → c * K.V U' Φ = 0) (γ) : c * 𝓕 γ = c * K.S U (theta (chartTest U Ψ).mat γ) := by
  refine (m.auto.mul c).ext (((auto_label (K.supports U) Ψ).map (continuous_mul_const (K.X U))).mul c) (fun γ r => ?_) γ
  rw [m.finite b r, arch, mul_add, mul_sum, sum_eq_zero fun U' s => z (Chart.mem_sheets.1 s) (dvd_mul_left _ _), add_zero]; rfl

theorem summable_family {F : ℤ × ι → Test (Fin n × Fin k) B} (h : Family F) (γ) : Summable fun a => ‖theta (F a).mat γ‖ :=
  (summable_subtype_and_compl (s := {a : ℤ × ι | a.1 < 0})).1
    ⟨(h.sparse 0 Subtype.val_injective fun a => le_of_lt a.2).summable γ, (h.crowded 0 Subtype.val_injective fun a => not_lt.1 a.2).summable γ⟩

theorem auto_before {F : ℤ × ι → Test (Fin n × Fin k) B} (h : Family F) (j) : Auto fun γ => ∑' a : {a : ℤ × ι // a.1 < j}, theta (F a).mat γ :=
  ⟨(h.sparse j Subtype.val_injective fun a => le_of_lt a.2).continuous, by simp [Zeta.theta_global]⟩

theorem auto_family {F : ℤ × ι → Test (Fin n × Fin k) B} (h : Family F) : Auto fun γ => ∑' a, theta (F a).mat γ :=
  ⟨((auto_before h 0).1.add (h.crowded 0 Subtype.val_injective fun a : {a : ℤ × ι // ¬a.1 < 0} => not_lt.1 a.2).continuous).congr fun γ =>
    (summable_family h γ).of_norm.tsum_subtype_add_tsum_subtype_compl {a | a.1 < 0}, by simp [Zeta.theta_global]⟩

theorem incl_term (F Z : ι → Test (Fin n × Fin k) B) (a γ) :
    B.incl (term F Z a γ) = B.incl (theta (F a).mat γ) - (Real.log (detNorm γ) : ℂ) • B.incl (theta (Z a).mat γ) := by
  rw [term, ← Complex.coe_smul, map_sub, map_smul]

variable (h : 3 ≤ (Window.sym M).size)

theorem HasChainStep.stepMeetsChart_of_alive {a : ℤ × Index n (.sym M)} (l : HasChainStep (.of h a.2) a.1) : StepMeetsChart a :=
  let ⟨_, _, _, x, m, u, v⟩ := l
  ⟨x, m.mem.1, u, by simpa [rise, sub_eq_zero] using v⟩

theorem HasChainStep.oneLeg {U : Chart n (.sym M)} (l : HasChainStep U j) (d : fieldLevel n ∣ M) : OneLeg U := let ⟨c, f, _, _, m, _⟩ := l; ⟨d, c, f, m.patch⟩

theorem bounded_height_stepSize_on_alive : Bounded (fun a : {a : ℤ × Index n (.sym M) // HasChainStep (.of h a.2) a.1} => (Chart.of h a.1.2).height) fun a => stepSize a.1 :=
  ((isBounded_of h _ .self).adapted fun a => (adapted_and_adapted_succ_of_live h (a.2.stepMeetsChart_of_alive h)).1).max .self

variable (Ψ B) in
structure Serves where
  L : ℤ × Index n (.sym M) → Jet 2 (Mat n) →L[ℂ] B
  incl : ∀ a w, B.incl (L a w) = (fdeg n : ℂ)⁻¹ • (cls (z : P → ℝ) * (cls (value (.of h a.2) w * weightedExceptionalDivisor (.of h a.2) a.1 1) * powers k P (.of h a.2) a.1))
  bounded : Bounded stepSize L
  companion : ∀ a : ℤ × Index n (.sym M), ∃ L : Jet 2 (Mat n) →L[ℂ] B, ∀ w, B.incl (L w) = (weightedDivisorKind k P a.1).S (.of h a.2) w
  solves : ∀ (a : ℤ × Index n (.sym M)) y, (weightedDivisorKind k P a.1).Solves (.of h a.2) B ((pullTest a.2.2.1 Ψ).slice y)
  decays : ∀ (d : Datum n (.sym M)) t, Zero.Decays stepSize (fun a => (Chart.of h a.2).box.center) fun a => (weightedDivisorKind k P a.1).mainMap (.of h a.2) B (cellSum d Ψ t)

variable (P) in
theorem allOrders_serves (b : Base M ℓ Ψ) : Zero.AllOrders k fun B : Space P => Nonempty (Serves B Ψ h) := by
  obtain ⟨F, fl⟩ := flat_slices b.1 b.level
  have hU := isBounded_of h (R := stepSize) (Prod.snd (α := ℤ) (β := Index n _)) (Bounded.self.of_nonneg (fun _ => (Box.height_pos _).le) fun _ => le_max_right _ _)
  let Λ (X : ℤ × Index n (.sym M) → Class P) (a) := (ContinuousLinearMap.mk (.mulRight ℂ (X a)) (continuous_mul_const _)) ∘L Zero.labelMap (supports_jump (.of h a.2) a.1)
  have hV := hU.reindex (Prod.fst (β := {w : Jet 2 (Mat n) // ‖w‖ ≤ 1})) .self
  have p := isPoly_sum (isPoly_Z (k := k) P hV (·.1.1) (w := (·.2)) (.of_le_const 1 (·.2.2))) (isPoly_S P hV (·.1.1) (w := (·.2)) (.of_le_const 1 (·.2.2)))
  refine ((Generic.all fun d : Datum n (.sym M) => .all fun t => generic_solves P hU h counted_stepSize Prod.fst (flat_cellSum fl d t)).allOrders
    (Λ := Sum.elim (Λ fun a => cls (z : P → ℝ) * powers k P (.of h a.2) a.1) (Λ fun a => powers (k + 1) P (.of h a.2) a.1))
    (Zero.counted_sum counted_stepSize counted_stepSize) ((p.reindex (Equiv.sumProdDistrib _ _ _) (Bounded.self.congr ?_)).congr ?_)).mono fun B ⟨s, L, u, e⟩ =>
      ⟨fun a => (fdeg n : ℂ)⁻¹ • L (.inl a), fun a w => (map_smul B.incl _ (L (.inl a) w)).trans (congrArg _ ((e _ w).trans (mul_left_comm ..))),
        (Bounded.const _).smul (u.comp Sum.inl), fun a => ⟨_, e (.inr a)⟩, fun a => Kind.solves_pull fun t => (s _ t).1 a,
        fun d t => (s d t).2⟩
  · rintro ⟨a | a, w⟩ <;> rfl
  · rintro ⟨a | a, w⟩; exacts [mul_left_comm .., rfl]

variable {h}

theorem negligible_theta {φ : ℤ × Index n (.sym M) → Test (Fin n × Fin k) B} (u : Uniform M (fun a => ((atlas n).box a.2.1).height) (fun a => ((atlas n).box a.2.1).center) φ)
    (z : ∀ a, φ a ≠ 0 → StepMeetsChart a ∧ OneLeg (.of h a.2) ∧ Regular (straight (.of h a.2) (φ a)).mat ∧ Regular (Test.fieldFourierTransform (straight (.of h a.2) (φ a))).mat) (γ) :
    Negligible (fun a : ℤ × Index n (.sym M) => ((atlas n).box a.2.1).height) fun a => theta (straight (.of h a.2) (φ a)).mat γ := fun K => by
  let c (a : ℤ × Index n (.sym M)) : ℂ := (big ((atlas n).box a.2.1).height ^ K : ℝ)
  have b : Bounded _ c := (Bounded.self.big.pow K).ofReal
  have e (a) : straight (.of h a.2) (c a • φ a) = c a • straight (.of h a.2) (φ a) := rfl
  have s := summable_family (Uniform.family (h := h) (φ := fun a => c a • φ a) ⟨u.1, fun a => (Test.level_smul_dvd _ _).trans (u.2 a),
    u.3.1.of_le_mul (b.comp _) fun _ => by simp [norm_smul, mul_comm], u.3.2.of_le_mul (b.comp _) fun _ => by simp [norm_smul, mul_comm]⟩ fun a ne =>
      (z a (right_ne_zero_of_smul ne)).imp_right <| .imp_right <| .imp (fun r X v p q => smul_eq_zero_of_right (c a) (r X v p q)) fun r X v p q => by
        rw [e, map_smul]; exact smul_eq_zero_of_right (c a) (r X v p q)) γ
  refine ⟨_, fun a => le_of_eq_of_le ?_ (s.le_tsum a fun _ _ => norm_nonneg _)⟩
  rw [show theta (straight (.of h a.2) (c a • φ a)).mat γ = c a • theta (straight (.of h a.2) (φ a)).mat γ from tsum_const_smul'' _, norm_smul,
    Complex.norm_of_nonneg (big_pow_pos _ _).le]

namespace Serves

variable (σ : Serves B Ψ h)

def F₀ (_ : Serves B Ψ h) (a : ℤ × Index n (.sym M)) : Test (Fin n × Fin (k + 1)) B := (weightedDivisorKind k P a.1).mainTest (.of h a.2) B Ψ
def Z₀ (a : ℤ × Index n (.sym M)) : Test (Fin n × Fin (k + 1)) B := push (σ.L a) (Zero.labelTest (Chart.of h a.2).datum (Zero.anchor (Chart.of h a.2).box) Ψ)

def F (a : ℤ × Index n (.sym M)) : Test (Fin n × Fin (k + 1)) B := straight (.of h a.2) (σ.F₀ a)
def Z (a : ℤ × Index n (.sym M)) : Test (Fin n × Fin (k + 1)) B := straight (.of h a.2) (σ.Z₀ a)

theorem isMain (a) : (weightedDivisorKind k P a.1).IsMain Ψ (.of h a.2) fun γ => B.incl (theta (σ.F a).mat γ) := Kind.isMain (.inl ⟨fun _ => a.1, rfl⟩) (σ.solves a)

theorem incl_Z (a γ) : B.incl (theta (σ.Z a).mat γ) = (fdeg n : ℂ)⁻¹ • (weightedDivisorKind k P a.1).logPart (.of h a.2) Ψ γ := by
  rw [Z, Z₀, Zero.straight_push, Zero.theta_push]; exact σ.incl a _

theorem term_eq (a γ) : B.incl (term σ.F σ.Z a γ) = B.incl (theta (σ.F a).mat γ) - logDet γ • (weightedDivisorKind k P a.1).logPart (.of h a.2) Ψ γ := by
  rw [incl_term, σ.incl_Z, smul_smul, logDet, div_eq_mul_inv]

theorem L_eq_zero_of_not_alive {a} (z : ¬HasChainStep (.of h a.2) a.1) : σ.L a = 0 := ContinuousLinearMap.ext fun w => B.injective (by simp [σ.incl, weightedExceptionalDivisor_of_not_alive z])
theorem F0_eq_zero_of_not_alive {a} (z : ¬HasChainStep (.of h a.2) a.1) : σ.F₀ a = 0 := ext_slice fun y => by simp [F₀, mainMap_eq_zero_of_not_alive z]
theorem Z0_eq_zero_of_not_alive {a} (z : ¬HasChainStep (.of h a.2) a.1) : σ.Z₀ a = 0 := by rw [Z₀, σ.L_eq_zero_of_not_alive z]; rfl
theorem F_eq_zero_of_not_alive {a} (z : ¬HasChainStep (.of h a.2) a.1) : σ.F a = 0 := by rw [F, σ.F0_eq_zero_of_not_alive z, Zero.straight_zero]
theorem Z_eq_zero_of_not_alive {a} (z : ¬HasChainStep (.of h a.2) a.1) : σ.Z a = 0 := by rw [Z, σ.Z0_eq_zero_of_not_alive z, Zero.straight_zero]

theorem uniform_F : Uniform M (fun a => ((atlas n).box a.2.1).height) (fun a => ((atlas n).box a.2.1).center) σ.F₀ := by
  have key {X : Type} {w} {f : (ℤ × Index n (.sym M)) × X → B} (r : Rapid (stepSize ·.1) w f) (z : ∀ x, ¬HasChainStep (.of h x.1.2) x.1.1 → 0 = f x) :
      Rapid (fun x => ((atlas n).box x.1.2.1).height) w f :=
    .by_cases (fun x => HasChainStep (.of h x.1.2) x.1.1) ((r.comp Subtype.val).trans ((bounded_height_stepSize_on_alive h).imp fun _ l x => l ⟨_, x.2⟩) .self) (Rapid.zero.congr fun x => z _ x.2)
  exact Zero.uniform_mapSlices _ fun d t => ⟨key (σ.decays d t).1 fun _ z => by simp [mainMap_eq_zero_of_not_alive z], key (σ.decays d t).2 fun _ z => by simp [mainMap_eq_zero_of_not_alive z]⟩

theorem uniform_Z : Uniform M (fun a => ((atlas n).box a.2.1).height) (fun a => ((atlas n).box a.2.1).center) σ.Z₀ :=
  Zero.uniform_label (fun a : ℤ × Index n _ => .of h a.2) (.by_cases (fun a => HasChainStep (.of h a.2) a.1) ((σ.bounded.comp Subtype.val).trans (bounded_height_stepSize_on_alive h))
    ((Bounded.const 0).congr fun a => (σ.L_eq_zero_of_not_alive a.2).symm)) Ψ

variable (b : Base M ℓ Ψ)
include b

theorem regular_push {L : Jet 2 (Mat n) →L[ℂ] B} {U : Chart n (.sym M)} (j) (z : ∀ w, value (P := P) U w * weightedExceptionalDivisor U j 1 = 0 → B.incl (L w) = 0) :
    Regular (Test.fieldFourierTransform (push L (chartTest U Ψ))).mat :=
  Zero.regular_transform_label b.1 b.level fun w e => B.injective <| (z w <| (mul_congr_patch (w' := 0) (supports_jump U j)
    fun p m => e _ (Chart.commute_g b.field (isFixed p) m)).trans (zero_mul _)).trans (map_zero _).symm

theorem regular_Z (a) (z : σ.Z₀ a ≠ 0) : StepMeetsChart a ∧ OneLeg (.of h a.2) ∧ Regular (σ.Z a).mat ∧ Regular (Test.fieldFourierTransform (σ.Z a)).mat :=
  have l := not_not.1 (mt σ.Z0_eq_zero_of_not_alive z)
  ⟨l.stepMeetsChart_of_alive h, l.oneLeg b.field, fun X v p q => (congrArg (σ.L a) (Zero.regular_pullTest b.1 b.level (l.oneLeg b.field) _ X v p q)).trans (map_zero _),
    regular_push b (L := σ.L a) (U := .of h a.2) a.1 fun w e => by simp [σ.incl, e]⟩

theorem regular_F (a) (z : σ.F₀ a ≠ 0) : StepMeetsChart a ∧ OneLeg (.of h a.2) ∧ Regular (σ.F a).mat ∧ Regular (Test.fieldFourierTransform (σ.F a)).mat := by
  have l := not_not.1 (mt σ.F0_eq_zero_of_not_alive z)
  have o := l.oneLeg b.field
  refine ⟨l.stepMeetsChart_of_alive h, o, Zero.regular_pullTest b.1 b.level o _, ?_⟩
  by_cases cl : a.2.2.1.Clean
  · exact Zero.regular_transform_clean b.1 b.level o cl _
  obtain ⟨L, e⟩ := σ.companion a
  have (Φ : SchwartzMap _ ℂ) : (weightedDivisorKind k P a.1).mainMap (.of h a.2) B Φ = (Zero.nearMap 2 (Zero.anchor (Chart.of h a.2).box) Φ).postcompCLM L := Kind.mainMap_eq fun _ g l => by
    rw [Kind.W, sum_eq_zero fun _ m => (cl (Chart.mem_sheets.1 m).clean_base).elim, add_zero, ← Kind.S, ← e]
    refine (B.incl.hasSum (L.hasSum (hasSum_Θ _ _))).congr_fun fun t => ?_
    rw [spreadTest_rat, show (tens Φ g).slice (ratToFinite t) = g (ratToFinite t) • Φ by ext; simp [l.coe_tens]]
    simp only [map_smul, _root_.smul_apply, SchwartzMap.postcompCLM_apply]
  rw [show σ.F a = push L (chartTest (.of h a.2) Ψ) from
    congrArg (straight (.of h a.2)) (show σ.F₀ a = push L (Zero.labelTest a.2.2.1 (Zero.anchor (Chart.of h a.2).box) Ψ) from Test.ext fun x => congr($(this _) (real x)))]
  exact regular_push b a.1 fun w z => by simp [e, Kind.S, weightedDivisorKind, z]

theorem family_F : Family σ.F := σ.uniform_F.family (σ.regular_F b)
theorem family_Z : Family σ.Z := σ.uniform_Z.family (σ.regular_Z b)

theorem negligible (γ) : Negligible (fun a : ℤ × Index n (.sym M) => (Chart.of h a.2).height) fun a => B.incl (term σ.F σ.Z a γ) :=
  negligible_incl B ((negligible_theta σ.uniform_F (σ.regular_F b) γ).sub ((Bounded.const _).smul_negligible (negligible_theta σ.uniform_Z (σ.regular_Z b) γ)))

theorem hasSum_term {κ : Type} {e : κ → ℤ × Index n (.sym M)} (i : e.Injective) (γ) :
    HasSum (fun a => term σ.F σ.Z (e a) γ) (∑' a, theta (σ.F (e a)).mat γ - (Real.log (detNorm γ) : ℂ) • ∑' a, theta (σ.Z (e a)).mat γ) :=
  ((summable_family (σ.family_F b) γ).of_norm.comp_injective i).hasSum.sub (((summable_family (σ.family_Z b) γ).of_norm.comp_injective i).hasSum.const_smul _)

theorem term_finite {γ} (r : RamanujanBound.Cusp.compArch γ = 1) (a) : B.incl (term σ.F σ.Z a γ) = (weightedDivisorKind k P a.1).extend (.of h a.2) Ψ γ :=
  (σ.term_eq a γ).trans ((σ.isMain a).sub_log b r)

theorem closed : Zero.Closed σ.F σ.Z := by
  refine ⟨σ.family_F b, σ.family_Z b, fun γ => (σ.hasSum_term b Function.injective_id γ).tsum_eq.trans (B.injective ?_)⟩
  rw [map_sub, map_smul, map_zero]
  refine (((auto_family (σ.family_F b)).map B.incl.continuous).sub_smul auto_log ((auto_family (σ.family_Z b)).map B.incl.continuous)).ext
    (𝓖 := fun _ => 0) ⟨continuous_const, fun _ _ => rfl⟩ (fun γ r => ?_) γ
  rw [← map_smul, ← map_sub]
  exact (B.incl.hasSum (σ.hasSum_term b Function.injective_id γ)).unique ((b.obeys P h r).total.congr_fun (σ.term_finite b r))

theorem hasSum_upTo (j γ) : HasSum (fun a : {a : ℤ × Index n (.sym M) // a.1 < j} => B.incl (term σ.F σ.Z a γ)) (B.incl (upTo σ.F σ.Z j γ)) :=
  B.incl.hasSum (σ.hasSum_term b Subtype.val_injective γ).summable.hasSum

theorem restrict {U : Chart n (.sym M)} (A : U.Adapted j) {C} {D : P → ℝ} {t : Tame D} {𝓖} (main : (restricted k C t j).IsMain Ψ U 𝓖) (γ) :
    cls (truncateDivisorAt U C D) * B.incl (upTo σ.F σ.Z j γ) = 𝓖 γ - logDet γ • (restricted k C t j).logPart U Ψ γ := by
  have auto := ((auto_before (σ.family_F b) j).map B.incl.continuous).sub_smul auto_log ((auto_before (σ.family_Z b) j).map B.incl.continuous)
  simp only [← map_smul, ← map_sub, ← (σ.hasSum_term b Subtype.val_injective _).tsum_eq] at auto
  refine (auto.mul _).ext (main.auto.sub_smul auto_logDet (Kind.auto_logPart _ U Ψ)) (fun γ r => ?_) γ
  rw [main.sub_log b r]
  refine ((hasSum_subtype_iff_indicator (s := {a : ℤ × Index n (.sym M) | a.1 < j}) (f := fun a => cls (truncateDivisorAt U C D) * B.incl (term σ.F σ.Z a γ))).1
    ((σ.hasSum_upTo b j γ).mul_left _)).unique (((b.obeys P h r).restrict A C t).congr_fun fun a => ?_)
  simp only [Set.indicator, Set.mem_setOf_eq, σ.term_finite b r, ite_mul, zero_mul]

theorem mul_term {a} (m : c ∈ avoid (timeOf P (.of h a.2))) (γ) :
    c * B.incl (term σ.F σ.Z a γ) = c * (weightedDivisorKind k P a.1).S (.of h a.2) (theta (chartTest (.of h a.2) Ψ).mat γ) := by
  rw [σ.term_eq, mul_sub, (σ.isMain a).mul_eq b fun s => Kind.mul_V _ (avoid_sheet s m), sub_eq_self, mul_smul_comm, Kind.logPart, labAt]
  exact smul_eq_zero_of_right _ (by
    linear_combination (weightedDivisorKind k P a.1).Y (.of h a.2) * avoid_z m (acts_of (Zero.isLabel_value _ (theta (chartTest (.of h a.2) Ψ).mat γ)) ((weightedDivisorKind k P a.1).supports _)))

theorem mul_main {a W} {X Y : Class P} (e : ∀ D : P → ℂ, (Chart.of h a.2).Supports D → cls D * X = cls (z : P → ℝ) * cls (value (.of h a.2) W * D) * Y) (γ) :
    X * B.incl (theta (σ.F a).mat γ) = X * (weightedDivisorKind k P a.1).S (.of h a.2) (theta (chartTest (.of h a.2) Ψ).mat γ) := by
  refine (σ.isMain a).mul_eq b (fun {M' _ U' Φ} s l => (((weightedDivisorKind k P a.1).lin_V U').mul_left X).ext .zero (fun φ l => ?_) l) γ
  simp only [Kind.V_prod _ _ l]
  simp only [weightedDivisorKind, singleStepPoly_zero, powers, mul_sum, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => ?_
  linear_combination (∏ i' ∈ univ.erase i, aCls P U' (cutAt a.1 i i') 0 (φ i')) * e _ (supports_base s (supports_mass U' a.1 (fits_sym (l i)))) -
    (∏ i' ∈ univ.erase i, xCls P U' (cutAt a.1 i i')) * e _ (supports_base s (acts_slopes U' φ univ (supports_jump U' a.1))) +
    Y * term_kill (z_mem_avoid _) l (acts_sheet (P := P) s W) a.1 i

end Serves

end Grand.Series
