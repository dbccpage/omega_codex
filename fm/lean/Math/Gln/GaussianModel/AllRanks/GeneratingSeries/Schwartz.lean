import Gln.GaussianModel.AllRanks.GeneratingSeries.FluxPolynomials
import Gln.GaussianModel.AllRanks.GeneratingSeries.CocycleExtension

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset 𝔸 Converse
open Test (slide)
open Zeta (theta)
open Zero (Space pullTest mapSlices cellSum straight)
open scoped SchwartzMap

variable {n k M M' : ℕ} [HasField n] {P α E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Level.linear {ι : Type} [Fintype ι] {h : (ι → 𝔸f) → ℂ} (l : Level h M) : IsLinearMap ℂ fun Φ : 𝓢(Euc ι, ℂ) => tens Φ h :=
  ⟨fun _ _ => by ext; simp [l.coe_tens, mul_add], fun _ _ => by ext; simp [l.coe_tens, mul_left_comm]⟩

variable [Setting n P] [NeZero M] [NeZero M']

theorem slice_eq_sum {φ : Test (Fin n × Fin k) ℂ} (l : φ.level ∣ M) (y) :
    φ.slice y = ∑ a : Fin n × Fin k → Fin (M ^ 2), coset M (fun i => a i) y • φ.slice (ratToFinite (frac M fun i => a i)) := SchwartzMap.ext fun u => by
  have h := Test.hasLevel_iff.2 ⟨NeZero.ne M, l⟩
  simpa [mul_comm] using Level.eq_sum (h := fun y => φ (vec u y)) ⟨NeZero.ne M, h.support, fun m => congr($(h.slice_eq m) u)⟩ y

theorem two_le_of (h : 3 ≤ (Window.sym M).size) : 2 ≤ M := by by_contra! c; exact absurd (h.trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ c) 2)) (by simp)

theorem auto_theta [CompleteSpace E] (F : Test (Fin n × Fin k) E) : Auto (theta F.mat) := ⟨Zeta.continuous_theta F, Zeta.theta_global _⟩

theorem three_pow (h : 3 ≤ (Window.sym M).size) (f : ℕ) : 3 ≤ (Window.sym (M ^ (f + 1))).size := three_of_dvd h (dvd_pow_self M f.succ_ne_zero)

variable [NeZero n]

namespace Kind

variable (K : Kind P k) (U : Chart n (.sym M)) (B : Space P) {Φ : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ)} {Ψ : Test (Fin n × Fin (k + 1)) ℂ}

def graph : Submodule ℂ (𝓢(Euc (Fin n × Fin (k + 1)), ℂ) × 𝓢(Euc (Fin n × Fin (k + 1)), B)) where
  carrier := {p | ∀ e h, Level h (M ^ (e + 1)) → HasSum (fun t => h (ratToFinite t) • B.incl (p.2 (real (rat t)))) (K.W (M ^ (e + 1)) U (tens p.1 h))}
  zero_mem' _ _ l := by simp [l.linear.map_zero, (K.linear_W U).map_zero, hasSum_zero]
  add_mem' a b e h l := by simpa [l.linear.map_add, (K.linear_W U).map_add] using (a e h l).add (b e h l)
  smul_mem' c _ a e h l := by simpa [l.linear.map_smul, (K.linear_W U).map_smul, smul_comm c] using (a e h l).const_smul c

theorem exists_mainMap : ∃ T : _ →ₗ[ℂ] _, ∀ p ∈ K.graph U B, T p.1 = p.2 := by
  obtain ⟨g, e⟩ := (LinearMap.fst ℂ _ _ ∘ₗ (K.graph U B).subtype).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun p (z : p.1.1 = 0) =>
    Subtype.ext <| Prod.ext z <| SchwartzMap.ext fun x => B.injective <| (atoms_unique (two_le_of U.three_le) B.incl p.1.2 (fun e h l => by
      simpa only [z, l.linear.map_zero, (K.linear_W U).map_zero] using p.2 e h l) x).trans (map_zero _).symm
  exact ⟨.snd ℂ _ _ ∘ₗ (K.graph U B).subtype ∘ₗ g, fun p m => congr(($e ⟨p, m⟩).1.2)⟩

def mainMap := (K.exists_mainMap U B).choose

def Solves (Φ : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ)) : Prop := (Φ, K.mainMap U B Φ) ∈ K.graph U B

abbrev mainTest (Ψ : Test (Fin n × Fin (k + 1)) ℂ) := mapSlices (K.mainMap U B) (pullTest U.datum Ψ)

variable {K U B}

theorem mainMap_eq {F} (h : (Φ, F) ∈ K.graph U B) : K.mainMap U B Φ = F := (K.exists_mainMap U B).choose_spec _ h

theorem Solves.smul (h : K.Solves U B Φ) (c : ℂ) : K.Solves U B (c • Φ) := by rw [Solves, map_smul]; exact Submodule.smul_mem _ c h

theorem solves_pull (h : ∀ t, K.Solves U B (cellSum U.datum Ψ t)) (y) : K.Solves U B ((pullTest U.datum Ψ).slice y) := by
  rcases Zero.slice_pullTest_cases U.datum Ψ y with e | ⟨t, e⟩ <;> rw [e]
  exacts [by rw [Solves, map_zero]; exact zero_mem _, h t]

end Kind

variable (n k M α) in
@[ext] structure Probe where
  index : α
  exp : ℕ
  dual : Bool
  point : Fin n × Fin (k + 1) → ℤ
  le : ‖zr point‖ ≤ (M ^ (exp + 1) : ℕ) ^ 2

variable (K : α → Kind P k) (U : α → Chart n (.sym M)) (H : α → ℝ) (Φ : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ)) {F : ℝ}

namespace Probe

def size (x : Probe n k M α) : ℝ := big (H x.index) * M ^ (x.exp + 1)
def value (x : Probe n k M' α) : Class P := (K x.index).W (M' ^ (x.exp + 1)) (U x.index) (tens Φ (probe x.dual (M' ^ (x.exp + 1)) x.point))

theorem bounded_index : Bounded (size H) fun x : Probe n k M α => H x.index :=
  Bounded.self.of_abs_le fun _ => (abs_le_big _).trans (le_mul_of_one_le_right (big_pos _).le (one_le_pow₀ (Nat.one_le_cast.2 NeZero.one_le)))

theorem bounded_level : Bounded (size H) fun x : Probe n k M α => ((M ^ (x.exp + 1) : ℕ) : ℝ) :=
  Bounded.self.of_nonneg (fun _ => Nat.cast_nonneg _) fun _ => (Nat.cast_pow _ _).trans_le (le_mul_of_one_le_left (by positivity) (one_le_big _))

variable {H} in
theorem counted (two : 2 ≤ M) (c : Counted H) : Counted (size (n := n) (k := k) (M := M) H) := by
  obtain ⟨d, s⟩ := exists_summable (Fin n × Fin (k + 1))
  have prod {A B : Type} {S : A → ℝ} {T : B → ℝ} (a : Counted S) (b : Counted T) := a.prod b (bounded_left _ _) (bounded_right _ _)
  have t := (prod c (prod counted_nat (prod (.of_finite (S := fun _ : Bool => 0)) (.of_summable (S := (‖zr ·‖)) (fun _ => by positivity) s (by bounded))))).comp
    (e := fun x : Probe n k M α => (x.index, x.exp, x.dual, x.point)) fun x y e => by simpa [Probe.ext_iff] using e
  exact t.mono ((bounded_index H).big.mul (((bounded_level H).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => Nat.cast_le.2
    (x.exp.le_succ.trans (Nat.lt_pow_self two).le)).big.mul ((Bounded.const _).mul (((bounded_level H).pow 2).of_nonneg (fun _ => norm_nonneg _) (·.le)).big).big).big)

end Probe

variable {K U H Φ}

theorem Fine.atoms (f : Fine K) (h : Chart.IsBounded H U) (dv : M ∣ M') (three : 3 ≤ (Window.sym M').size) {B : Space P}
    (blur : (∃ A, ∀ i, (U i).box.center.q'.trace ≤ A) ∨ Φ ∈ flat n _ F ∧ ∃ j : α → ℤ, K = fun i => weightedDivisorKind k P (j i))
    (keeps : Keeps B (Probe.size H) (Probe.value (M' := M') K U Φ)) : ∃ G : α → 𝓢(Euc (Fin n × Fin (k + 1)), B),
      (∀ a e h, Level h (M' ^ (e + 1)) → HasSum (fun t => h (ratToFinite t) • B.incl (G a (real (rat t)))) ((K a).W (M' ^ (e + 1)) (U a) (tens Φ h))) ∧
      Zero.Decays H (fun a => (U a).box.center) G := by
  have pos (e : ℕ) : (0 : ℤ) < ((M' ^ (e + 1)) ^ 2 : ℕ) := Int.natCast_pos.2 (NeZero.pos _)
  let e (x : α × ℕ × Bool × (Fin n × Fin (k + 1) → ℤ)) : Probe n k M' α := ⟨x.1, x.2.1, x.2.2.1, fun i => x.2.2.2 i % ((M' ^ (x.2.1 + 1)) ^ 2 : ℕ),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.norm_of_nonneg (Int.cast_nonneg (Int.emod_nonneg _ (pos _).ne'))).trans_le
      ((Int.cast_le.2 (Int.emod_lt_of_pos _ (pos _)).le).trans (by simp))⟩
  have eq (x) : Probe.value K U Φ (e x) = (K x.1).W (M' ^ (x.2.1 + 1)) (U x.1) (tens Φ (probe x.2.2.1 (M' ^ (x.2.1 + 1)) x.2.2.2)) := by
    simp only [Probe.value, probe, e, char_congr (NeZero.ne _) fun i => Int.dvd_emod_sub_self (x := x.2.2.2 i),
      coset_congr (NeZero.ne _) fun i => Int.dvd_emod_sub_self (x := x.2.2.2 i)]
  have hU := h.reindex Prod.fst ((Probe.bounded_index H).comp e)
  have hL := (Probe.bounded_level H).comp e
  have hb : Bounded _ fun x : α × _ => (U x.1).box.height := hU.height
  obtain ⟨y, inc, r⟩ := keeps.rapid e (w := fun x => least (weightOf x.2.2.1 (U x.1).box) (M' ^ (x.2.1 + 1)) x.2.2.2)
    ((((Bounded.const 1).add ((Bounded.const _).mul ((Bounded.const 2).mul hb))).add (((Bounded.const _).mul hb).mul (hL.pow 2))).of_nonneg
      (fun _ => zero_le_one.trans ((weight_weightOf _ _).one_le_least _ _)) fun x => least_le _ _ _ _)
    (((f.comp Prod.fst).rapid_least hU hL (fun _ => three_pow three _) _ _ (blur.imp (.imp fun _ l _ => l _)
      (.imp_right fun ⟨j, q⟩ => ⟨(j ·.1), by rw [q]⟩))).congr fun x => (eq x).symm)
  obtain ⟨g, left⟩ := B.incl.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 B.injective)
  replace left (y) : g (B.incl y) = y := congr($left y)
  obtain ⟨G, sum, near, far⟩ := exists_atoms (two_le_of three) ((Bounded.const _).mul h.height) (fun a s => weight_weightOf s (U a).box)
    (fun a e => g ∘ₗ ((K a).linear_W (M' := M' ^ (e + 1)) (U a)).mk') (fun a e _ _ l => congrArg g ((K a).W_level (U a) (dv.trans (dvd_pow_self M' e.succ_ne_zero))
      (pow_dvd_pow M' (by omega)) l)) Φ (r.congr fun x => by rw [← left (y x), inc, eq]; rfl)
  have mem (a e h) (l : Level h (M' ^ (e + 1))) :
      HasSum (fun t => h (ratToFinite t) • B.incl (G a (real (rat t)))) ((K a).W (M' ^ (e + 1)) (U a) (tens Φ h)) := by
    obtain ⟨v, q⟩ : ((K a).linear_W (M' := M' ^ (e + 1)) (U a)).mk' _ (tens Φ h) ∈ LinearMap.range B.incl.toLinearMap := by
      rw [l.tens_eq, map_sum]
      exact sum_mem fun m _ => by rw [map_smul]; exact Submodule.smul_mem _ _ ⟨_, (inc (a, e, false, fun i => m i)).trans (eq _)⟩
    have := B.incl.hasSum (sum a e h l)
    rw [LinearMap.comp_apply, ← q, ContinuousLinearMap.coe_coe, left] at this
    exact (show B.incl v = (K a).W _ (U a) (tens Φ h) from q) ▸ this.congr_fun fun _ => (map_smul ..).symm
  have le (s) : Bounded (fun x : α × Euc (Fin n × Fin (k + 1)) => weightOf s (U x.1).box x.2) fun x => (U x.1).box.center.q'.trace + Zero.len (formOf s (U x.1).box) x.2 :=
    (Bounded.self.sub (.const 1)).congr fun _ => by rw [weightOf]; ring
  exact ⟨G, mem, near.trans .self (le false), far.trans .self (le true)⟩

theorem Fine.solves (f : Fine K) (h : Chart.IsBounded H U) (three : 3 ≤ (Window.sym M).size) {B : Space P}
    (blur : (∃ A, ∀ i, (U i).box.center.q'.trace ≤ A) ∨ Φ ∈ flat n _ F ∧ ∃ j : α → ℤ, K = fun i => weightedDivisorKind k P (j i)) (keeps : Keeps B (Probe.size H) (Probe.value (M' := M) K U Φ)) :
    (∀ a, (K a).Solves (U a) B Φ) ∧ Zero.Decays H (fun a => (U a).box.center) fun a => (K a).mainMap (U a) B Φ := by
  obtain ⟨G, mem : ∀ a, (Φ, G a) ∈ (K a).graph (U a) B, d⟩ := f.atoms h dvd_rfl three blur keeps
  simpa only [Kind.Solves, Kind.mainMap_eq (mem _)] using And.intro mem d

variable (P) in
theorem generic_solves (h : Chart.IsBounded H U) (three : 3 ≤ (Window.sym M).size) (c : Counted H) (j : α → ℤ) (fl : Φ ∈ flat n _ F) : Generic k fun B =>
    (∀ a, (weightedDivisorKind k P (j a)).Solves (U a) B Φ) ∧ Zero.Decays H (fun a => (U a).box.center) fun a => (weightedDivisorKind k P (j a)).mainMap (U a) B Φ := by
  obtain ⟨E⟩ := nonempty_expansion (N := 1) (Test.level_cell_one Φ).dvd
  refine (generic_keeps E.counted (Probe.counted (two_le_of three) c) E.negligible (.sum_fixed fun e => .smul ?_ (.const _))
    fun x => (weightedDivisorKind k P (j x.index)).hasSum_prodTest_columnRealImagPart (U x.index) E x.dual x.point).mono fun B => Fine.solves (.inl ⟨j, rfl⟩) h three (.inr ⟨fl, j, rfl⟩)
  exact isPoly_W P (h.reindex (fun x : E.Index × Probe n k M α => x.2.index) (((Probe.bounded_index H).comp Prod.snd).trans (bounded_right _ _)))
    (((Probe.bounded_level H).comp Prod.snd).trans (bounded_right _ _)) _ (fun _ _ => level_columnRealImagPart ..)
    fun a l => (E.uniformly a l).imp fun _ b x => (seminorm_columnRealImagPart ..).trans (b x.1)

theorem Fine.bounded_value (f : Fine K) (h : Chart.IsBounded H U) (three : 3 ≤ (Window.sym M').size) : Bounded (Probe.size H) (Probe.value (M' := M') K U Φ) :=
  (Fine.rapid_depth (L := fun x : Probe n k M' α => M' ^ (x.exp + 1)) (f.comp Probe.index) (h.reindex Probe.index (Probe.bounded_index H)) (Probe.bounded_level H)
    (fun x => three_pow three x.exp) Probe.dual Probe.point Φ).bounded

theorem exists_keeps {T I : Type} [Fintype T] {R : I → ℝ} (c : Counted R) (X : T → I → Class P) (b : ∀ t, Bounded R (X t)) : ∃ B : Space P, ∀ t, Keeps B R (X t) := by
  have s : Bounded R fun i => ∑ t, ‖X t i‖ := .sum fun t _ => (b t).norm
  exact (Space.exists_holds (R := fun x : T × I => R x.2) (X := fun x => X x.1 x.2) (Λ := fun _ : Empty => (0 : ℂ →L[ℂ] Class P)) (S := fun _ => 0)
    ((Counted.of_finite (S := fun _ => 0)).prod c (.const _) .self) .of_finite
    ((s.comp Prod.snd).of_le fun x => single_le_sum (f := fun t => ‖X t x.2‖) (fun _ _ => norm_nonneg _) (mem_univ x.1)) ⟨0, (·.1.elim)⟩).imp
      fun B h t => (keeps_of_holds h).comp (t, ·)

namespace Kind

variable {K : Kind P k} {U : Chart n (.sym M)} {B : Space P} {Ψ : Test (Fin n × Fin (k + 1)) ℂ} (f : Fine fun _ : Unit => K)
include f

theorem Solves.hasSum (s : K.Solves U B Φ) (dv : M ∣ M') {h} (l : Level h M') :
    HasSum (fun t => h (ratToFinite t) • B.incl (K.mainMap U B Φ (real (rat t)))) (K.W M' U (tens Φ h)) := by
  have three := three_of_dvd U.three_le dv
  obtain ⟨B', keeps⟩ := exists_keeps (Probe.counted (H := fun _ : Unit => 0) (two_le_of three) .of_finite)
    (fun _ : Unit => Probe.value (M' := M') (fun _ : Unit => K) (fun _ => U) Φ) fun _ => f.bounded_value U.isBounded three
  obtain ⟨G, sum, -⟩ := f.atoms (F := 0) (U := fun _ => U) U.isBounded dv three (.inl ⟨U.box.center.q'.trace, fun _ => le_rfl⟩) (keeps ())
  have key {L e : ℕ} [NeZero L] {h} (a : M ∣ L) (b : L ∣ M' ^ (e + 1)) (l : Level h L) :
      HasSum (fun t => h (ratToFinite t) • B'.incl (G () (real (rat t)))) (K.W L U (tens Φ h)) := K.W_level U a b (l.dvd Φ) ▸ sum () e h (l.mono b (NeZero.ne _))
  refine (key (e := 0) dv (by simp) l).congr_fun fun t => congrArg _ (sub_eq_zero.1 ?_)
  simpa using atoms_unique (two_le_of U.three_le) (B.incl ∘L .fst ℂ B B' - B'.incl ∘L .snd ℂ B B')
    ((K.mainMap U B Φ).postcompCLM (.inl ℂ B B') + (G ()).postcompCLM (.inr ℂ B B')) (fun e h l => by
      simpa [smul_sub] using (s e h l).sub (key (dvd_pow_self M e.succ_ne_zero) (pow_dvd_pow_of_dvd dv _) l)) (real (rat t))

theorem theta_main (h : ∀ y, K.Solves U B (Ψ.slice y)) (dv : M ∣ M') (l : Ψ.level ∣ M') :
    B.incl (theta (mapSlices (K.mainMap U B) Ψ).mat 1) = K.W M' U Ψ := by
  have c (m : Fin n × Fin (k + 1) → ℤ) := level_coset (NeZero.ne M') m
  refine ((B.incl.hasSum (hasSum_theta _)).unique ((hasSum_sum (s := univ) fun (a : _ → Fin (M' ^ 2)) _ =>
    (h (ratToFinite (frac M' fun i => a i))).hasSum f dv (c fun i => a i)).congr_fun fun t => ?_)).trans ?_
  · rw [Zero.mapSlices_apply, slice_eq_sum l]; simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, finite_rat]
  · refine (map_sum (K.linear_W U).mk' _ _).symm.trans (congrArg (K.W _ U) (Test.ext fun x => ?_))
    simpa [(c _).coe_tens] using congr($(slice_eq_sum l (finite x)) (real x)).symm

theorem isMain (h : ∀ y, K.Solves U B ((pullTest U.datum Ψ).slice y)) : K.IsMain Ψ U fun γ => B.incl (theta (straight U (K.mainTest U B Ψ)).mat γ) :=
  ⟨(auto_theta _).map B.incl.continuous, fun r dv l => by rw [theta_finite r, theta_main f (fun y => by rw [slice_spin r]; exact h _) dv l]⟩

end Kind

theorem exists_restricted (U : Chart n (.sym M)) (C) {D : P → ℝ} (t : Tame D) (j) (Ψ : Test (Fin n × Fin (k + 1)) ℂ) :
    ∃ (B : Space P) (G : Test (Fin n × Fin (k + 1)) B), (restricted k C t j).IsMain Ψ U fun γ => B.incl (theta G.mat γ) := by
  have f : Fine fun _ : Unit => restricted k C t j := .inr ⟨C, D, t, j, rfl⟩
  generalize restricted k C t j = K at f
  obtain ⟨B, keeps⟩ := exists_keeps (Probe.counted (H := fun _ : Unit => 0) (two_le_of U.three_le) .of_finite)
    (fun c => Probe.value (M' := M) (fun _ : Unit => K) (fun _ => U) (cellSum U.datum Ψ c)) fun c => f.bounded_value U.isBounded U.three_le
  exact ⟨B, _, Kind.isMain f (Kind.solves_pull fun c =>
    (f.solves (F := 0) (U := fun _ => U) U.isBounded U.three_le (.inl ⟨U.box.center.q'.trace, fun _ => le_rfl⟩) (keeps c)).1 ())⟩

end Grand.Series
