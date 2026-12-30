import Gln.GaussianModel.Arakelov.Currents.CycleModels.InfinitePlace
import Gln.GaussianModel.Arakelov.AdmissibleNumbers.Coordinates
import Gln.GaussianModel.Arakelov.Digits.AdmissibleNumbers
import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Main

noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties GaussianFoundations.Laurent QuaternionForms Function MulOpposite
open Arakelov.Current (Moderate AtMost)
open Arakelov.Legs (sized)
open RankTwoForms.Planes (Adm)
open GaussianFoundations (Site)
variable {τ : Maass.Scale} {E A : Type} [VField E] [CommRing A] {c d : ℝ} {x y : τ → ℂ}

theorem map_ofMatrix {Λ B : Type} [Fintype Λ] [DecidableEq Λ] [CommRing B] (φ : τ → A →+ B) (l : Λ ↪ Site) (f) :
    Arakelov.Legs.map φ (.ofMatrix l f) = .ofMatrix l fun i => (f i).map (φ i) := Legs.mk_congr fun _ => (Rows.map_shift ..).trans (congrArg _ (by ext; rfl))


theorem exists_transpose {P : (τ → A) → Prop} [RingClosed P] (a : Action Eᵐᵒᵖ P) : ∃ b : Action E P,
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) {f}, Entries P f → b.op (.ofMatrix l f) = (a.op (.ofMatrix l (f · |>.transpose))).unop := by
  let t (f : ∀ i : τ, Rows (Site → Fin (τ.N i)) A) := Arakelov.Legs.mk fun i => Classical.epsilon fun g : Rows _ A => ∀ x y, g.row x y = (f i).row y x
  obtain ⟨T, eq⟩ : ∃ T : Arakelov.Legs τ A → Arakelov.Legs τ A, ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) f, T (.ofMatrix l f) = .ofMatrix l (f · |>.transpose) := by
    refine ⟨extend Arakelov.Legs.mk t 0, fun l f => (FactorsThrough.extend_apply (fun _ _ e => Arakelov.Legs.mk_eq.2 ((Arakelov.Legs.mk_eq.1 e).mono fun _ e => by rw [e])) _ _).trans (Arakelov.Legs.mk_congr fun i => ?_)⟩
    have k (x y) : (Rows.shift l (.ofMatrix (f i).transpose)).row x y = (Rows.shift l (.ofMatrix (f i))).row y x := by
      rw [Rows.shift, Rows.Lens.hom_apply, Rows.Lens.hom_apply]
      refine @if_congr _ _ _ (_) (_) _ _ _ _ (funext_iff.trans (.trans (forall_congr' fun s => ?_) funext_iff.symm)) rfl rfl
      obtain ⟨j, rfl⟩ | n := em (∃ j, l j = s) <;> simp [Rows.lens, l.injective.extend_apply, extend_apply', *, eq_comm (a := x _)]
    ext x y; exact (Classical.epsilon_spec (p := fun g : Rows _ A => ∀ x y, g.row x y = (Rows.shift l (.ofMatrix (f i))).row y x) ⟨_, k⟩ x y).trans (k x y).symm
  have two (m n : Arakelov.Legs.ring P) : a.op (T (m * n)) = a.op (T n) * a.op (T m) ∧ a.op (T (m + n)) = a.op (T m) + a.op (T n) := by
    obtain ⟨_, l, f, -, k⟩ := Arakelov.Legs.exists_legs (P := fun _ => P) fun b => (cond b m n).2
    have mem (b) := Arakelov.Legs.ofMatrix_mem (S := .univ) l (k b).1.transpose
    rw [← show _ = m.1 from (k true).2, ← show _ = n.1 from (k false).2, ← map_mul, ← map_add, eq, eq, eq, eq, ← a.op_mul (mem _) (mem _), ← a.op_add (mem _) (mem _), ← map_mul, ← map_add]
    simp [Pi.mul_def, Pi.add_def]
  refine ⟨RingHom.mk' ⟨⟨fun m : Arakelov.Legs.ring P => (a.op (T m)).unop, ?_⟩, by simp [two]⟩ fun m n => congrArg unop (two m n).2, fun l f h => (Action.op_eq _ (Arakelov.Legs.ofMatrix_mem l h)).trans congr((a.op $(eq l f)).unop)⟩
  simp [show T 1 = 1 by simpa [← Pi.one_def] using eq (Λ := Empty) .ofIsEmpty 1]

theorem atMost_moderate (h : AtMost c x) : Moderate x := ⟨⌈c + 1⌉₊, (h 1 one_pos).mono fun _ h => by grw [h, ← Nat.le_ceil]⟩
theorem atMost_of_le (h : ∀ᶠ i in τ.𝒰, ‖x i‖ ≤ Real.exp (c * τ.N i)) : AtMost c x := fun _ _ => h.mono fun _ h => h.trans (by gcongr; linarith)
theorem atMost_mul {e} (h : AtMost c x) (k : AtMost d y) (l : c + d ≤ e := by linarith) : AtMost e fun i => x i * y i := fun _ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h => (norm_mul_le_of_le h.1 h.2).trans (by rw [← Real.exp_add, ← add_mul]; gcongr Real.exp (?_ * _); linarith)

instance : SumClosed (AtMost (τ := τ) c) where
  congr h e ε p := (h ε p).mp (e.mono fun _ e => e ▸ id)
  neg := by simp [AtMost]
  long_sum {_ _ x} poly h ε p := by
    filter_upwards [poly.le_exp (half_pos p), eventually_forall (a := x) (p := fun i x => ‖x‖ ≤ Real.exp ((c + ε / 2) * τ.N i)) (h · · _ (half_pos p))] with i l h
    grw [norm_sum_le_of_le _ fun u _ => h u, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, l, ← Real.exp_add]; gcongr; linarith

theorem exists_atMost {m : Arakelov.Legs τ ℂ} (h : m ∈ sized Moderate) : ∃ c : ℕ, m ∈ sized (AtMost c) := by
  obtain ⟨_, l, f, -, k⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => Moderate) fun _ => h
  exact (Moderate.uniform (x := fun i (p : _ × _) => f () i p.1 p.2) fun _ m => (k ()).1 _ (by simpa using m)).imp fun c h =>
    (k ()).2 ▸ Arakelov.Legs.ofMatrix_mem l fun _ m => atMost_of_le ((h.and m).mono fun _ ⟨h, _, _, e⟩ => e ▸ h (_, _))

theorem exists_norm_le {A : Type} [NormedCommRing A] {S : Set A} (h : S.Finite) (one : ‖(1 : A)‖ ≤ 1 := by simp [ContinuousMap.norm_le]) : ∃ D : ℕ, ∀ x n, HasGeneratedWeightLeCost S x n → ‖x‖ ≤ n ^ D := by
  obtain ⟨D, ne, le⟩ := ((eventually_ne_atTop 0).and (h.eventually_all.2 fun x _ => (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop ‖x‖)).exists
  refine ⟨D, fun x n c => ?_⟩
  induction c with
  | mem m => exact le _ m
  | add _ _ a b => exact (norm_add_le_of_le a b).trans (by simpa using pow_add_pow_le (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_nonneg _) ne)
  | mul _ _ a b => simpa [mul_pow] using norm_mul_le_of_le a b
  | le _ l a => grw [a, l]
  | _ => simp [*]

theorem adm_linear {x : τ → Qbar} (h : Adm x) (φ : Qbar →+ Qbar) : Adm (φ <| x ·) := by
  obtain ⟨y, d, e⟩ := admissible_iff_adm.2 h
  obtain ⟨s, D, k, ne, int, eq⟩ := Good.exists_coords d
  refine admissible_iff_adm.1 ⟨_, (Digits.power (D : Qbar)⁻¹ (Short.refl.add (.const 1))).mul (Finset.sum_induction (s := .univ) _ (Digits τ.N) (fun _ _ => .add) (.const 0) fun l _ => ((int l).map (Int.castRingHom Qbar)).mul (.const (φ (y l)))), e.mono fun i e => ?_⟩
  have := congrArg φ (eq i)
  simp only [← Int.cast_pow, ← zsmul_eq_mul, map_sum, map_zsmul] at this
  simp only [zsmul_eq_mul, Int.cast_pow, Finset.univ_eq_attach] at this; simp [← this, ne, e]

theorem moderate_const (c : ℂ) : Moderate fun _ : τ => c :=
  ⟨1, ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp τ.tendsto_N)).eventually_ge_atTop ‖c‖).mono fun _ => by simp⟩

theorem moderate_adm {x : τ → Qbar} (ι : Qbar →+* ℂ) : Adm x → Moderate (ι <| x ·)
  | ⟨K, _, _, e, D, h⟩ => ⟨⌈D none⌉₊, h.mono fun i ⟨y, k, l⟩ => (congrArg (‖ι ·‖) k).ge.trans <| (NumberField.norm_embedding_le_house y (ι.comp e)).trans <|
    (le_total _ 1).elim (·.trans (Real.one_le_exp (by positivity))) fun h => (le_self_pow₀ h (Module.finrank_pos (R := ℚ) (M := K)).ne').trans ((l none).trans (by grw [← Nat.le_ceil]))⟩

theorem entries_of_mem {P : (τ → A) → Prop} [SumClosed P] {n} (l : Fin n ↪ Site) {f} (h : Arakelov.Legs.ofMatrix l f ∈ sized P) : Entries P f := fun x m => by
  obtain ⟨_, l', g, -, k⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => P) fun _ => h
  obtain z | z := τ.𝒰.em (0 = x ·)
  · exact SumClosed.congr SumClosed.zero z
  refine (k ()).1 x ?_
  filter_upwards [m, z, Arakelov.Legs.mk_eq.1 (k ()).2] with i ⟨p, q, m⟩ z e
  have : (Rows.shift l' (.ofMatrix (g () i))).row (extend l p 0) (extend l q 0) = x i := by
    refine (congr(($e).row _ _)).trans ((Rows.Lens.hom_apply ..).trans ((ite_eq_left (funext fun s => ?_)).trans (by simpa [Rows.lens, extend_comp l.injective])))
    obtain ⟨j, rfl⟩ | n := em (∃ j, l j = s) <;> simp [Rows.lens, l.injective.extend_apply, extend_apply', *]
  rw [Rows.shift, Rows.Lens.hom_apply] at this; split_ifs at this; exacts [⟨_, _, this⟩, (z this).elim]

theorem lies_of_near {α : Type} {P : α → Prop} {f : α → Eᵐᵒᵖ} {x S} (h : ∀ c : ℝ, ∃ n, P n ∧ c ≤ v (f n - x).unop) (k : ∀ n, P n → Lies S (f n).unop) : Lies S x.unop := by
  choose n p l using fun c : ℕ => h c
  exact (tendstoM_of_v (l := atTop) fun s => (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun c h => (EReal.coe_le_coe h).trans (l c)).lies (.of_forall fun c => k _ (p c))

def House (c : ℝ) (x : τ → Qbar) : Prop := Adm x ∧ ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ σ : Qbar →+* ℂ, ‖σ (x i)‖ ≤ Real.exp ((c + ε) * τ.N i)

theorem exists_gauss : ∃ (ι : Qbar →+* ℂ) (G : (τ → Qbar) → Prop) (_ : RingClosed G), (∀ {x}, G x → Adm x) ∧ (∀ x : τ → ℚ, Adm (x ·) → G (x ·)) ∧
    (∀ {x c}, G x → AtMost c (ι <| x ·) → House c x) ∧ ∀ {m S}, m ∈ sized Moderate S → ∀ c, ∃ n ∈ sized G S, Arakelov.Legs.mapRing (fun _ => ι) n - m ∈ sized (AtMost c) := by
  obtain ⟨⟨ι⟩, I, sq⟩ := And.intro (⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩ : Nonempty (Qbar →+* ℂ)) (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos)
  have sign (σ : Qbar →+* ℂ) : ∃ π : Qbar →+* ℂ, π I = .I ∧ ∀ x, ‖σ x‖ = ‖π x‖ := (sq_eq_sq_iff_eq_or_eq_neg (a := σ I) (b := .I)).1 (by simp [← map_pow, sq]) |>.elim
    (⟨σ, ·, fun _ => rfl⟩) fun e => ⟨(starRingEnd _).comp σ, by simp [e]⟩
  obtain ⟨ι, e, -⟩ := sign ι
  let K := ⨅ σ : {σ : Qbar →+* ℂ // σ I = .I}, σ.1.eqLocus ι
  have : RingClosed fun x : τ → _ => Adm x ∧ ∀ᶠ i in τ.𝒰, x i ∈ K := {
    congr h e := ⟨SumClosed.congr h.1 e, h.2.mp (e.mono fun _ e => e ▸ id)⟩, neg h := ⟨SumClosed.neg h.1, h.2.mono fun _ => neg_mem⟩, one := ⟨.const 1, by simp⟩
    mul h k := ⟨h.1.mul k.1, (h.2.and k.2).mono fun _ h => mul_mem h.1 h.2⟩
    long_sum {_ _ x} p h := ⟨SumClosed.long_sum p (h · · |>.1), (eventually_forall (a := x) (p := fun _ x => x ∈ K) (h · · |>.2)).mono fun _ h => sum_mem fun v _ => h v⟩ }
  refine ⟨ι, _, this, And.left, fun x h => ⟨h, by simp [K]⟩, fun h k => ⟨h.1, fun ε p => (h.2.and (k ε p)).mono fun i h σ => (sign σ).elim fun π e =>
      (e.2 _).trans_le ((congrArg _ (Subring.mem_iInf.1 h.1 ⟨π, e.1⟩)).trans_le h.2)⟩, fun h c => ?_⟩
  obtain ⟨_, l, f, inside, k⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => Moderate) fun _ => h
  obtain ⟨b, big⟩ := exists_nat_gt (Real.exp (-c))
  have pb := (Real.exp_pos _).trans big
  let r (i) (t : ℝ) : Qbar := ⌊t * b ^ τ.N i⌋ * (b : Qbar)⁻¹ ^ τ.N i
  have part {x} (h : Moderate x) (t : τ → ℝ) (l : ∀ i, |t i| ≤ ‖x i‖) : Adm (fun i => r i (t i)) ∧ AtMost c fun i => ι (r i (t i)) - t i := by
    have near (t : ℝ) : |⌊t⌋ - t| ≤ 1 := abs_le.2 ⟨by linarith [Int.lt_floor_add_one t], by linarith [Int.floor_le t]⟩
    obtain ⟨C, h⟩ := h
    refine ⟨.mul (.int (C := Real.log (Real.exp C * b + 1)) (h.mono fun i h => ?_)) (.pow _ ⟨1, by simp⟩), atMost_of_le (.of_forall fun i => ?_)⟩
    · rw [Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
      grw [← add_sub_cancel (t i * b ^ τ.N i) (Int.cast _), abs_add_le, near, abs_mul, l, h, ← pow_add_pow_le (by positivity) zero_le_one (τ.N_pos i).ne', mul_pow, ← Real.exp_nat_mul]; simp [mul_comm]
    rw [show ι _ - _ = ((⌊t i * b ^ τ.N i⌋ - t i * b ^ τ.N i) / b ^ τ.N i : ℝ) by rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]; simp [r, div_eq_mul_inv]]
    grw [Complex.norm_real, norm_div, Real.norm_eq_abs, near, norm_pow, Real.norm_natCast, ← big, ← Real.exp_nat_mul]; simp [Real.exp_neg, mul_comm]
  have both {x} (h : Moderate x) := And.intro (part h (x · |>.re) fun _ => Complex.abs_re_le_norm _) (part h (x · |>.im) fun _ => Complex.abs_im_le_norm _)
  have each {B : Type} [CommRing B] {P : (τ → B) → Prop} (φ : τ → ℂ → B) (h : ∀ x y, Moderate x → (∀ᶠ i in τ.𝒰, φ i (x i) = y i) → P y) : Entries P fun i => (f () i).map (φ i) := fun y m =>
    have ⟨x, e⟩ := Eventually.choice (r := fun i x => (∃ p q, f () i p q = x) ∧ φ i x = y i) (m.mono fun _ ⟨p, q, e⟩ => ⟨_, ⟨p, q, rfl⟩, e⟩)
    h x y ((k ()).1 x (e.mono fun _ => And.left)) (e.mono fun _ => And.right)
  refine ⟨_, Arakelov.Legs.ofMatrix_mem l (each (fun i x => r i x.re + r i x.im * I) fun x y h q =>
    ⟨SumClosed.congr (SumClosed.add (both h).1.1 ((both h).2.1.mul (.const I))) q, q.mono fun _ q => by simp +contextual [← q, K, r, e]⟩) inside, ?_⟩
  rw [← (k ()).2, Arakelov.Legs.mapRing_eq, map_ofMatrix, ← map_sub]
  exact Arakelov.Legs.ofMatrix_mem l (each (fun i x => ι (r i x.re + r i x.im * I) - x) fun x y h q => SumClosed.congr
    (SumClosed.add (both h).1.2 (atMost_mul (both h).2.2 (atMost_of_le (c := 0) (x := fun _ => .I) (by simp))))
      (q.mono fun i q => by rw [← q, map_add, map_mul ι _ I, e]; linear_combination -(x i).re_add_im))

theorem exists_complex [VComplete E] (a : Action Eᵐᵒᵖ (Adm (τ := τ))) (bound : ∀ {n} (l : Fin n ↪ Site) {f} {c : ℝ}, Entries (House (-c)) f → c ≤ v (a.op (.ofMatrix l f)).unop)
    (scalar : ∀ {m}, m ∈ sized Adm ∅ → Lies ∅ (a.op m).unop) : ∃ (ι : Qbar →+* ℂ) (b : Action Eᵐᵒᵖ (Moderate (τ := τ))), (∀ m ∈ sized Adm, b.op (.mapRing (fun _ => ι) m) = a.op m) ∧
      (∀ {m} {c : ℝ}, m ∈ sized (AtMost (-c)) → c ≤ v (b.op m).unop) ∧ ∀ {m S}, m ∈ sized Moderate S → ∀ c : ℝ, ∃ n ∈ sized Adm S, c ≤ v (a.op n - b.op m).unop := by
  obtain ⟨ι, G, _, adm, rat, house, dense⟩ := exists_gauss (τ := τ)
  let α := Arakelov.Legs.mapRing fun _ : τ => ι
  have small {n} {c : ℝ} (h : n ∈ sized G) (k : α n ∈ sized (AtMost (-c))) : c ≤ v (a.op n).unop := by
    obtain ⟨_, l, f, -, e⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => G) fun _ => h
    rw [← (e ()).2] at k ⊢; rw [Arakelov.Legs.mapRing_eq, map_ofMatrix] at k
    exact bound l fun x m => house ((e ()).1 x m) (entries_of_mem l k _ (m.mono fun _ ⟨p, q, e⟩ => ⟨p, q, congrArg ι e⟩))
  have weaken {m : Arakelov.Legs τ ℂ} {c d} (h : m ∈ sized (AtMost c)) (l : c ≤ d) : m ∈ sized (AtMost d) := Arakelov.Legs.sized_imp h fun h ε p => (h ε p).mono fun _ h => h.trans (by gcongr)
  have up {n S} (h : n ∈ sized G S) := Arakelov.Legs.sized_imp h adm
  have sub {m n} (h : m ∈ sized G) (k : n ∈ sized G) : a.op (m - n) = a.op m - a.op n := by rw [eq_sub_iff_add_eq, ← a.op_add (up (sub_mem h k)) (up k), sub_add_cancel]
  let Near (m) (x : Eᵐᵒᵖ) := ∀ c : ℕ, ∃ n ∈ sized G, α n - m ∈ sized (AtMost (-c)) ∧ (c : ℝ) ≤ v (a.op n - x).unop
  have close {m x n} {c : ℝ} (h : Near m x) (g : n ∈ sized G) (k : α n - m ∈ sized (AtMost (-c))) : c ≤ v (a.op n - x).unop := by
    obtain ⟨n', g', k', l⟩ := h ⌈c⌉₊
    simpa [sub g g'] using le_v_add (small (c := c) (sub_mem g g') (by simpa using sub_mem k (weaken k' (neg_le_neg (Nat.le_ceil c))))) ((EReal.coe_le_coe (Nat.le_ceil c)).trans l)
  have ex (m : Arakelov.Legs.ring (Moderate (τ := τ))) : ∃ x, Near m x := by
    choose n g k using fun c : ℕ => dense m.2 (-c)
    have l {c : ℝ} {p q : ℕ} (x : c ≤ p) (y : c ≤ q) : c ≤ v ((a.op (n p)).unop - (a.op (n q)).unop) := by
      simpa [sub (g p) (g q)] using small (c := c) (sub_mem (g p) (g q)) (by simpa using sub_mem (weaken (k p) (neg_le_neg x)) (weaken (k q) (neg_le_neg y)))
    have big (c : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
    obtain ⟨x, t⟩ := VComplete.out (fun p => (a.op (n p)).unop) (tendstoM_of_v fun s => ((big s).prod_mk (big s)).filter_mono prod_atTop_atTop_eq.ge |>.mono fun _ h => by simpa using l h.1 h.2)
    exact ⟨op x, fun c => ⟨_, g c, k c, (tendstoM_const.sub t).le_v ((big c).mono fun _ => l le_rfl)⟩⟩
  choose φ near using ex
  have eq {m : Arakelov.Legs.ring _} {x} (h : Near m.1 x) : φ m = x := unop_injective <| sub_eq_zero.1 <| eq_zero_of_rks fun s => by
    obtain ⟨c, l⟩ := exists_nat_gt s
    obtain ⟨n, g, k, le⟩ := h c
    exact rks_eq_zero_of_le (by simpa using le_v_sub le (close (near m) g k)) l
  have self {n} (g : n ∈ sized G) : Near (α n) (a.op n) := fun _ => ⟨n, g, by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : Action Eᵐᵒᵖ (Moderate (τ := τ)), ∀ {m} h, b.op m = φ ⟨m, h⟩ := by
    refine ⟨RingHom.mk' ⟨⟨φ, eq (by simpa using self (Arakelov.Legs.ring G).one_mem)⟩, fun m m' => eq fun c => ?_⟩ fun m m' => eq fun c => ?_, Action.op_eq _⟩; swap
    · obtain ⟨⟨n, g, k, l⟩, n', g', k', l'⟩ := And.intro (near m c) (near m' c)
      exact ⟨_, add_mem g g', by simpa [add_sub_add_comm] using add_mem k k', by simpa [a.op_add (up g) (up g'), add_sub_add_comm] using le_v_add l l'⟩
    obtain ⟨⟨C, x⟩, D, y⟩ := And.intro (exists_atMost m.2) (exists_atMost m'.2)
    obtain ⟨⟨n, g, k, l⟩, n', g', k', l'⟩ := And.intro (near m (c + D)) (near m' (c + C))
    replace y : α n' ∈ sized (AtMost D) := by simpa using add_mem (weaken k' (neg_le_iff_add_nonneg.2 (by positivity))) y
    have p := small (c := -D) g' (by rwa [neg_neg]); have q := close (c := -C) (near m) (zero_mem _) (by simpa)
    refine ⟨_, (Arakelov.Legs.ring G).mul_mem g g', ?_, ?_⟩
    · simpa [sub_mul, mul_sub] using (sized (AtMost (-c))).add_mem (Arakelov.Legs.mul_mem k y (atMost_mul · · (by simp))) (Arakelov.Legs.mul_mem x k' (atMost_mul · · (by simp)))
    have times {x y : E} {s t : ℝ} (h : s ≤ v x) (k : t ≤ v y) (e : s + t = c) : (c : ℝ) ≤ v (x * y) := e ▸ (add_le_add h k).trans (VField.isValuation.mul ..)
    convert le_v_sub (times p l (by simp)) (times l' q (by simp)) using 2
    simp [a.op_mul (up g) (up g'), sub_mul, mul_sub]
  have same {n} (g : n ∈ sized G) : b.op (α n) = a.op n := (hb (Arakelov.Legs.map_mem g _ fun h => moderate_adm ι (adm h))).trans (eq (self g))
  have num (c : ℂ) : Arakelov.Legs.const (τ := τ) (fun _ => c) ∈ sized Moderate ∅ := Arakelov.Legs.const_mem (moderate_const c)
  have approx {m S} (h : m ∈ sized Moderate S) (c : ℝ) : ∃ n ∈ sized Adm S, c ≤ v (a.op n - b.op m).unop :=
    (dense h (-c)).imp fun _ k => ⟨up k.1, hb (Arakelov.Legs.sized_mono h) ▸ close (near _) (Arakelov.Legs.sized_mono k.1) k.2⟩
  let C : ℂ →+* Scalar E := (((RingEquiv.opOp E).symm.toRingHom.comp (b.hom.comp ((Arakelov.Legs.const.comp (Pi.constRingHom τ ℂ)).codRestrict _ fun c => Arakelov.Legs.sized_mono (num c))).op).comp
    (RingEquiv.toOpposite ℂ).toRingHom).codRestrict (lying E ∅) fun c => (b.op_eq _ ▸ lies_of_near (approx (num c)) @scalar : Lies ∅ (b.hom _).unop)
  let Q : Qbar →+* Scalar E := (((RingEquiv.opOp E).symm.toRingHom.comp (a.hom.comp ((Arakelov.Legs.const.comp (Pi.constRingHom τ Qbar)).codRestrict _ fun c => Arakelov.Legs.const_mem (.const c))).op).comp
    (RingEquiv.toOpposite Qbar).toRingHom).codRestrict (lying E ∅) fun c => (a.op_eq _ ▸ scalar (Arakelov.Legs.const_mem (.const c)) : Lies ∅ (a.hom _).unop)
  have root (c) : Q c ∈ C.fieldRange := by
    let := C.toAlgebra
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq (algebraMap ℚ ℂ) Q (Subsingleton.elim ..)).mem_range_algebraMap_of_minpoly_splits (K := ℂ) (IsAlgClosed.splits _)
  let j := C.rangeRestrictFieldEquiv.symm.toRingHom.comp (Q.codRestrict _ root)
  have const (c) : b.op (.const fun _ => j c) = a.op (.const fun _ => c) := (b.op_eq _).trans (.trans (unop_injective congr(($(C.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, root c⟩)).1.1)) (a.op_eq _).symm)
  clear_value j
  refine ⟨j, b, fun m h => ?_, fun h => by simpa [hb (Arakelov.Legs.sized_imp h atMost_moderate)] using close (near ⟨_, Arakelov.Legs.sized_imp h atMost_moderate⟩) (zero_mem _) (by simpa using h), approx⟩
  obtain ⟨_, l, f, -, e⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => Adm) fun _ => h
  obtain ⟨K, _, _, i, g, -, k⟩ := RankTwoForms.Planes.Entries.exists_admissible (e ()).1
  let B := Module.finBasis ℚ K
  obtain ⟨p, inv⟩ := i.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i.injective)
  let π (t) := (Rat.castHom Qbar).toAddMonoidHom.comp (B.coord t ∘ₗ p).toAddMonoidHom
  have part (t) : m.map (fun _ => π t) ∈ sized G := Arakelov.Legs.map_mem h _ fun h => rat _ (adm_linear h (π t))
  have fixed (t) : Arakelov.Legs.mapRing (fun _ => j) (m.map fun _ => π t) = α (m.map fun _ => π t) := by simp [α, ← (e ()).2, Arakelov.Legs.mapRing_eq, map_ofMatrix, π, comp_def]
  have mod (t) : α _ ∈ _ := Arakelov.Legs.map_mem (P' := Moderate) (part t) (fun _ => ι.toAddMonoidHom) fun h => moderate_adm ι (adm h)
  rw [show m = ∑ t, .const (fun _ => i (B t)) * m.map fun _ => π t by
    simp only [← (e ()).2, map_ofMatrix, ← Arakelov.Legs.ofMatrix_smul, ← map_sum]
    exact (Arakelov.Legs.ofMatrix_eq l).2 (k.mono fun n k => Matrix.ext fun x y => by
      simpa [Matrix.sum_apply, k, π, show ∀ x, p (i x) = x from DFunLike.congr_fun inv, Rat.smul_def, mul_comm] using congrArg i (B.sum_repr (g n x y)).symm),
    a.op_sum fun t _ => (Arakelov.Legs.ring Adm).mul_mem (Arakelov.Legs.const_mem (.const _)) (up (part t))]
  simp only [map_sum, map_mul, fixed, Arakelov.Legs.mapRing_const]
  rw [b.op_sum fun t _ => (Arakelov.Legs.ring _).mul_mem (Arakelov.Legs.sized_mono (num _)) (mod t)]
  exact Finset.sum_congr rfl fun t _ => (b.op_mul (Arakelov.Legs.sized_mono (num _)) (mod t)).trans (.trans congr($(const _) * $(same (part t))) (a.op_mul (Arakelov.Legs.const_mem (.const _)) (up (part t))).symm)

end Arakelov.Arch
