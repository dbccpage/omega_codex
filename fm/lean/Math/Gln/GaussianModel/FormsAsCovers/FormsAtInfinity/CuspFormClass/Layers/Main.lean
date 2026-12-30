import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.DeepKernels
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Defs

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)
open Filter Cox
open Near (ThickOn thickSheaves thickObject mass_thickObject exists_thickObject)

def Grows (f : ℝ → ℝ) : Prop := ∃ e : ℕ, ∀ x : ℝ, 2 ≤ x → |f x| ≤ x ^ e

theorem Grows.const (c : ℝ) : Grows fun _ => c := (pow_unbounded_of_one_lt |c| one_lt_two).imp fun _ l _ h => l.le.trans (by gcongr)

theorem Grows.mul {f g : ℝ → ℝ} : Grows f → Grows g → Grows fun x => f x * g x :=
  fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun x h => by grw [abs_mul, pow_add, p x h, q x h]⟩

theorem Grows.add {f g : ℝ → ℝ} : Grows f → Grows g → Grows fun x => f x + g x := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b + 1, fun x h => by
  have one : 1 ≤ x := by linarith
  grw [abs_add_le, pow_succ, p x h, q x h]
  nlinarith [pow_le_pow_right₀ one (a.le_add_right b), pow_le_pow_right₀ one (b.le_add_left a), one_le_pow₀ (n := a + b) one]⟩

theorem Grows.pow {f : ℝ → ℝ} {n : ℕ} : Grows f → Grows fun x => f x ^ n := fun ⟨a, p⟩ => ⟨a * n, fun x h => by grw [abs_pow, pow_mul, p x h]⟩

theorem Grows.ceil : Grows fun x => ⌈x⌉₊ := ⟨2, fun x h => by rw [Nat.abs_cast]; nlinarith [Nat.ceil_lt_add_one (zero_le_two.trans h)]⟩

theorem Grows.eventually {f : ℝ → ℝ} (h : Grows f) : ∀ᶠ L : ℝ in atTop, ∀ x, 2 ≤ x → f x ≤ x ^ ⌈L⌉₊ :=
  (tendsto_nat_ceil_atTop.eventually_ge_atTop h.choose).mono fun _ l x two => (le_of_abs_le (h.choose_spec x two)).trans (pow_le_pow_right₀ (by linarith) l)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {P : Type} {K : Cox 𝔸 P} {σ : Stability (𝔸.Mod R)} {Q : 𝔸.Mod R → Prop}
  {κ a c m : ℝ} {X : 𝔸.Mod R} {g v y w γ : G} {V z : P → ℝ}

omit [Module ℝ G] in
theorem Adds.pieces {ψ} {Q' : 𝔸.Mod R → Prop} (add : Adds Q ψ) (kept : Kept σ Q) (h : Pieces (‖·‖) (fun N => Q N ∧ Q' N) c X) (pa : 0 ≤ a)
    (le : ∀ N, Q N → Q' N → |ψ N| ≤ a * ‖N‖) : Q X ∧ |ψ X| ≤ a * c := by
  induction h with
  | zero z l => exact ⟨kept.zero z, by rw [add.zero kept z, abs_zero]; positivity⟩
  | of q l => exact ⟨q.1, by grw [le _ q.1 q.2, l]⟩
  | ext t _ _ l x y => exact ⟨kept.ext₂ t x.1 y.1, by grw [add t x.1 y.1, abs_add_le, x.2, y.2, ← mul_add, l]⟩

theorem exists_concave (h : -V ∈ K.nef.map K.ord ∧ -V ⊔ 0 ∈ K.nef.map K.ord) : ∃ g, K.ord g = V ⊔ 0 ∧ Concave K.toAmple (K.form g) := by
  obtain ⟨⟨a, ha, ea : K.ord a = _⟩, k, hk, ek : K.ord k = _⟩ := h
  obtain ⟨n, pn, s⟩ := K.exists_small k
  have e : K.ord (k - a) = V ⊔ 0 := by rw [map_sub, ea, ek]; ext p; dsimp; grind
  refine ⟨_, e, K.form ((n : ℝ)⁻¹ • k), n, K.noZero ?_, K.nef.smul_mem (by positivity) hk, s, ?_⟩
  · rw [map_smul, e, ek]; ext p; dsimp
    obtain l | l := le_total (V p) 0
    · rw [max_eq_right l]; exact min_eq_right (by positivity)
    · simp [l]
  · rwa [form_g, form_g, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), sub_sub_cancel]

theorem form_dvd (p : 0 ≤ K.ord g) (l : K.ord g ≤ K.ord v) : K.form g ∣ K.form v := ⟨_, (K.form_sub p l).symm⟩

def steps (ρ : ℕ) : ℕ := 24 * (2 * (8 * ρ * 12) + 1) + 1

theorem Usual.periodic (U : Usual K.toAmple σ κ) (kept : Kept σ Q) {ρ : ℕ} (pos : 0 < ρ) (py : 0 ≤ K.ord y) (pw : 0 ≤ K.ord w) (e : y + w = v)
    (sy : Small K.toAmple (2 * ρ) y) (sv : Small K.toAmple 48⁻¹ v) : Sieves K.toAmple σ Q ((K.form v ^ 2) ^ 6) (K.form y) (K.form w) (steps ρ) := by
  have p {g} (h : 0 ≤ K.ord g) : 0 ≤ K.ord (((8 * ρ : ℕ) : ℝ)⁻¹ • g) := by rw [map_smul]; exact smul_nonneg (by positivity) h
  have d {g} (h : 0 ≤ K.ord g) := form_dvd (v := g) (p h) (by rw [map_smul]; exact smul_le_of_le_one_left h (Nat.cast_inv_le_one _))
  have := U.sieves (n := 8 * ρ * 12) kept (d py) (d pw) ((sy.smul (abs_of_nonneg (by positivity)).le).mono (le_of_eq (by push_cast; field_simp; norm_num))) fun j l => by
    rw [form_g, form_g, ← smul_add, e]
    exact (sv.smul (abs_of_nonneg (by positivity)).le).nsmul j (by grw [l]; apply le_of_eq; push_cast; field_simp; norm_num)
  rwa [← K.form_add (p py) (p pw), ← smul_add, pow_mul, ← K.form_smul (p (by rw [map_add]; exact add_nonneg py pw)), smul_inv_smul₀ (by positivity), e, pow_mul _ 2 6] at this

variable [NeZero r] [Algebra ℚ R] {n₀ : ℕ} {reg : RegularFrom 𝔸 n₀}

theorem small_of_dom (h : (thickSheaves R K reg γ).Dom a (K.ord g)) : Small K.toAmple a g := by
  have h : a • K.ord 𝔸.h + K.ord g ∈ K.nef.map K.ord ∧ a • K.ord 𝔸.h - K.ord g ∈ K.nef.map K.ord := h
  exact ⟨by simpa using K.deg_mem h.1, by simpa using K.deg_mem h.2⟩

theorem exists_ord (h : (thickSheaves R K reg γ).Dom a V) : ∃ g, K.ord g = V := (K.mem_div (R := R) (C := 0)).1 h.div

theorem liesOn_iff (e : K.ord g = V ⊔ 0) (x : ThickOn K γ X) : (thickSheaves R K reg γ).LiesOn V (thickObject reg x) ↔ Nil (K.form g) X.obj := by
  rw [← Sheaves.liesOn_sup_zero, ← e]; exact K.liesOn_ord (C := 0) (e ▸ le_sup_right)

theorem liesOn_of_nil (p : 0 ≤ K.ord g) (l : K.ord g ≤ V) (x : ThickOn K γ X) (n : Nil (K.form g) X.obj) : (thickSheaves R K reg γ).LiesOn V (thickObject reg x) :=
  ((liesOn_iff (sup_of_le_left p).symm x).2 n).mono fun _ _ => l _

theorem thickSheaves_kills_thickObject {n : ℕ} (p : 0 ≤ K.ord g) (l : n ≤ a) (x : ThickOn K γ X) (d : IsKilledByForm (K.form g ^ n) X) : (thickSheaves R K reg γ).Kills (a • K.ord g) (thickObject reg x) :=
  K.killed_ob_iff.2 ⟨(n : ℝ) • g, by rw [map_smul]; exact smul_nonneg (by simp) p, by rw [map_smul]; exact le_sup_of_le_left (smul_le_smul_of_nonneg_right l p), K.form_smul p n ▸ d⟩

theorem twist_thickObject (x : ThickOn K γ X) : (thickSheaves R K reg γ).twist (K.ord g) (thickObject reg x) = thickObject reg (x.twist K.toAmple g) :=
  Subtype.ext ((congrArg (IsomorphismClass.twist · (ob X)) (K.deg_ord g)).trans twist_isoClass)

theorem Usual.exists_adds (U : Usual K.toAmple σ κ) {ψ} (add : (thickSheaves R K reg γ).Additive (fun _ => True) ψ) (Q : 𝔸.Mod R → Prop) :
    ∃ s, Adds (fun N => ThickOn K γ N ∧ Q N) s ∧ ∀ {M} (h : ThickOn K γ M), ψ (thickObject reg h) = s M :=
  (Near.exists_addsOn U.mild (zero_le_one.trans U.one_le) U.comp add).imp fun _ => And.imp_left fun on _ _ _ t x y => on.add t x.1 (on.ext₂ t x.1 y.1) y.1

def turnCostConst (r : ℕ) (κ x : ℝ) : ℝ := κ * (2 * (x + 1)) ^ twistCostConstant r * κ

omit [NeZero r] [Algebra ℚ R] in
theorem Usual.mass_tw (U : Usual K.toAmple σ κ) {x : ℕ} (s : Small K.toAmple (x + 1) g) (N : 𝔸.Mod R) : σ.mass ((tw g).obj N) ≤ turnCostConst r κ x * σ.mass N := by
  have := U.one_le
  grw [(U.comp _).1, norm_tw_le K.toAmple (n := x + 1) (by simp) (by convert s.1 using 2; module) (by convert s.2 using 2; module) (.refl _), (U.comp N).2, turnCostConst]
  apply le_of_eq; push_cast; ring

theorem Flat.layer {D} {n ρ : ℕ} {L m' c' d : ℝ} (U : Usual K.toAmple σ κ) (concave : Concave K.toAmple (K.form g))
    (h : Flat K σ (fun N => ThickOn K γ N ∧ Nil (K.form g) N.obj) (K.form y) (K.form w) n (turnCostConst r κ (60 * n * ρ : ℕ)) v D m c X)
    (pρ : 0 < ρ) (py : 0 ≤ K.ord y) (ly : K.ord y ≤ z) (sy : Small K.toAmple (2 * ρ) y) (sw : Small K.toAmple (2 * ρ) w) (whole : Share K v v)
    (deep : ∀ {N} (x : ThickOn K γ N), Nil (K.form g) N.obj → Nil (K.form w) N.obj → (thickSheaves R K reg γ).LiesOn V (thickObject reg x))
    (big : 12 ≤ L) (lm : κ * m ≤ m') (lc : κ * c ≤ c') (ld : largeCostCutConst r n₀ (60 * n * ρ : ℕ) * κ * (turnCostConst r κ (60 * n * ρ : ℕ) * m) ≤ d) :
    Layer (thickSheaves R K reg γ) L z V (K.ord v) (fun u => thickObject reg (h.mem (K.deg u)).1) m' c' d := by
  have one := U.one_le
  have : (1 : ℝ) ≤ ρ := mod_cast pρ
  have kept := concave.kept U.mild (U.kept (ξ := fun δ => K.form (δ • γ)) fun _ => rfl)
  have share {u} (p : 0 ≤ u) (l : u ≤ K.ord v) (s : (thickSheaves R K reg γ).Dom L⁻¹ u) : ∃ g, K.ord g = u ∧ Share K v g := by
    obtain ⟨g, rfl⟩ := exists_ord s
    exact ⟨g, rfl, p, l, (small_of_dom s).mono (by gcongr)⟩
  have good {p q Q b δ ψ} (sp : Share K v p) (sq : Share K v q) (f : HasNormsOnClassAndDivisor (thickSheaves R K reg γ) z Q b δ ψ)
      (inc : ∀ N, (thickSheaves R K reg γ).LiesOn V N → (thickSheaves R K reg γ).Kills (L • K.ord p) N → (thickSheaves R K reg γ).Kills (L • K.ord q) N → Q N) :
      ∃ s, (∀ {M} (h : ThickOn K γ M), ψ (thickObject reg h) = s M) ∧ Good K σ (fun N => ThickOn K γ N ∧ Nil (K.form g) N.obj) (K.form y) (K.form w) n
        (turnCostConst r κ (60 * n * ρ : ℕ)) p q s (b * κ) (δ * (largeCostCutConst r n₀ (60 * n * ρ : ℕ) * κ)) := by
    obtain ⟨s, add, e⟩ := U.exists_adds f.additive fun N => Nil (K.form g) N.obj
    obtain ⟨pb, pδ⟩ := f.nonneg
    have : 0 ≤ largeCostCutConst r n₀ (60 * n * ρ : ℕ) := by unfold largeCostCutConst; positivity
    have mem {N : 𝔸.Mod R} (x : ThickOn K γ N ∧ Nil (K.form g) N.obj) (dp : IsKilledByForm ((K.form p ^ 2) ^ 6) N) (dq : IsKilledByForm ((K.form q ^ 2) ^ 6) N) (dw : Nil (K.form w ^ 2) N.obj) :=
      inc _ (deep x.1 x.2 (nil_of_pow dw)) (thickSheaves_kills_thickObject (n := 2 * 6) sp.nonneg (mod_cast big) _ (pow_mul (K.form p) .. ▸ dp))
        (thickSheaves_kills_thickObject (n := 2 * 6) sq.nonneg (mod_cast big) _ (pow_mul (K.form q) .. ▸ dq))
    refine ⟨s, e, ⟨add, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (by norm_cast; omega))) one, by positivity,
      fun j l => U.mass_tw ((sy.pow (p := K.form y) 2 le_rfl).nsmul j (by norm_cast; nlinarith)).neg, fun x dy dz => ?_⟩, by positivity,
      fun N x ⟨dp, dq, dw⟩ => by grw [← e x.1, f.le (mem x dp dq (nil_of_kills dw)), mass_thickObject, (U.comp N).2, mul_assoc]⟩
    have small : ∀ t ∈ [K.form y ^ 2, (K.form p ^ 2) ^ 6, (K.form q ^ 2) ^ 6, K.form w ^ 2], Small K.toAmple (4 * ρ) t.g := by
      simp only [List.forall_mem_cons]
      exact ⟨sy.pow (p := K.form y) 2 (by push_cast; linarith), (sp.small.pow (p := K.form p) 2 le_rfl).pow 6 (by push_cast; linarith),
        (sq.small.pow (p := K.form q) 2 le_rfl).pow 6 (by push_cast; linarith), sw.pow (p := K.form w) 2 (by push_cast; linarith), nofun⟩
    refine (add.pieces kept (large (ξ := fun δ => K.form (δ • γ)) (n := 60 * n * ρ) (k := 3 * (5 * n)) (p := (K.form p ^ 2) ^ 6) (q := (K.form q ^ 2) ^ 6)
      (Z := {t | t ∈ [K.form y ^ 2, (K.form p ^ 2) ^ 6, (K.form q ^ 2) ^ 6, K.form w ^ 2]}) reg (fun _ => rfl) concave x
      (fun t i => ⟨(List.mem_cons.1 i).elim (· ▸ dy) (dz t), fun j l => (small t i).nsmul j (by norm_cast; nlinarith)⟩) (by simp) (by simp)) pδ
        fun N x ⟨dp, dq, d⟩ => ?_).2.trans (by grw [(U.comp _).2]; apply le_of_eq; ring)
    rw [← e x.1, ← mass_thickObject (reg := reg) x.1]
    exact f.infinity (mem x dp dq (nil_iff.2 ⟨_, d _ (by simp)⟩)) (liesOn_of_nil py ly _ (nil_of_pow (n := 2) (nil_iff.2 ⟨_, d _ (by simp)⟩)))
  refine ⟨fun p l s => ?_, fun pu pw sum du dw f => ?_, fun pu pw sum du dw f => ?_⟩
  · obtain ⟨u, rfl, su⟩ := share p l s
    obtain ⟨du, dw, l⟩ := h.piece su
    rw [deg_ord]
    exact ⟨deep _ (h.mem u).2 (nil_of_kills dw), thickSheaves_kills_thickObject (n := 12) p big _ (du.pow _), by grw [mass_thickObject, (U.comp _).2, l, lm]⟩
  · obtain ⟨p, rfl, sp⟩ := share pu (sum ▸ le_add_of_nonneg_right pw) du
    obtain ⟨q, rfl, sq⟩ := share pw (sum ▸ le_add_of_nonneg_left pu) dw
    obtain ⟨s, e, g⟩ := good whole whole f fun _ l _ _ => l
    obtain ⟨pb, pδ⟩ := f.nonneg
    grw [twist_thickObject, e, e, e, deg_ord, deg_ord, deg_ord, h.split sp sq (K.injective (by rwa [map_add])) g, ← lc, ← ld]; apply le_of_eq; ring
  · obtain ⟨p, rfl, sp⟩ := share pu ((le_add_of_nonneg_right pw).trans sum) du
    obtain ⟨q, rfl, sq⟩ := share pw ((le_add_of_nonneg_left pu).trans sum) dw
    obtain ⟨s, e, g⟩ := good sp sq f fun _ l p q => ⟨l, p, q⟩
    obtain ⟨pb, pδ⟩ := f.nonneg
    grw [twist_thickObject, twist_thickObject, e, e, e, e, deg_ord, deg_ord, h.swap sp sq (by rwa [map_add]) g, ← lc, ← ld]; apply le_of_eq; ring

theorem _root_.FormsAsCovers.Infinity.True.exists_layered (r n₀ : ℕ) [NeZero r] : ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧ ∀ᶠ L in atTop, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B]
    [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀)
    (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G), Layered (thickSheaves R K reg γ) L C := by
  obtain ⟨κ, one, usual⟩ := exists_usual r n₀
  have pΛ := (cost_liftKernel_liftSwap_layer_consts_pos (one_pos.trans_le one)).2.2
  choose j layers big using fun n : ℕ => ((eventually_layers r n₀ (zero_le_one.trans one) (ε := (κ * layerCostConst κ * κ * (n + 1))⁻¹) (by positivity)).and (eventually_ge_atTop 48)).exists
  have grows : Grows fun x => largeCostCutConst r n₀ (60 * steps ⌈x⌉₊ * ⌈x⌉₊ : ℕ) * κ * (turnCostConst r κ (60 * steps ⌈x⌉₊ * ⌈x⌉₊ : ℕ) * (layerCostConst κ * (4 * κ))) := by
    unfold largeCostCutConst turnCostConst steps; push_cast
    repeat' with_reducible first | exact .const _ | exact .ceil | apply Grows.mul | apply Grows.add | apply Grows.pow
  have lj n : (j n : ℝ) ≤ j n + κ ^ 3 * layerCostConst κ * j n := le_add_of_nonneg_right (by positivity)
  replace big n : (48 : ℝ) ≤ j n := mod_cast big n
  refine ⟨fun n => j n + κ ^ 3 * layerCostConst κ * j n, fun n => by linarith [lj n, big n], ?_⟩
  filter_upwards [grows.eventually, eventually_ge_atTop 12, eventually_ge_atTop ((2 * 1) ^ const r n₀), eventually_ge_atTop (κ * (layerCostConst κ * (4 * κ)))]
    with L power l₁ l₂ l₃ G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P K reg R _ _ _ γ
  refine ⟨fun {A M} n n' on => ?_, fun {z A E M x} n _ pz le two nef dv _ dw on => ?_⟩
  all_goals obtain ⟨M, h, rfl⟩ := exists_thickObject M
  · have z := (mass_thickObject (K := K) (γ := γ) (reg := reg) (isTriClass_thick.zero (isZero_zero (𝔸.Mod R)))).trans (FinPart.isNorm.zero (isZero_zero _))
    exact .ext ((Sheaves.ext_zero _ z).2 rfl) ((Thickness.subtheory R K reg γ).built (Q' := fun N => Near.Inherits (K.sheaves reg R) (ob M) N ∧ K.Killed A N)
      (Objects.Built.mono (T := K.sheaves reg R) (Thickness.thick_layers reg (fun _ => rfl) h K n n' on)
        fun N q => ⟨q.1, isoClass_out N ▸ Near.inherits K reg ⟨avoids_one _, q.2.2⟩, q.2.1⟩)).2 (.zero z le_rfl)
      (by rw [mass_thickObject, add_zero]; exact mul_le_mul_of_nonneg_right l₂ (by simp))
  obtain ⟨σ, U⟩ := usual K.toAmple reg R
  obtain ⟨v, ev, cv⟩ := exists_concave (K := K) (nef 0 A (by simp))
  obtain ⟨g, eg, cg⟩ := exists_concave (K := K) (nef 0 E (by simp [le]))
  obtain ⟨w, ew, -⟩ := exists_concave (K := K) (nef 1 (A - z) (by simp))
  obtain ⟨t, et, -⟩ := exists_concave (K := K) (nef 1 (E ⊓ (A - z)) (by simp))
  have pM := FinPart.norm_nonneg M; have bj := big n; have lx := Nat.le_ceil x
  have pρ : 0 < ⌈x⌉₊ := by positivity
  have sv : Small K.toAmple (j n : ℝ)⁻¹ v := (small_of_dom (ev ▸ dv)).mono (inv_anti₀ (by linarith) (lj n))
  have sv' : Small K.toAmple 48⁻¹ v := sv.mono (by gcongr)
  have sw : Small K.toAmple x w := small_of_dom (R := R) (reg := reg) (γ := γ) (by simpa only [ew, Nat.cast_one, one_smul] using dw 1 (by simp))
  have sy : Small K.toAmple (2 * ⌈x⌉₊) (v - w) := sv'.sub sw (by linarith)
  have py : 0 ≤ K.ord (v - w) := fun p => by have := pz p; rw [map_sub, ev, ew]; dsimp at this ⊢; grind only [= max_def]
  have ly : K.ord (v - w) ≤ z := fun p => by have := pz p; rw [map_sub, ev, ew]; dsimp at this ⊢; grind only [= max_def]
  have whole : Share K v v := ⟨ev ▸ le_sup_right, le_rfl, sv'.mono⟩
  have kept := cg.kept U.mild (U.kept (ξ := fun δ => K.form (δ • γ)) fun _ => rfl)
  obtain ⟨D, flat⟩ := layers n reg U kept (isSum_flat (T := turnCostConst r κ (60 * steps ⌈x⌉₊ * ⌈x⌉₊ : ℕ)) kept pΛ.le) sv cv
    (fun X q => nil_of_dvd q.2 (form_dvd (eg ▸ le_sup_right) (by rw [eg, ev]; gcongr)))
    (fun _ _ _ => U.flat kept (U.periodic kept pρ py (ew ▸ le_sup_right) (sub_add_cancel ..) sy sv') whole) M ⟨h, (liesOn_iff eg h).1 on⟩
  have mass : κ * (layerCostConst κ * (4 * σ.mass M)) ≤ L * ‖M‖ := by grw [(U.comp M).1, ← l₃]; apply le_of_eq; ring
  rw [← ev, mass_thickObject]
  refine ⟨_, flat.layer U cg pρ py ly sy (sw.mono (by linarith)) whole (fun x p q => ?_) l₁ mass ?_ ?_, fun φ a f => ?_⟩
  · have div {g V} (e : K.ord g = V) : V ∈ (thickSheaves R K reg γ).Div := (K.mem_div (R := R) (C := 0)).2 ⟨g, e⟩
    rw [← liesOn_iff (reg := reg) eg x, ← Sheaves.liesOn_sup_zero] at p
    rw [← liesOn_iff (reg := reg) ew x, ← Sheaves.liesOn_sup_zero] at q
    rw [← Sheaves.liesOn_sup_zero, sup_inf_right]
    exact p.inf q ⟨div eg, le_sup_right⟩ ⟨div ew, le_sup_right⟩ (div (et.trans (sup_inf_right ..)))
  · have cone : σ.mass (res (K.form v) M) ≤ κ * (κ * (thickSheaves R K reg γ).mass ((thickSheaves R K reg γ).cone (K.ord v) (thickObject reg h))) := by
      change _ ≤ κ * (κ * ((ob M).cone (K.form (K.deg _))).mass)
      grw [deg_ord, cone_isoClass, twist_isoClass, mass_isoClass, ← (U.comp _).1, ← (U.gentle sv'.mono).mass]
      exact (σ.mass_iso (twAdd _ rfl ≪≫ twZero _ (neg_add_cancel v))).ge
    have := (thickSheaves R K reg γ).mass_nonneg ((thickSheaves R K reg γ).cone (K.ord v) (thickObject reg h))
    grw [cone, (U.comp M).1, ← le_add_of_nonneg_left (b := (j n : ℝ)) (a := κ ^ 3 * layerCostConst κ * j n) (by simp)]
    apply le_of_eq; field_simp
  · have : 0 ≤ largeCostCutConst r n₀ (60 * steps ⌈x⌉₊ * ⌈x⌉₊ : ℕ) := by unfold largeCostCutConst; positivity
    have : 0 ≤ turnCostConst r κ (60 * steps ⌈x⌉₊ * ⌈x⌉₊ : ℕ) := by unfold turnCostConst; positivity
    grw [(U.comp M).1, ← power x two]; apply le_of_eq; ring
  obtain ⟨s, add, e⟩ := U.exists_adds f.additive fun N => Nil (K.form g) N.obj
  have pa := f.nonneg.2
  have := (thickSheaves R K reg γ).mass_nonneg ((thickSheaves R K reg γ).cone (K.ord v) (thickObject reg h))
  rw [e, e, deg_ord]
  refine le_add_of_le_of_nonneg ((flat.test (a := a * κ) add (by positivity) fun N x d => ?_).trans (by linarith [mul_le_mul_of_nonneg_left mass pa])) (by positivity)
  grw [← e x.1, f.infinity ((liesOn_iff eg _).2 x.2) (liesOn_of_nil py ly _ (nil_of_kills d)), mass_thickObject, (U.comp N).2, mul_assoc]

end FormsAsCovers.Infinity.True.Layers
