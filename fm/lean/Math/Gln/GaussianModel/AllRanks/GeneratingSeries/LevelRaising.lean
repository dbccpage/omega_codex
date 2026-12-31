import Gln.GaussianModel.AllRanks.GeneratingSeries.HodgeChart

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset Filter Topology
open Zero (HasSharp Mat value)
open scoped SchwartzMap

variable {n k M M' : ℕ} [HasField n] {P ι : Type} [Setting n P] [NeZero n] [NeZero M] [NeZero M'] (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) (j : ℤ) (U : Chart n (.sym M))

def lastJet (L : ℕ) : Jet 2 (Mat n) := torsOf f U.datum • Θ U.box (prodTest fun _ : Fin 1 => lastFn f φ L)

theorem cls_snoc {V : Chart n (.sym M')} (e : V.box = U.box) (ψ : Fin k → Test (Fin n) ℝ) (L) (D : P → ℂ) :
    torsOf f U.datum • cls (value V (Θ U.box (prodTest (Fin.snoc ψ (lastFn f φ L)))) * D) = cls (value V (lastJet f φ U L) * (value V (Θ U.box (prodTest ψ)) * D)) := by
  rw [← cls_const_mul]
  refine cls_congr fun p => ?_
  by_cases s : HasSharp U.box
  · have m : .mk (V.g (chain p)) 0 0 ∈ U.box := e ▸ point_mem (e ▸ s) _
    simp [value, lastJet, Θ_eq_latSum m, Fin.prod_univ_castSucc]; ring
  · simp [value, lastJet, Θ_blurred s]

theorem cls_value_sub {V : Chart n (.sym M')} {D : P → ℂ} (s : V.Supports D) (w w') : cls (value V (w - w') * D) = cls (value V w * D) - cls (value V w' * D) :=
  map_sub (Zero.labelMap s) w w'

section

variable {L : ι → ℕ} [∀ i, NeZero (L i)] {ψ : ι → Fin (k + 1) → Test (Fin n) ℝ}

theorem uniformly_lastFn : Uniformly fun i => lastFn f φ (L i) := fun l => ⟨_, fun _ => seminorm_lastFn f φ l⟩

theorem near_cell {V : Chart n (.sym M')} (c : V.datum.Clean) (e : V.box = U.box) : Near V (8 * (M' / (8 * U.height))) (Test.cell φ 0 M') f := by
  have p := U.box.height_pos
  have : V.height * (8 * (M' / (8 * U.height))) ≤ M' ^ 2 := le_of_eq_of_le (by rw [Chart.height, Chart.height, e]; field_simp)
    (le_self_pow₀ (Nat.one_le_cast.2 NeZero.one_le) two_ne_zero)
  cases f; exacts [Chart.misses_cell c this φ, Chart.dualMisses_cell this φ]

theorem bounded_ratio : Bounded (fun i => L i / (8 * U.height)) fun i => (L i : ℝ) :=
  (Bounded.self.mul (.const (8 * U.height))).congr fun _ => div_mul_cancel₀ _ (mul_pos (by norm_num) U.box.height_pos).ne'

variable {U} (large : ∀ i, 2 ≤ L i / (8 * U.height)) (lev : ∀ i a, (ψ i a).level ∣ L i) (u : ∀ a, Uniformly (ψ · a))
include large lev u

variable (P) in
theorem negligible_last {N : ι → ℕ} [∀ i, NeZero (N i)] {V : ∀ i, Chart n (.sym (N i))} (h : Chart.IsBounded (fun i => L i) V) (e : ∀ i, (V i).box = U.box) :
    Negligible (fun i => L i) fun i => cls (value (V i) (lastJet f φ U (L i)) * (value (V i) (Θ U.box (prodTest (ψ i))) * weightedExceptionalDivisor (P := P) (V i) j 1)) -
      cls (value (V i) (hodgeJet f φ U) * (value (V i) (Θ U.box (prodTest (ψ i))) * weightedExceptionalDivisor (V i) j 1)) := by
  have three (i) : 3 ≤ (Window.sym (L i)).size := by
    have o := U.box.one_le
    have : (2 : ℝ) ≤ L i := (large i).trans (div_le_self (Nat.cast_nonneg _) (by linarith))
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ L i from mod_cast this) 2)
  have d := Zero.bounded_value h (bounded_Θ U.isBounded .self (fun i => level_prodTest (lev i)) (.prodTest u)) (bounded_jump (P := P) h fun _ => j)
  refine (negligible_value h (w := fun i => lastJet f φ U (L i) - hodgeJet f φ U) (((Bounded.const _).smul (bounded_Θ U.isBounded .self
    (fun i => level_prodTest fun _ => level_lastFn f φ (L i)) (.prodTest fun _ => uniformly_lastFn f φ))).sub (.const _)) ?_ d).congr fun i => cls_value_sub (d.supported i) _ _
  simp only [e]
  refine small_of_sharp (fun _ s => by simp [lastJet, hodgeJet, Θ_blurred s, (exists_volJet U.box f).choose_spec.1 s]) ?_
  refine ((Bounded.const (torsOf f U.datum)).mul_negligible (near_latSum (M := fun x : Σ _ : ι, {g // .mk g 0 0 ∈ U.box} => L x.1) (b := fun _ => U.box) .self (.const _) (·.2.2)
    (fun _ => level_lastFn false φ _) (uniformly_lastFn false φ).evenly (bounded_ratio U) (large ·.1) (h := (three ·.1))
    fun _ => near_cell f φ U (Datum.clean_clean _) rfl).ofReal).congr fun x => ?_
  simp [lastJet, hodgeJet, Θ_eq_latSum x.2.2, (exists_volJet U.box f).choose_spec.2 _ x.2.2, lastFn, show ∀ θ, fnOf (n := n) false θ = θ from fun _ => rfl,
    Test.cell_apply, NeZero.ne (L x.1)]
  ring

theorem negligible_hodge {C} {D : P → ℝ} (t : Tame D) (clip : truncateDivisorAt U C D = weightedExceptionalDivisor U j (hodgeMass f φ)) (dv : ∀ i, M ∣ L i) :
    Negligible (fun i => L i) fun i => torsOf f U.datum • (weightedDivisorKind (k + 1) P j).W (L i) U (prodTest (Fin.snoc (ψ i) (lastFn f φ (L i)))) -
      (cls (hodgeFun U f φ j) * (weightedDivisorKind k P j).W (L i) U (prodTest (ψ i)) + (restricted k C t (j + 1)).W (L i) U (prodTest (ψ i))) := by
  have h := bounded_sheets (R := fun i => L i) (L := L) U.isBounded .self
  have s (x : Σ i, U.sheets (.sym (L i))) := Chart.mem_sheets.1 x.2.2
  have lev' (x : Σ i, U.sheets (.sym (L i))) (a) : (chartToAdeleGL x.2.1 • ψ x.1 a).level ∣ L x.1 := level_act _ (lev x.1 a)
  have u' (a) : Uniformly fun x : Σ i, U.sheets (.sym (L i)) => chartToAdeleGL x.2.1 • ψ x.1 a := ((u a).comp Sigma.fst).act _
  have near (x : Σ i, U.sheets (.sym (L i))) := near_cell f φ U (s x).clean (s x).box
  have a := negligible_stepPoly2_mul P h (fun _ => j) lev' u' fun d => near_half P h (fun _ => j) (fun _ => level_lastFn false φ _) (s · |>.clean) (bounded_ratio U) (large ·.1)
    (uniformly_lastFn false φ).evenly (uniformly_lastFn f φ).bounded near d (bounded_hodgeFun h f φ fun _ => j) fun x p m =>
      (hodgeFun_eq m f φ j).trans (congrArg (hodgeAt _ f · _ _) (slice_cell_zero φ).symm)
  have b := ((bounded_step P h (fun _ => j) (fun _ => level_lastFn f φ _) (uniformly_lastFn f φ).bounded).tame.negligible_cls_sub
    (bounded_hodgeMass h f φ fun _ => j).tame (by
      simpa only [slice_cell_zero] using! near_step P h (fun _ => j) (θ := fun x => Test.cell φ 0 (L x.1)) (fun _ => level_lastFn false φ _) (s · |>.clean) (bounded_ratio U)
        (large ·.1) (uniformly_lastFn false φ).evenly near)).mul_bounded
    (Bounded.prod (s := univ) fun a _ => bounded_aCls P h (fun _ => j + 1) (lev' · a) (u' a).bounded)
  have c := (negligible_last P f φ j (fun x => large x.1) (lev ·.1) (fun a => (u a).comp Sigma.fst) h (s · |>.box)).mul_bounded (bounded_powers P h (fun _ => j) (k + 1 + 1))
  refine (((negligible_last P f φ j large lev u U.isBounded fun _ => rfl).mul_bounded (.const (powers (k + 1 + 1) P U j))).add
    (Negligible.sum_finset (f := fun i V => singleStepPoly P V j 0 (Fin.snoc (fun a => chartToAdeleGL V • ψ i a) (lastFn f φ (L i))) - twice P j k (Θ U.box (prodTest (ψ i))) (lastJet f φ U (L i)) V -
      (singleStepPoly P V j 0 (fun a => chartToAdeleGL V • ψ i a) * cls (hodgeFun V f φ j) + cls (weightedExceptionalDivisor V j (hodgeMass f φ)) * ∏ a, aCls P V (j + 1) 0 (chartToAdeleGL V • ψ i a) -
        twice P j k (Θ U.box (prodTest (ψ i))) (hodgeJet f φ U) V)) (card_sheets (L := L) .self fun _ => U) (((a.add b).sub c).congr fun x => ?_))).congr fun i => ?_
  · rw [← Fin.snoc_init_self (0 : Fin (k + 1 + 1) → ℝ), singleStepPoly_snoc]
    simp only [show Fin.init (0 : Fin (k + 1 + 1) → ℝ) = 0 from rfl, Pi.zero_apply, halfAt_step, twice, show ∀ L, fnOf f (lastFn false φ L) = lastFn f φ L from fun _ => rfl]
    ring
  rw [hodge_eq f φ j t (dv i) clip (lev i), sum_sub_distrib, sub_mul, sub_add_sub_comm, Kind.W_prod _ _ (Fin.lastCases (by simpa using level_lastFn f φ _) (by simpa using lev i)),
    Kind.rest, add_sub_left_comm, ← sum_sub_distrib (f := fun V => (weightedDivisorKind (k + 1) P j).poly V 0 _), smul_add, smul_sum]
  refine congrArg₂ (· + · - _) ?_ (sum_congr rfl fun V m => ?_)
  · rw [← cls_snoc f φ U rfl, smul_mul_assoc]; rfl
  have s := Chart.mem_sheets.1 m
  rw [twice, ← cls_snoc f φ U s.box, torsOf_clean f s.clean_base, one_smul, one_smul]
  exact congrArg (singleStepPoly P V j 0 · - _) (funext (Fin.lastCases (by simp [chartToAdeleGL, act_lastFn]) (by simp)))

end

variable {L : ℕ → ℕ} [∀ e, NeZero (L e)] (top : Tendsto L atTop atTop) {Ψ : Test (Fin n × Fin (k + 1)) ℂ} (l : Ψ.level ∣ M')
include top l

theorem tendsto_of_products {F : ℕ → Test (Fin n × Fin (k + 1)) ℂ → Class P} {G} (a : ∀ e, Lin M' (F e)) (b : Lin M' G)
    (neg : ∀ (J : Type) (ψ : J → Fin (k + 1) → Test (Fin n) ℝ), (∀ j a, (ψ j a).level ∣ M') → (∀ a, Uniformly (ψ · a)) →
      Negligible (fun x : J × ℕ => L x.2) fun x => F x.2 (prodTest (ψ x.1)) - G (prodTest (ψ x.1))) : Tendsto (F · Ψ) atTop (𝓝 (G Ψ)) :=
  let ⟨E⟩ := nonempty_expansion l
  tendsto_sub_nhds_zero_iff.1 <| ((Rapid.hasSum (R := fun e => L e) (w := fun e => L e) (.of_negligible (neg _ _ E.level E.uniformly)) E.counted E.negligible fun e =>
    ((a e).sub b).hasSum (fun j => level_prodTest (E.level j)) (sums_of E.counted E.negligible (fun j => level_prodTest (E.level j)) (.prodTest E.uniformly)
      E.hasSum)).negligible .self).tendsto (tendsto_natCast_atTop_atTop.comp top)

variable {U} (large : ∀ e, 2 ≤ L e / (8 * U.height)) (dv : ∀ e, M' ∣ L e)
include large dv

variable (P) in
theorem tendsto_label : Tendsto (fun e => torsOf f U.datum • cls (value U (Θ U.box (snocTest Ψ (lastFn f φ (L e)))) * weightedExceptionalDivisor (P := P) U j 1)) atTop
    (𝓝 (cls (value U (Θ U.box Ψ) * (value U (hodgeJet f φ U) * weightedExceptionalDivisor U j 1)))) :=
  tendsto_of_products top l (fun e => (((lin_Θ (supports_jump U j) (L e)).snoc (level_lastFn f φ _)).smul _).of_dvd (dv e))
    (lin_Θ (acts_of (Zero.isLabel_value U _) (supports_jump U j)) M') fun J ψ lev u => by
      simpa only [snocTest_prod, cls_snoc f φ U rfl, mul_left_comm (value U (hodgeJet f φ U))] using
        negligible_last P f φ j (fun x : J × ℕ => large x.2) (fun x a => (lev x.1 a).trans (dv x.2)) (fun a => (u a).comp Prod.fst) U.isBounded fun _ => rfl

theorem tendsto_hodge {C} {D : P → ℝ} (t : Tame D) (clip : truncateDivisorAt U C D = weightedExceptionalDivisor U j (hodgeMass f φ)) (base : M ∣ M') :
    Tendsto (fun e => torsOf f U.datum • (weightedDivisorKind (k + 1) P j).W (L e) U (snocTest Ψ (lastFn f φ (L e)))) atTop
      (𝓝 (cls (hodgeFun U f φ j) * (weightedDivisorKind k P j).W M' U Ψ + (restricted k C t (j + 1)).W M' U Ψ)) :=
  tendsto_of_products top l (fun e => (((Kind.lin_W _ U).snoc (level_lastFn f φ (L e))).smul _).of_dvd (dv e)) (((Kind.lin_W _ U).mul_left _).add (Kind.lin_W _ U))
    fun J ψ lev u => by
      simpa only [snocTest_prod, Kind.W_level _ U base (dv _) (level_prodTest (lev _))] using
        negligible_hodge f φ j (fun x : J × ℕ => large x.2) (fun x a => (lev x.1 a).trans (dv x.2)) (fun a => (u a).comp Prod.fst) t clip fun x => base.trans (dv x.2)

end Grand.Series
