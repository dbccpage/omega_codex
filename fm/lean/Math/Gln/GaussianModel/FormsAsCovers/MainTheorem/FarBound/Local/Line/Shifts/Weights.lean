import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Slopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.CellRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.GroundFieldMap
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology Set
open Summit.Model.Over hiding IsOver loss thin ground
open Cover.Model (Independent)
open Summit.Line (rational)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' T : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over}
  {H' : (Summit.convex P').Convex} {g : Deg H'} {i : ι} {a b l h l' h' γ : ℝ} {s : X'.self.Ring}

theorem smul_central (z : Subring.center Y.Fn) (g : 𝔖) : g • z.1 = z := by
  obtain ⟨θ, e⟩ := exists_swap (K := Y.C) g (finite_singleton z.1)
  rw [e _ rfl, Subring.mem_center_iff.1 z.2, mul_assoc, ← map_mul]; simp

theorem ev_central (z : Subring.center Y.Fn) : ev z.1 = z := (exists_copy TestsBoundedBy.even (countable_singleton z.1)).elim fun g e => (e _ rfl).trans (smul_central z g)

namespace Product
variable (f : Product ι X X')

theorem commute (w s) : Commute (f.x w) s := Apart.commute (.of_fixed (f.fixed · w))

def polys (i : ι) (a b : ℝ) : AddSubmonoid X'.F := .closure {p | ∃ w s, (w i : ℝ) ∈ Icc a b ∧ f.x w * f.hom.change.hom s = p}

def IsPoly (i : ι) (a b : ℝ) (s : X'.self.Ring) : Prop := ∃ t : ℕ → ℕ → X'.F, (fun n => UltraPower.mk late (t n)) = s ∧ ∀ n k, t n k ∈ f.polys i a b

theorem comb_mem {n Q j p} (m : IsComb X'.k (padOf X' (n := n) Q j) p) (lo : Q (f.dir n (i, false)) ≤ -a) (hi : Q (f.dir n (i, true)) ≤ b) : p ∈ f.polys i a b := by
  have const c : ∃ s, emb X'.k X'.F c = f.hom.change.hom s := let ⟨a, e⟩ := f.const c; ⟨_, e ▸ (f.hom.change.const a).symm⟩
  obtain ⟨c, p, m, rfl⟩ := m
  suffices ∀ s t, f.hom.change.hom s * p * f.hom.change.hom t ∈ f.polys i a b by obtain ⟨s, e⟩ := const c; simpa [e] using this s 1
  induction m using Submodule.span_induction with intro s t
  | mem _ m =>
    obtain ⟨_, ⟨φ, ⟨-, m⟩, rfl⟩, b, k, rfl⟩ := m
    obtain ⟨b, rfl⟩ : b ∈ range f.hom.change.hom := k.elim (fun k => image_subset_range _ _ (f.base n j ▸ k)) fun e => ⟨1, (map_one _).trans e.symm⟩
    refine AddSubmonoid.subset_closure ⟨(f.weight n · φ), s * ((X.chart n).x (f.old n φ) * b) * t, ⟨by simpa [sign] using (m _).trans lo, by simpa [sign] using (m _).trans hi⟩, ?_⟩
    simp only [f.scalar, map_mul, mul_assoc]; exact (f.commute ..).left_comm _
  | zero => simp
  | add _ _ _ _ h k => rw [mul_add, add_mul]; exact add_mem (h s t) (k s t)
  | smul c _ _ h => obtain ⟨r, e⟩ := const c.unop; simpa only [smul_eq, e, map_mul, mul_assoc] using h s (r * t)

theorem exists_fraction [Nonempty P] (m : s ∈ X'.self.all.sec g) (i : ι) (p : 0 < γ) : ∃ τ β, f.IsPoly i (-γ) γ τ ∧
    f.IsPoly i (-f.slope g (i, false) - γ) (f.slope g (i, true) + γ) β ∧ IsUnit τ ∧ ‖X'.self.fn (τ * s - β)‖ ≤ γ := by
  have one : 1 ∈ f.polys i (-γ) γ := AddSubmonoid.subset_closure ⟨0, 1, by simp [p.le]⟩
  obtain rfl | ⟨D, Q, q, le, m⟩ := m
  · exact ⟨1, 0, ⟨1, funext fun _ => map_one _, fun _ _ => one⟩, ⟨0, funext fun _ => map_zero _, fun _ _ => zero_mem _⟩, by simp [p.le]⟩
  replace m := (Tests.Tower.mem_sec q).2 m
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  let good (τ β) := τ ∈ f.polys i (-γ) γ ∧ β ∈ f.polys i (-f.slope g (i, false) - γ) (f.slope g (i, true) + γ) ∧ IsUnit τ
  have often : ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, ∃ x : {x : _ × _ // good x.1 x.2}, ‖x.1.1 * s q.1 q.2 - x.1.2‖ ≤ γ := eventually_pair_iff_eventually_eventually.2 <| by
    filter_upwards [eventually_pads q.1 m p] with n ⟨R, Q, r, o, x, y, k⟩
    refine k.mono fun k h => ?_
    obtain ⟨j, τ, β, u, v, unit, l⟩ := h.exists
    replace x e : R (f.dir n e) ≤ γ := by simpa using le_of_abs_le (f.slope_near (D := 0) (ε := γ) r (by simpa) e).2
    replace y e : Q (f.dir n e) ≤ f.slope g e + γ := by linarith [le_of_abs_le (f.slope_near o y e).2, f.slope_le q.1 le e]
    exact ⟨⟨(τ, β), f.comb_mem u (by simp [x]) (x _), f.comb_mem v (by linarith [y (i, false)]) (y _), unit⟩, l⟩
  have : Nonempty {x : _ × _ // good x.1 x.2} := ⟨(1, 0), one, zero_mem _, isUnit_one⟩
  obtain ⟨x, l⟩ := Filter.skolem.1 often
  exact ⟨_, _, ⟨fun n k => (x (n, k)).1.1, rfl, fun _ _ => (x _).2.1⟩, ⟨fun n k => (x (n, k)).1.2, rfl, fun _ _ => (x _).2.2.1⟩,
    Pi.isUnit_iff.2 fun _ => (Pi.isUnit_iff.2 fun _ => (x _).2.2.2).map _, le_of_eq_of_le (by simp only [map_sub, map_mul]; rfl)
      (le_of_tendsto (tendsto_mk₂ ((fun q => (x q).1.1) * (fun q => s q.1 q.2) - fun q => (x q).1.2)) l)⟩

end Product

variable (f : Product ι X X') (Z : Shifts Y.C (ι → ℚ)) (χ : AddChar (ι → ℚ) (Subring.center Y.Fn))

structure Moving where
  ψ : X'.F →+* Y.flat.F
  norm (a : X'.F) : ‖ψ a‖ = ‖a‖
  old (s : X.F) : ψ (f.hom.change.hom s) = ev (Y.flat.change.hom s)
  new (w : ι → ℚ) : ψ (f.x w) = slides Y.Fn Z w * spread Y.Fn Z fun _ => χ w

instance : Nonempty (Moving f Z χ) := by
  have R := rational X.k X.F (ι → ℚ); have R' := rational Y.flat.K Y.flat.F (ι → ℚ)
  let u : AddChar _ Y.flat.F := ((UltraPower.diag late).toRingHom.comp (Subring.subtype _)).toMonoidHom.compAddChar χ
  have fix (g : 𝔖) w : g • u w = u w := (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ (smul_central ..))
  obtain ⟨α, a, b⟩ := R.exists_hom _ _ f.fixed f.free
  obtain ⟨β, c, e⟩ := R.exists_hom ((emb _ R'.G).comp Y.flat.change.hom) ⟨fun w => R'.x w * emb _ R'.G (u w), by simp,
    fun _ _ => by simpa [AddChar.map_add_eq_mul] using (R'.commute ..).mul_mul_mul_comm ..⟩
    (fun g q => by simp only [AddChar.coe_mk, smul_mul', R'.fixed, ← map_smul, fix]) fun ι _ e inj y c h => by
      classical
      refine le_trans (.trans (le_of_eq ?_) (Mx.rk_mul_le_right (.diagonal (u <| -e ·)) _)) (R'.independent inj y (.of fun a b => u (e a) * Y.flat.change.hom (c a b))
        fun b => by simpa only [AddChar.coe_mk, Matrix.of_apply, map_mul, mul_assoc] using! h b)
      rw [← Mx.rk_map (φ := Y.flat.change.hom) (OpHom.rank_map _) c]
      exact congrArg _ (by ext; simp [← mul_assoc, ← AddChar.map_add_eq_mul])
  obtain ⟨γ, inv⟩ := exists_lift α (.id _) (f.onto _ α (⟨_, b ·⟩) (⟨_, a ·⟩))
  replace inv z : γ (α z) = z := α.injective (inv _)
  obtain ⟨ψ, rank, old, new⟩ := Z.exists_hom R'
  refine ⟨ψ.comp (β.comp γ).toRingHom, fun _ => (rank _).trans (OpHom.rank_map ..), fun s => show ψ (β (γ _)) = _ by rw [← a, inv, c]; exact old _,
    fun w => show ψ (β (γ _)) = _ from ?_⟩
  obtain ⟨g, k⟩ := exists_copy TestsBoundedBy.even (countable_singleton (u w))
  rw [← b, inv, e, AddChar.coe_mk, map_mul, old, new, spread_const]; exact congrArg _ ((k _ rfl).trans (fix g w))

def weights : ((ι → ℚ) → Subring.center Y.Fn) →+* Y.flat.Fn := mk₂.comp ((Pi.constRingHom ..).comp (spread Y.Fn Z))

def ind (T : ℕ) (i : ι) (l h : ℝ) : Y.flat.Fn := weights Z ((periodicSlab T i l h).indicator 1)

open Classical in
def mark {C : Type} [CommRing C] (u : AddChar ℚ C) (T : ℕ) (i : ι) (l h : ℝ) (v : ι → ℚ) : C := if m : v ∈ periodicSlab T i l h then u (v i + m.choose * T) else 0

section
variable {C : Type} [CommRing C] {u : AddChar ℚ C} {v : ι → ℚ}

theorem mark_eq {m : ℤ} (le : h ≤ l + T) (k : (v i + m * T : ℝ) ∈ Ico l h) : mark u T i l h v = u (v i + m * T) := by
  have o : v ∈ periodicSlab T i l h := ⟨m, k⟩
  rw [mark, dite_eq_left o, turn_unique (Ico_subset_Ico_right le o.choose_spec) (Ico_subset_Ico_right le k)]

theorem mark_zero (n : v ∉ periodicSlab T i l h) : mark u T i l h v = 0 := dite_eq_right n

end

theorem isMean_weights : IsMean (‖weights Z <| indicator · 1‖) := by
  convert isMean_norm _ _ (spread_shift (F := Y.Fn) Z) using 2; exact Y.flat.embed.rank_map _

theorem norm_ind (p : 0 < T) : ‖ind Z T i l h‖ = max 0 (min (T : ℝ) (h - l)) / T := by
  obtain x | x := le_total h l
  · simp [ind, periodicSlab, x, ← Pi.zero_def]
  obtain y | y := le_total (T : ℝ) (h - l)
  · simp [ind, band_eq_univ p (le_sub_iff_add_le'.1 y), y, p.ne']
  · simpa [x, y] using! (isMean_weights Z).measure_inter_periodicSlab (B := univ) (i := i) p (by simp) ⟨sub_nonneg.2 x, y⟩

theorem ind_mul (x : l' ≤ l) (y : h ≤ h') : ind Z T i l' h' * ind Z T i l h = ind Z T i l h := by
  simp only [ind, ← map_mul, ← inter_indicator_one, inter_eq_right.2 (periodicSlab_mono x y)]

theorem commute_weights (a b) : Commute (weights Z a) (weights Z b) := (Commute.all ..).map _

variable {u : AddChar ℚ (Subring.center Y.Fn)}

theorem mark_mul (x : l' ≤ l) (y : h ≤ h') (le : h' ≤ l' + T) : weights Z (mark u T i l' h') * ind Z T i l h = weights Z (mark u T i l h) := by
  refine (map_mul ..).symm.trans (congrArg _ (funext fun v => ?_))
  by_cases o : v ∈ periodicSlab T i l h
  · simp [o, mark_eq le (Ico_subset_Ico x y o.choose_spec), mark_eq (by linarith) o.choose_spec]
  · simp [o, mark_zero]

theorem eq_zero_of_le {F : Type} [OpField F] {z : F} {φ : ℝ → ℝ} (l : ∀ γ > 0, ‖z‖ ≤ φ γ) (c : Continuous φ) (e : φ 0 = 0) : z = 0 :=
  norm_le_zero_iff.1 (ge_of_tendsto ((c.tendsto' 0 0 e).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall l))

namespace Moving
variable {f Z χ} {χ' : AddChar (ι → ℚ) (Subring.center Y.Fn)} (M : Moving f Z χ) (N : Moving f Z χ')

def ring : X'.self.Ring →+* Y.flat.Fn := ringOf M.ψ M.norm

theorem norm_ring (s) : ‖M.ring s‖ = ‖X'.self.fn s‖ := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  exact (congrArg _ (ringOf_mk ..)).trans (tendsto_nhds_unique ((tendsto_mk₂ _).congr fun _ => M.norm _) (tendsto_mk₂ fun q => s q.1 q.2))

theorem poly (m : f.IsPoly i a b s) {A B I} (e : ∀ w v, (w i : ℝ) ∈ Icc a b → B (w + v) * χ w * I v = χ' w * A v) :
    weights Z B * M.ring s * weights Z I = N.ring s * weights Z A := by
  have key {p} (m : p ∈ f.polys i a b) : spread _ Z B * M.ψ p * spread _ Z I = N.ψ p * spread _ Z A := by
    induction m using AddSubmonoid.closure_induction with
    | mem _ m =>
      obtain ⟨w, s, m, rfl⟩ := m
      rw [f.commute, map_mul, map_mul, M.old, N.old, M.new, N.new, ← (commute_spread ..).left_comm, ← mul_assoc (spread _ Z B), spread_shift]
      simp only [mul_assoc, ← map_mul]; congr 3; exact funext fun v => (mul_assoc ..).symm.trans (e w v m)
    | zero => simp
    | add _ _ _ _ h k => simp only [map_add, mul_add, add_mul, h, k]
  obtain ⟨t, rfl, m⟩ := m
  simp only [ring, ringOf_mk, weights, RingHom.comp_apply, ← map_mul mk₂]
  exact congrArg _ (funext fun _ => key (m _ _))

theorem keeps_poly (m : f.IsPoly i a b s) (x : l' ≤ l + a) (y : h + b ≤ h') : ind Z T i l' h' * M.ring s * ind Z T i l h = M.ring s * ind Z T i l h :=
  M.poly M m fun w v k => by
    by_cases o : v ∈ periodicSlab T i l h
    · rw [indicator_of_mem (show w + v ∈ periodicSlab T i l' h' from o.imp fun _ ⟨_, _⟩ => by push_cast [Pi.add_apply]; constructor <;> linarith [k.1, k.2])]; simp
    · simp [o]

theorem turn_poly (e : ∀ w, χ' w = χ w * u (w i)) (m : f.IsPoly i a b s) (le : h' ≤ l' + T) (x : l' ≤ l + a) (y : h + b ≤ h') :
    weights Z (mark u T i l' h') * M.ring s * ind Z T i l h = N.ring s * weights Z (mark u T i l h) := M.poly N m fun w v ⟨_, _⟩ => by
  by_cases o : v ∈ periodicSlab T i l h
  · have ⟨n, k⟩ := o
    rw [mark_eq (by linarith) k, mark_eq (m := n) le (by push_cast [Pi.add_apply]; constructor <;> linarith [k.1, k.2]), indicator_of_mem o, e]
    simp only [Pi.add_apply, Pi.one_apply, AddChar.map_add_eq_mul]; ring
  · simp [o, mark_zero]

variable [Nonempty P] (p : 0 < T) (m : s ∈ X'.self.all.sec g)
include p m

theorem keeps (x : l' ≤ l - f.slope g (i, false)) (y : h + f.slope g (i, true) ≤ h') : ind Z T i l' h' * M.ring s * ind Z T i l h = M.ring s * ind Z T i l h := by
  refine (sub_eq_zero.1 (eq_zero_of_le (φ := fun γ => γ + (‖ind Z T i (l' - γ) (h' + γ)‖ - ‖ind Z T i l' h'‖)) (fun γ z => ?_)
    (by simp only [norm_ind Z p]; fun_prop) (by simp))).symm
  obtain ⟨τ, β, a, b, unit, small⟩ := f.exists_fraction m i z
  replace a := M.keeps_poly (T := T) (l := l') (h := h') a (sub_eq_add_neg ..).le le_rfl
  replace b := M.keeps_poly (T := T) (l := l) (h := h) (l' := l' - γ) (h' := h' + γ) b (by linarith) (by linarith)
  obtain ⟨t, e⟩ := unit.map M.ring
  rw [← M.norm_ring, map_sub, map_mul] at small
  rw [← e] at a small
  have idem := ind_mul Z (T := T) (i := i) (le_refl l') (le_refl h')
  generalize ind Z T i l' h' = I, ind Z T i l h = J, ind Z T i (l' - γ) (h' + γ) = L, M.ring s = x, M.ring β = y at *
  have k := frobenius ((1 - I) * ↑t⁻¹) L (t * I)
  rw [mul_assoc _ L, ← mul_assoc L, a, rank_unit_mul t.isUnit, show (1 - I) * ↑t⁻¹ * (t * I) = 0 by simp [mul_assoc, sub_mul, idem], norm_zero] at k
  rw [show x * J - I * x * J = (1 - I) * ↑t⁻¹ * (t * x - y) * J + (1 - I) * ↑t⁻¹ * L * (y * J) by
    rw [mul_assoc _ L, ← mul_assoc L, b, ← mul_assoc, ← add_mul, ← mul_add]; simp [mul_assoc, sub_mul]]
  grw [norm_add_le, Hall.IsRank.mid, rank_mul_le_left _ (y * J)]; linarith

theorem turn (e : ∀ w, χ' w = χ w * u (w i)) (le : h ≤ l + T) (le' : h' ≤ l' + T) (x : l' ≤ l - f.slope g (i, false)) (y : h + f.slope g (i, true) ≤ h') :
    weights Z (mark u T i l' h') * M.ring s * ind Z T i l h = N.ring s * weights Z (mark u T i l h) := by
  refine sub_eq_zero.1 (eq_zero_of_le (φ := fun γ => γ + γ + (‖ind Z T i l h‖ - ‖ind Z T i (l + 2 * γ) (h - 2 * γ)‖)) (fun γ z => ?_)
    (by simp only [norm_ind Z p]; fun_prop) (by simp))
  obtain ⟨τ, β, a, b, unit, small⟩ := f.exists_fraction m i z
  have lo : l ≤ l + 2 * γ := by linarith
  have hi : h - 2 * γ ≤ h := by linarith
  replace a := M.turn_poly N (l := l' + γ) (h := h' - γ) e a le' (by simp) (by simp)
  replace b := M.turn_poly N (l := l + 2 * γ) (h := h - 2 * γ) e b le' (by linarith) (by linarith)
  have k := M.keeps p m (i := i) (l := l + 2 * γ) (h := h - 2 * γ) (l' := l' + γ) (h' := h' - γ) (by linarith) (by linarith)
  rw [← mark_mul Z (l := l' + γ) (by linarith) (by linarith) le'] at a
  rw [← mark_mul Z lo hi le] at b
  have c := ind_mul Z (T := T) (i := i) lo hi
  rw [← Hall.IsRank.sub_idem (f := ind Z T i l h) (ind_mul Z le_rfl le_rfl) ((commute_weights ..).eq.trans c) c]
  have first := (M.norm_ring _).trans_le small; have second := (N.norm_ring _).trans_le small
  have o := mark_mul Z (i := i) (u := u) le_rfl le_rfl le
  replace unit := unit.map N.ring
  rw [map_sub, map_mul] at first second
  generalize ind Z T i l h = I, ind Z T i (l + 2 * γ) (h - 2 * γ) = J, ind Z T i (l' + γ) (h' - γ) = L, weights Z (mark u T i l h) = A,
    weights Z (mark u T i l' h') = B, M.ring s = x, N.ring s = y, M.ring τ = t, N.ring τ = r, M.ring β = v, N.ring β = w at *
  have : r * ((B * x - y * A) * J) = B * (t * x - v) * J - (r * y - w) * (A * J) := by
    linear_combination (norm := noncomm_ring) b - a * (x * J) + (B * t - r * B) * k
  rw [show B * x * I - y * A = (B * x - y * A) * J + (B * x - y * A) * (I - J) by linear_combination (norm := noncomm_ring) y * o]
  grw [norm_add_le, ← rank_unit_mul unit, this, norm_sub_le, Hall.IsRank.mid, rank_mul_le_left, rank_mul_le_right, first, second]

end Moving
end FormsAsCovers.Summit.Far.Line
