import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.SmallEdges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.WallPullback

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider Sound Pointwise Level)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {m q i : ℕ} {z V W : P → ℝ} {σ : Y → P × ℝ} {C G : Y → ℝ}

structure Weighted (Y : Type) where
  T : Sheaves Y
  R : ℝ
  one : 1 ≤ R

abbrev Weighted.push (x : Weighted Y) (σ : Y → P × ℝ) := Push.inert x.T σ (inv_pos.2 (one_pos.trans_le x.one))

variable (κ G) in
def fitted : Filter (Weighted Y) := comap (·.T) (whole Y).rich ⊓ 𝓟 {x | Fit κ x.T ∧ x.R • x.T.H - G ∈ x.T.Nef}

instance : CountableInterFilter (fitted κ G) := inferInstanceAs (CountableInterFilter (_ ⊓ _))

theorem fitted_iff {Φ : _ → Prop} : (∀ᶠ x in fitted κ G, Φ x) ↔ ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R one, R • T.H - G ∈ T.Nef → Φ ⟨T, R, one⟩ := by
  rw [fitted, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun _ => ⟨fun h a _ _ b => h _ rfl ⟨a, b⟩, by rintro h x rfl k; exact h k.1 _ _ k.2⟩)

theorem eventually_fitted_of_eventually_rich {Φ : _ → Prop} (h : ∀ᶠ T in (whole Y).rich, Φ T) : ∀ᶠ x in fitted κ G, Φ x.T := fitted_iff.2 (h.mono fun _ h _ _ _ _ => h)

theorem eventually_fitted_fit_and_sub_mem_nef : ∀ᶠ x in fitted κ G, Fit κ x.T ∧ x.R • x.T.H - G ∈ x.T.Nef := fitted_iff.2 (.of_forall fun _ a _ _ b => ⟨a, b⟩)

theorem eventually_fitted_eventually_atTop {Φ : ℕ → Weighted Y → Prop} (h : ∀ᶠ j in atTop, ∀ᶠ x in fitted κ G, Φ j x) : ∀ᶠ x in fitted κ G, ∀ᶠ j in atTop, Φ j x :=
  (eventually_countable_forall.2 fun j => (eventually_imp_distrib_left (p := ∀ᶠ x in fitted κ G, Φ j x)).2 id).mono fun _ => h.mono

namespace Frames
variable {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)} (h : Frames κ F Z τ z V W Z')
  (sound : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K) (s : Pulls σ)

abbrev data : True.Wall.Data (whole (Up P)) := ⟨wider F, τ, _, point (V ∘ down) coord, κ.K, κ.K, κ.layers, sound.band, h.div, one_pos.trans_le κ.one_le, one_pos.trans_le κ.one_le⟩

set_option quotPrecheck false in
local notation "𝓕" => fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ)

include h s

theorem above : ∀ᶠ x in 𝓕, x.R • x.T.H - (F.H ∘ Inert.of) ∘ σ ∈ x.T.Nef :=
  (eventually_fitted_fit_and_sub_mem_nef.and (eventually_fitted_of_eventually_rich (eventually_nef (Y := whole Y) (s (Pulls.of (h.dom _ (.inl rfl)).convex))))).mono fun x k => by convert add_mem k.1.2 k.2 using 1; ext; dsimp; ring

theorem unit {Φ : _ → Prop} (k : ∀ᶠ T in F.theories, Φ T) :
    ∀ᶠ x in 𝓕, Φ (x.push σ).sheaves ∧ IsLong F τ (W ∘ down) (point (V ∘ down) coord) (fun _ : Unit => Z.1) κ.K (x.push σ).sheaves 1 := by
  have cZ := (h.dom _ (.inl rfl)).convex
  filter_upwards [eventually_fitted_fit_and_sub_mem_nef, eventually_fitted_of_eventually_rich (s.rich ((eventually_inf_principal.1 k).and ((eventually_nef cZ).and ((eventually_nef F.dom.convex).and ((eventually_eff h.div).and
    ((Set.toFinite _).eventually_all.2 fun v m => (eventually_nef (h.dom v m).1).and (eventually_nef (h.dom v m).2)))))))] with x ⟨fit, above⟩ all
  have pR := inv_pos.2 (one_pos.trans_le x.one)
  obtain ⟨k, a, b, eff, dom⟩ := all _ pR
  replace fit := (x.push σ).fit_directImage fit
  replace above : (x.push σ).sheaves.H - (F.H + Z') ∈ (x.push σ).sheaves.Nef := by
    show (x.push σ).map _ ∈ x.T.Nef
    rw [map_sub, Push.map_H, ← inert_div (Space.mem_div (add_mem F.dom.convex cZ))]
    simpa only [smul_sub, inv_smul_smul₀ (inv_pos.1 pR).ne'] using! x.T.Nef.smul_mem pR.le above
  replace dom v m : (x.push σ).sheaves.Dom 1 v :=
    ⟨by convert add_mem (add_mem above b) (dom v m).1 using 1; module, by convert add_mem (add_mem above b) (dom v m).2 using 1; module⟩
  exact ⟨k ⟨fit.rules.const.trans h.dim.symm, by convert add_mem (add_mem above a) (PointedCone.smul_mem _ (sub_nonneg.2 F.one_le) (x.push σ).sheaves.nef) using 1; module,
    (fit.thick ⟨(dom F.z (by simp)).div, F.nonneg⟩).1⟩, h.dim ▸ fit.rules, (fit.thick eff).2, one_pos, le_rfl, dom _ (by simp), dom _ (by simp), dom _ (by simp), fun _ => dom _ (by simp)⟩

theorem late {Φ : _ → Prop} (k : ∀ᶠ x in (h.data sound).late, Φ x) :
    ∀ᶠ x in 𝓕, ∀ {r}, IsLong F τ (W ∘ down) (point (V ∘ down) coord) (fun _ : Unit => Z.1) κ.K (x.push σ).sheaves r → ∀ᶠ l in atTop, Φ ⟨(x.push σ).sheaves, r, l⟩ :=
  (eventually_fitted_fit_and_sub_mem_nef.and (h.unit s (True.Wall.theories_wider (F := F) k))).mono fun _ k r l => k.2.1 r ⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7, nofun⟩ (Push.layered k.1.1.layered)

theorem torsion {θ u} {𝒬 : Set _} {Ω : Set (P × ℝ)} {a b : ℝ} (B : (whole (Up P)).Convex) (k : ℕ) (mem : θ ∈ F.polys) (tame : u ∈ F.Tame) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (concavity : IsConvex (-C)) (on : ∀ y, 0 < C y → σ y ∈ Ω) (near : ∀ U, IsFinite F τ U → (∀ᶠ x : Up P in U, x.out ∈ Ω) → ∃ Q ∈ F.polys, ‖(wider F).cls (F.near F.z U) Q‖ < b ∧
      ∃ ξ ∈ 𝒬, ξ ∈ F.polys ∧ ‖(True.long k (wider F) B).cls (F.near F.z U) (θ - ξ - X u * Q)‖ < a) :
    ∀ᶠ x in 𝓕, ∀ N ≥ (k + 1 : ℝ), (x.push σ).sheaves.H - N • B.1 ∈ (x.push σ).sheaves.Nef → ∀ t > 0, (x.push σ).sheaves.Dom t u → ∀ {c c' e χ}, x.T.IsTest (fun _ => True) c' χ →
      x.T.IsTest (x.T.LiesOn C) c χ → 0 ≤ e → (∀ ξ ∈ 𝒬, ∀ M, x.T.LiesOn C M → |(x.push σ).sheaves.op ξ χ M| ≤ e * x.T.mass M) →
      ∀ {M}, x.T.LiesOn C M → (x.push σ).sheaves.LiesOn F.z M → |(x.push σ).sheaves.op θ χ M| ≤ κ.K * ((a + t * fee F * b) * c + e) * x.T.mass M := by
  obtain ⟨A, ⟨A, up, rfl⟩, dn, e⟩ := F.unit
  filter_upwards [eventually_fitted_fit_and_sub_mem_nef, h.above s, eventually_fitted_of_eventually_rich (Space.eventually_inf (div_of_concave concavity) (Space.mem_div (Y := whole Y) (s up))),
    eventually_fitted_of_eventually_rich (s.based (C := C ⊓ A ∘ σ) h.dim h.div mem tame pa pb (neg_inf C _ ▸ (whole Y).sup_mem concavity (s (Pulls.of dn)))
      (fun y p => ⟨e ▸ (min_le_right ..).trans (le_max_left ..), on y (lt_min_iff.1 p).1⟩) near)] with x fit above inf based N big nef t pt dom c c' r χ test small pr rest M on z
  have left {M} (on : x.T.LiesOn (C ⊓ A ∘ σ) M) : x.T.LiesOn C M := on.mono fun _ _ => min_le_left ..
  rw [← e, liesOn_sup_zero, Push.liesOn_comp] at z
  exact based fit.1 _ x.one above N nef big t pt dom test (small.mono @left) pr (fun ξ i M on => rest ξ i M (left on)) (inf M on z)

variable {Φ : Ultrafilter (Up P) → ℝ → List (Norm.Term (wider F) (m + 1)) → Prop} (pt : Pointwise m (wider F) Z τ V' (W ∘ down) π Φ)

omit s in
theorem half (p) : 2 * point (V ∘ down) coord p ≤ max ((W ∘ down) p) 0 := by
  have := h.le (down p); dsimp [point]; generalize V _ = a, W _ = b at this; clear * - this; grind only [= min_def, = max_def]

include pt in
set_option maxHeartbeats 400000 in
theorem patch (good : IsPatch (h.data sound) π (m + 1) i) (fine : IsFine (h.data sound) π (point (V ∘ down) coord) i) (concavity : IsConvex (-C)) :
    ∀ᶠ x in 𝓕, letI S := (x.push σ).sheaves; letI θ := π.cycle (point (V ∘ down) coord) i
      ∀ ε > 0, ∀ᶠ l in atTop, ∀ {χ μ a}, x.T.IsTest (fun _ => True) 1 χ → 0 ≤ a → (∀ M, x.T.LiesOn C M → |S.op (X (point (V ∘ down) coord) * π.Θ i) χ M| ≤ a * x.T.mass M) →
        (∀ M, S.LiesOn F.z M → |S.op μ χ M| ≤ ε * x.T.mass M) → (∀ n c M, S.LiesOn ((patch π i).part (W ∘ down) n (some c)) M → S.op μ χ M = 0) →
        (∀ M, x.T.LiesOn C M → S.LiesOn ((h.data sound).deep l) M → S.LiesOn ((patch π i).part (W ∘ down) 0 none) M → |S.op (θ - μ) χ M| ≤ a * x.T.mass M) →
        ∀ M, x.T.LiesOn C M → S.LiesOn ((h.data sound).deep l) M → |S.op (θ - μ) χ M| ≤ (2 ^ κ.C * κ.K) ^ 2 * (a + 5 * ε) * x.T.mass M := by
  have up := Pulls.of.comp s; have dW := sound.band.dW; have := local_to_sheaf_const_pos F; have dD := Setup.tame_div sound.tame
  have cC (l : ℕ) : IsConvex (-(C ⊓ (h.data sound).deep l ∘ Inert.of ∘ σ)) := neg_inf C _ ▸ (whole Y).sup_mem concavity (up (concave_deep sound.band l))
  obtain ⟨b, pb, frozen⟩ := good.exists_frozen fine dD le_sup_right h.half
  have top (n : ℕ) := eventually_fitted_eventually_atTop <| (eventually_forall_ge_atTop.2 ((eventually_multiple sound pt i 1).and (True.eventually_inv (Nat.one_div_pos_of_nat (n := n))))).mono fun l k =>
    h.torsion s (𝒬 := (· • (X (point (V ∘ down) coord) * π.Θ i)) '' {c : ℝ | |c| ≤ 1}) (Ω := {x | 0 < (h.data sound).deep l (.of x)}) (a := 2 * (1 / (n + 1))) (b := 1 / (n + 1) / fee F)
      0 0 (sound.tidy.bounded_cycle i).mem (zero_mem _) (by positivity) (by positivity) (cC l) (fun _ p => (lt_min_iff.1 p).2) fun U fin on => by
      obtain ⟨j, le, level⟩ := (h.data sound).level_of h.top fin (on.mono fun x p => lt_of_lt_of_eq p (congrFun (inert_div (sound.band.deep l)) x))
      obtain ⟨c, one, small⟩ := (k j le).1 U level
      have mem := (wider F).polys.smul_mem (mul_mem (Setup.X_mem sound.tame) (sound.bounded i).mem) c
      refine ⟨0, zero_mem _, by rw [map_zero, norm_zero]; positivity, _, ⟨c, one, rfl⟩, mem, ?_⟩
      rw [mul_zero, sub_zero]
      exact (((True.norm_long (sub_mem (sound.tidy.bounded_cycle i).mem mem)).trans small).trans (k j le).2).trans_lt (lt_two_mul_self (by positivity))
  filter_upwards [eventually_fitted_fit_and_sub_mem_nef, h.unit s (F.rich (eventually_countable_forall.2 fun n => eventually_all.2 fun a => eventually_countable_forall.2 fun l : ℕ =>
      Space.eventually_inf (good.valid.part_div dW n a) (sound.band.deep l))), eventually_countable_forall.2 top,
    eventually_countable_forall.2 fun n : ℕ => h.late sound s (eventually_all.2 fun a : Finset.Icc (-(n + 1) : ℤ) (n + 1) => frozen n (a.1 / (n + 1))),
    eventually_fitted_of_eventually_rich (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun l => eventually_local (Y := whole Y) (cC l) _ (fun a => up.div (good.valid.part_div dW n a)) le_rfl fun y p =>
      have le := (min_le_right (C y) _).trans (sub_le_self (W (σ y).1) (mul_nonneg l.cast_nonneg (F.nonneg (.of (σ y)))))
      (Term.exists_part (t := Exact.patch π i) (W := W ∘ down) (p := .of (σ y)) n (good.weight _) (p.trans_le le)).imp fun _ k => (le.trans k).trans (one_mul _).ge),
    eventually_fitted_of_eventually_rich (eventually_countable_forall.2 fun l : ℕ => Space.eventually_inf (div_of_concave concavity) (up.div (sound.band.deep l)))] with x ⟨fit, _⟩ ⟨inf, long⟩ top frozen cut both ε pε
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (lt_min pε (div_pos pε pb))
  obtain ⟨s₁, s₂⟩ := lt_min_iff.1 small
  filter_upwards [top n, frozen n long] with l top frozen χ μ a t pa main tiny zero edge M on deep
  have one := κ.one_le; have test := (Push.isTest (π := x.push σ)).2 t
  have lies {u M} (d : u ∈ (whole (Up P)).Div) : (x.push σ).sheaves.LiesOn u M ↔ x.T.LiesOn (u ∘ Inert.of ∘ σ) M := by rw [← inert_div d, Push.liesOn_comp]; rfl
  have left {A B M} (on : x.T.LiesOn (A ⊓ B) M) : x.T.LiesOn A M := on.mono fun _ _ => min_le_left ..
  have right {A B M} (on : x.T.LiesOn (A ⊓ B) M) : x.T.LiesOn B M := on.mono fun _ _ => min_le_right ..
  have add : x.T.Additive (fun _ => True) _ := thick_top.additive_op test.1 (π.cycle (point (V ∘ down) coord) i - μ)
  refine (cut n l _ (κ.K * (κ.K * (a + 4 * ε) + ε * 1)) (by positivity) add (fun k N firm => ?_) M (both l M on ((lies (sound.band.deep l)).1 deep))).trans ?_
  swap
  · have := x.T.mass_nonneg M
    grw [show ε * 1 ≤ ε * κ.K by gcongr, Objects.cost, fit.rules.const]; apply le_of_eq; ring
  refine fit.rules.abs_le ((x.push σ).nonneg F.nonneg) (Push.dom.1 long.fibre) one_pos add (by positivity) pε.le (fun L j z => ?_) ?_
  · have := x.T.mass_nonneg L
    replace z : (x.push σ).sheaves.LiesOn F.z L := Push.liesOn ▸ z
    grw [map_sub, LinearMap.sub_apply, Pi.sub_apply, abs_sub, tiny L z, top 1 (by simp) (by rw [ZeroMemClass.coe_zero, smul_zero, sub_zero]; exact (x.push σ).sheaves.nef) 1 one_pos (dom_nef (zero_mem _) (by rw [sub_zero]; exact (x.push σ).sheaves.nef)) t
      (t.mono (by simp)) pa (by
        rintro _ ⟨c, (le : |c| ≤ 1), rfl⟩ M on
        grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, le, main M (left on), one_mul]) (right (firm.inherits j).liesOn) z, s₁, one_mul, mul_div_cancel₀ _ (local_to_sheaf_const_pos F).ne']
    nlinarith [mul_nonneg pε.le this]
  have less : a + ε ≤ κ.K * (a + 4 * ε) := by grw [← one]; linarith
  obtain _ | k := k
  · refine .of_forall fun δ L j => ?_
    have on := (firm.inherits j).liesOn; have := x.T.mass_nonneg L
    exact le_add_of_le_of_nonneg ((edge L (left (right on)) ((lies (sound.band.deep l)).2 (right (right on))) ((lies (good.valid.part_div dW 0 none)).2 (left on))).trans (by gcongr; linarith))
      (mul_nonneg pε.le slope_nonneg)
  refine (frozen k).mono fun δ frozen L j => ?_
  have on := (firm.inherits j).liesOn; have := x.T.mass_nonneg L; have := slope_nonneg (T := x.T) (δ := δ) (M := L) (z := (x.push σ).map F.z)
  have core := (lies (good.valid.part_div dW n (some k))).2 (left on)
  have near : _ ≤ b / (n + 1) * 1 * (x.T.mass L + Near.slope x.T δ L ((x.push σ).map F.z)) := (frozen test (inf n (some k) l L core ((lies (sound.band.deep l)).2 (right (right on))))).trans_eq
    (congrArg (fun u => b / (n + 1) * 1 * (x.T.mass L + x.T.mass (x.T.cone u L) / |δ|)) (map_smul (x.push σ).map δ F.z))
  dsimp only at near
  grw [← abs_sub_abs_le_abs_sub, abs_mul, Term.abs_level, main L (left (right on)), div_eq_mul_one_div b, s₂.le, mul_div_cancel₀ _ pb.ne'] at near
  grw [map_sub, LinearMap.sub_apply, Pi.sub_apply, zero n k L core, sub_zero, ← less]; linarith

end Frames
end FormsAsCovers.Summit.Exact
