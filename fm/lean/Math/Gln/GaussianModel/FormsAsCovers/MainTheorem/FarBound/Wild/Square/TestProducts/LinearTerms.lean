import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.PresentationComparison
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.GenericFibreSheaves

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Topology Diagonal
open Set hiding seq
open Filter hiding seq
open Grand.Variety (emb ev od late exists_dvd_all)
open FormsAsCovers.Blur.ModuleRanks (Setup sections)
open Robustness.Bridge (Widths lies_image)
open Robustness.Bridge.Terms (seq good)
open scoped ENNReal Pointwise

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem exists_divisors {F J : Type} [OpField F] [Fintype J] {y : UltraPower F late} {z : J → ℕ → F} (h : ∀ j, y ∣ .mk late (z j)) {ε : ℝ} (l : ‖y‖ < ε) :
    ∃ w : ℕ → F, (∀ j n, w n ∣ z j n) ∧ ∀ᶠ n in late, ‖w n‖ ≤ ε := by
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  choose t e using fun j => (UltraPower.mk_surjective late).exists.1 (h j)
  let rest (j : Option J) := j.elim y fun j => z j - y * t j
  choose w dvd small using fun n => exists_dvd_all .univ (rest · n)
  refine ⟨w, fun j n => by simpa [rest] using (dvd n (some j) (by simp)).add ((dvd n none (by simp)).mul_right (t j n)),
    ((tendsto_finsetSum .univ fun j _ => UltraPower.tendsto_rank late (rest j)).eventually_le_const (u := ε) ?_).mono (small · |>.trans)⟩
  simpa [rest, Fintype.sum_option, e]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {P P' I : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {c : Setup L n} [Variety.Consts (Op (Blur.True.ground c.𝓖).k.lin) X'.self.Fn] {flag : Bool} {Z : Widths X' flag} {Q : ℕ → P' → ℝ} {f : c.M.X.F →ₒ X'.self.Fn}

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔽" => X'.self.Fn
local notation "𝐥" => Robustness.Bridge.Terms.lim f

theorem exists_terms_off (h : Z.Holds f c.M.X.tower Q) {e σ} {T : Set Site} (m : σ ∈ (sections c.R).sec e) (off : Lies Tᶜ σ) (count : T.Countable) :
    ∃ s ∈ (good Z Q f).sec e, 𝐥 s = σ ∧ Lies Tᶜ (seq f s) := by
  obtain ⟨s, k, rfl⟩ := h.exists_good m
  obtain ⟨⟨V, sub, cV, on⟩, A, -, cA, all⟩ := And.intro off.exists_countable (lies_pi.2 fun j => OpField.lies (seq f s j)).exists_countable
  obtain ⟨g, fix, away⟩ := exists_away (T := A \ V) (cA.mono sdiff_le) cV count fun _ => And.right
  have same (a : 𝔽) : QuaternionForms.move g.toEmbedding a = g • a := QuaternionForms.move_eq _ (OpField.lies a) fun _ _ => rfl
  refine ⟨⟨(g • seq f s, 𝐥 s), (UltraPower.smul_mk ..).symm.trans ((congrArg (g • ·) (Robustness.Bridge.Terms.mk_seq f s)).trans ((map_smul ..).symm.trans (congrArg _ (on.fixed fix))))⟩,
    ⟨m, fun _ _ _ _ _ _ _ _ _ _ _ L t => by simpa only [RingHom.comp_apply, QuaternionForms.moveHom_apply, same] using! k.2 (L.move g.toEmbedding) t⟩, rfl,
    (lies_image g all).mono (image_subset_iff (t := Tᶜ) |>.2 fun s m => (em (s ∈ V)).elim (fun i => mem_of_eq_of_mem (s := Tᶜ) (fix s i) (sub i)) fun i => away ⟨s, ⟨m, i⟩, rfl⟩)⟩

def letter (D : ℚ) (a : 𝕊) : c.M.X.F := c.M.x (D • c.γ 0) * emb 𝕊 c.M.X.F a

variable (Z Q f) (g : c.𝔾) (l : Filter I) {A : I → Native X} (φ : ∀ i, X'.self.Fn × X'.self.Fn →+* Module.End (A i).R (A i).N) (term : I → ℕ) (δ : ℝ≥0∞) (D : ℚ)

def Ratios (U W : ∀ i, (A i).Sub) : Prop := ∀ᶠ e : ℚ in 𝓝[>] 0, ∀ a : 𝕊, ∀ s ∈ (good Z Q f).sec e, ∀ s' ∈ (good Z Q f).sec e, ∀ r ∈ (good Z Q f).sec (D + e),
  ∀ r' ∈ (good Z Q f).sec (D + e), ‖Robustness.origin c D * fam c a * 𝐥 s - 𝐥 r‖ ≤ e → IsUnit (𝐥 s) → Commute (𝐥 s) (fam c a) →
    𝐥 s' = .map late (c.M.acts.hom g) (𝐥 s) → 𝐥 r' = .map late (c.M.acts.hom g) (𝐥 r) → ∀ᶠ i in l, letI x := (f (c.M.acts.hom g (letter D a)), f (letter D a))
      𝔤 ((U i).map (φ i x)) (W i ⊔ (φ i (x * (seq f s' (term i), seq f s (term i)) - (seq f r' (term i), seq f r (term i)))).range) ≤ δ

abbrev centred (U : ∀ i, (A i).Sub) (i : I) : (A i).Sub := (U i).map (φ i (f (c.M.acts.hom g (letter (-D) 1)), f (letter (-D) 1)))

variable {Z Q f g l φ term δ}

set_option maxHeartbeats 1600000 in
theorem Ratios.follows {r t : ℚ} {U W} (h : Ratios Z Q f g l φ term δ (t - r) U W) (holds : Z.Holds f c.M.X.tower Q) (runs : Tendsto term l late) {F : 𝕊 →ₒ X.F}
    (below : range (emb X.k X.F) ⊆ range (F <| emb (Op (Blur.True.ground c.𝓖).k.lin) 𝕊 ·)) {p p' : X.self.Fn →ₒ 𝔽} (onto : Function.Surjective p ∧ Function.Surjective p')
    (acts : ∀ i s, (A i).y s = φ i (p' s, p s)) (const : ∀ k, p (X.self.embed (emb X.k X.F k)) ∈ X'.self.secs 0)
    (same : ∀ a, p (X.self.embed (F a)) = f (emb 𝕊 c.M.X.F a) ∧ p' (X.self.embed (F a)) = f (c.M.acts.hom g (emb 𝕊 c.M.X.F a))) :
    Follows c F l A δ (t - r) (centred f g φ r U) (centred f g φ t W) := fun ε pos => by
  obtain ⟨ρ, z, half⟩ := exists_rat_btwn (half_pos pos)
  filter_upwards [h, Ioo_mem_nhdsGT (Rat.cast_pos.1 z)] with e h small S ⟨fin, joint⟩ T count
  have := fin.fintype
  obtain ⟨V, cV, on⟩ := exists_sites fin.countable
  obtain ⟨σ, den, unit, off, y, few, clears⟩ := joint _ (count.union cV)
  have le := few
  replace few := few.trans_lt ((Rat.cast_lt.2 small.2).trans half)
  let γ := UltraPower.map late (c.M.acts.hom g)
  have moved {e s} (m : s ∈ (sections c.R).sec e) : γ s ∈ (sections c.R).sec e := (c.act_mem g).2 m
  obtain ⟨s, ms, ls, os⟩ := exists_terms_off holds den off (count.union cV)
  obtain ⟨s', ms', ls', os'⟩ := exists_terms_off holds (moved den) ((OpHom.lies_iff _).2 off) (count.union cV)
  obtain ⟨T₀, out, c₀, lies⟩ := (lies_prod.2 ⟨os, os'⟩ : Lies _ (seq f s, seq f s')).exists_countable
  choose q num dvd using fun a : S => clears a a.2
  choose u mu lu using (holds.exists_good <| num ·)
  choose u' mu' lu' using (holds.exists_good <| moved <| num ·)
  let err (x : c.M.X.F) (s u) : ℕ → 𝔽 := (fun _ => f x) * seq f s - seq f u
  have mk (x s u) : .mk late (err x s u) = UltraPower.map late f (UltraPower.diag late x * 𝐥 s - 𝐥 u) := by
    simp only [err, map_sub, map_mul, Robustness.Bridge.Terms.mk_seq, UltraPower.map_diag]; rfl
  have diag (a : 𝕊) : UltraPower.diag late (letter (c := c) (t - r) a) = Robustness.origin c (t - r) * fam c a := map_mul ..
  obtain ⟨w, dw, nw⟩ := exists_divisors (z := fun a : S => err (letter (t - r) a) s (u a)) (fun a => by rw [mk, diag, ls, lu]; exact map_dvd _ (dvd a))
    (((UltraPower.map late f).rank_map y).trans_lt few)
  obtain ⟨w', dw', nw'⟩ := exists_divisors (z := fun a : S => err (c.M.acts.hom g (letter (t - r) a)) s' (u' a)) (fun a => by
    rw [mk, ← UltraPower.map_diag, diag, ls', lu', ← map_mul, ← map_sub]; exact map_dvd (UltraPower.map late f) (map_dvd γ (dvd a)))
    ((((UltraPower.map late f).comp γ).rank_map y).trans_lt few)
  choose v right using (onto.1 <| w ·)
  choose v' left using (onto.2 <| w' ·)
  choose x first second size using fun n => exists_share X (v' n) (v n)
  refine ⟨T₀, c₀, fun _ m i => out i (.inl m), x ∘ term, (countable_range x).mono (range_comp_subset_range ..), runs.eventually (p := (‖x ·‖ ≤ ε)) ((nw.and nw').mono fun n h => ?_), fun b m => ?_⟩
  · rw [← left, ← right, p.rank_map, p'.rank_map] at h; linarith [size n, h.1, h.2]
  obtain ⟨a, rfl, comm, v, mv, v', mv', eq, near, terms⟩ : ∃ a, F a = b ∧ Commute σ (fam c a) ∧ ∃ v ∈ (good Z Q f).sec (t - r + e), ∃ v' ∈ (good Z Q f).sec (t - r + e), 𝐥 v' = γ (𝐥 v) ∧
      y ∣ Robustness.origin c (t - r) * fam c a * σ - 𝐥 v ∧ ∀ n, w n ∣ err (letter (t - r) a) s v n ∧ w' n ∣ err (c.M.acts.hom g (letter (t - r) a)) s' v' n := by
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, map_zero F, by simp, 0, zero_mem _, 0, zero_mem _, by simp [err, letter]⟩
    | add _ _ _ _ h k =>
      obtain ⟨⟨a, rfl, ca, u, i, u', i', e, p, h⟩, b, rfl, cb, v, j, v', j', e', q, k⟩ := And.intro h k
      refine ⟨a + b, map_add .., map_add (fam c) a b ▸ ca.add_right cb, _, add_mem i j, _, add_mem i' j', by simp only [map_add, e, e'], ?_, fun n => ?_⟩
      · simpa only [map_add, mul_add, add_mul, add_sub_add_comm] using p.add q
      simpa only [err, letter, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, map_add, mul_add, add_mul, add_sub_add_comm] using And.intro ((h n).1.add (k n).1) ((h n).2.add (k n).2)
    | mem _ m =>
    obtain ⟨_, ⟨a, i, rfl⟩, _, ⟨k, fresh, rfl⟩, rfl⟩ := m
    lift a to S using i
    obtain ⟨b, eq : F _ = _⟩ := below ⟨k, rfl⟩
    replace fresh : Lies T₀ᶜ (emb _ 𝕊 b) := (OpHom.lies_iff F).1 (eq ▸ (OpHom.lies_iff _).2 fresh)
    let κ := emb 𝕊 c.M.X.F (emb _ 𝕊 b)
    have fix : c.M.acts.hom g κ = κ := by rw [show κ = _ from c.M.adjoins.tower b, c.M.acts.const]
    let K : Robustness.Bridge.Terms f := ⟨(fun _ => f κ, fam c (emb _ 𝕊 b)), (UltraPower.map_diag ..).symm⟩
    have mem : K ∈ (good Z Q f).sec 0 := ⟨fam_const c b, fun _ _ _ _ _ _ _ _ ℓ _ _ L t => bot_unique (Robustness.Bridge.ultralimit_le (.of_forall fun q =>
      ((ℓ q).eq_zero (Submodule.map_le_iff_le_comap.2 fun ξ m => by simpa only [zero_add, ← eq, (same _).1] using! L.maps (const k) ξ m)).le))⟩
    have commute {z : ℕ → 𝔽} (l : Lies T₀ z) (n) : Commute (z n) (f κ) := ((l.apply n).apart ((OpHom.lies_iff _).2 ((OpHom.lies_iff _).2 fresh)) disjoint_compl_right).commute
    have comm : Commute σ (fam c (emb _ 𝕊 b)) := .of_map (UltraPower.map late f).injective <| by
      rw [← ls, ← Robustness.Bridge.Terms.mk_seq, ← show _ = UltraPower.map late f (fam c (emb _ 𝕊 b)) from Robustness.Bridge.Terms.mk_seq f K]
      exact Commute.map (funext (commute (lies_prod.1 lies).1)) _
    refine ⟨a * emb _ 𝕊 b, by rw [map_mul, eq], map_mul (fam c) .. ▸ (off.apart ((OpHom.lies_iff _).2 (on a a.2)) (disjoint_compl_left.mono_right subset_union_right)).commute.mul_right comm,
      u a * K, add_zero (t - r + e) ▸ (good Z Q f).mul_mem (mu a) mem, u' a * K, add_zero (t - r + e) ▸ (good Z Q f).mul_mem (mu' a) mem, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
    · rw [map_mul, map_mul, map_mul, lu, lu']; exact congrArg _ ((UltraPower.map_diag ..).trans (congrArg _ fix)).symm
    · rw [map_mul, map_mul, lu, ← mul_assoc, comm.symm.right_comm]; exact ((dvd a).mul_right _).trans (dvd_of_eq (sub_mul ..))
    · refine ((dw a n).mul_right (f κ)).trans (dvd_of_eq ((sub_mul ..).trans (congrArg (· - _) (((commute (lies_prod.1 lies).1 n).right_comm _).trans ?_))))
      simp only [letter, κ, Pi.mul_apply, map_mul, mul_assoc]
    refine ((dw' a n).mul_right (f κ)).trans (dvd_of_eq ((sub_mul ..).trans (congrArg (· - _) (((commute (lies_prod.1 lies).2 n).right_comm _).trans ?_))))
    rw [← fix]; simp only [letter, κ, Pi.mul_apply, map_mul, mul_assoc]
  filter_upwards [h a s ms s' ms' v mv v' mv' (ls ▸ near.elim fun _ e => (congrArg _ e).trans_le ((rank_mul_le_left ..).trans le)) (ls ▸ unit) (ls ▸ comm) (ls ▸ ls') eq] with i h
  refine le_trans (le_trans (QuaternionForms.Gauge.mono _ (le_of_eq ?_) ?_) (QuaternionForms.Gauge.map_le _ (φ i (f (c.M.acts.hom g (letter (-t) 1)), f (letter (-t) 1))) ..)) h
  · have : emb 𝕊 c.M.X.F a * letter (-r) 1 = letter (-t) 1 * letter (t - r) a := by
      simp only [letter, map_one, mul_one, ← mul_assoc, ← AddChar.map_add_eq_mul, ← add_smul, neg_add_eq_sub, sub_sub_cancel_left]
      exact (Apart.of_fixed (c.M.scalar _).2).commute.symm
    simp only [← Submodule.map_comp, acts, same, ← Module.End.mul_eq_comp, ← map_mul, Prod.mk_mul_mk, this]
  rw [Submodule.map_sup, ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul, acts]
  have central (p : c.M.X.F →ₒ 𝔽) {w b} (h : w ∣ b) : w ∣ p (letter (-t) 1) * b :=
    (h.mul_right _).trans (dvd_of_eq (Apart.of_fixed fun g => by simp only [letter, map_one, mul_one, ← map_smul p, (c.M.scalar _).2 g]).commute.symm)
  obtain ⟨_, e⟩ := (prod_dvd_iff (x := (p' (x (term i)), p (x (term i)))) (y := (_, _))).2 ⟨central (f.comp (c.M.acts.hom g)) ((left _ ▸ map_dvd p' (first _)).trans (terms (term i)).2),
    central f ((right _ ▸ map_dvd p (second _)).trans (terms (term i)).1)⟩
  exact sup_le_sup_left ((congrArg (fun a => (φ i a).range) e).trans_le (map_mul (φ i) .. ▸ LinearMap.range_comp_le_range ..)) _

end FormsAsCovers.Summit.Far.Halves.Kept
