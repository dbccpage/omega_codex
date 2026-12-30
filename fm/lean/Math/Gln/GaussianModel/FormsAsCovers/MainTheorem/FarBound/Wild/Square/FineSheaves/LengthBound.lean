import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.FreeLatticeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.InteriorLength

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Middle
open QuaternionForms (Gauge)
open Bridge (tendsto_ultralimit₂)
open scoped Grand.Volume ENNReal NNReal

section
variable {ι : Type} {r N k : ℕ} {𝒰 : Ultrafilter ι} {L : ι → Ranks.Stage r} {M : ∀ i, (L i).Mod}

variable (𝒰 k M) in
def breadth : ℝ := limUnder 𝒰 fun i => RamanujanBound.len ((M i).obj (k • (L i).h))

theorem tendsto_breadth (fit : Ranks.IsFit 𝒰 N M) (m : k ∈ Finset.Icc 1 N) : Tendsto (fun i => RamanujanBound.len ((M i).obj (k • (L i).h))) 𝒰 (𝓝 (breadth k 𝒰 M)) :=
  fit.elim fun _ l => Ranks.tendsto_limUnder (fun _ => RamanujanBound.len_nonneg _) (l.mono fun _ l => (l k m).1)

theorem isRank_breadth (m : k ∈ Finset.Icc 1 N) {x : ℝ} (one : |x| = 1) : Ranks.IsRank 𝒰 (L := L) N (x * breadth k 𝒰 ·) := by
  refine ⟨fun {T} e a b => ?_, fun a b => ?_, fun f a b e => ?_⟩
  · rw [show breadth k 𝒰 (T · |>.X₁) = _ from (((tendsto_breadth a m).sub (tendsto_breadth b m)).congr' (e.mono fun i h =>
      sub_eq_of_eq_add (RamanujanBound.len_add _ ((RamanujanBound.GrMod.shortExact_iff _).1 h (k • (L i).h))))).limUnder_eq]
    linarith only
  · rw [← mul_add]; exact congrArg _ (((tendsto_breadth a m).add (tendsto_breadth b m)).congr fun i => (Ranks.len_sum ..).symm).limUnder_eq
  rw [← mul_sub, abs_mul, one, one_mul]
  refine le_of_tendsto ((tendsto_breadth a m).sub (tendsto_breadth b m)).abs (e.mono fun i e => ?_)
  have le := (RamanujanBound.abs_len_sub_le ((f i).app _)).trans ((Finset.single_le_sum (f := fun n => RamanujanBound.isoError ((f i).app (n • (L i).h))) (fun _ _ => RamanujanBound.isoError_nonneg _) m).trans e)
  exact le.trans (le_mul_of_one_le_left ((abs_nonneg _).trans le) (Nat.one_le_cast.2 (by grind)))

theorem gauge_rel {Λ U V W : Type} [Ring Λ] [AddCommGroup U] [Module Λ U] [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (f : U →ₗ[Λ] V) (g : U →ₗ[Λ] W)
    (S : Submodule Λ U) (A B A' B') : G A B ≤ G A ((S ⊓ Submodule.comap g A').map f) + (G A' B' + G ((S ⊓ Submodule.comap g B').map f) B) :=
  (G.triangle ..).trans (add_le_add le_rfl ((G.triangle ..).trans (add_le_add_left (by grw [G.map_le, G.inf_inf, G.eq_zero le_rfl, zero_add, G.comap_le]) _)))

end

variable {P : Type} [Divisors P] {d n N k : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} [Variety.Consts (Legs c.toSetup) X.self.Fn] {far j : Bool} {E : Scene c.toSetup X N far} {T a w τ τ' u u' : ℚ} {m K : ℝ≥0} {U : Input E T m} {S : U.Sheet}
  {δ δ' η ε e r : ℝ} {cell : Set c.𝔾} {B : Formal c.R S.k} {t : Tolerance n L}

set_option maxHeartbeats 1200000 in
theorem alike_mono {M ν g 𝓐} (h : S.Alike M ν j g a w τ δ K η 𝓐) (short : τ' ≤ τ) (le : δ ≤ δ') : S.Alike M ν j g a w τ' δ' K η 𝓐 := by
  replace le := ENNReal.ofReal_le_ofReal le
  obtain ⟨x, good, κ, a, b, e, k⟩ := h.short
  refine ⟨h.finite, ⟨x, good, κ, a, b, e, fun b t m => (k b t (Icc_subset_Icc_right short m)).imp_right (.imp_right (·.trans le))⟩, fun few 𝓣 sub => ?_, h.gen⟩
  obtain ⟨R, graph, x, y, z⟩ := h.relation few 𝓣 (sub.trans (Icc_subset_Icc_right short))
  refine ⟨R, graph, x, fun b t m θ i e => (y b t m θ i e).mono fun _ k => ⟨k.1.trans le, k.2.trans le, k.3.trans le, k.4.trans le⟩, ?_⟩
  intro b t x₁ t' x₂ e x₃ x₀ x₄ x x₅ s x₆ s' x₇ r x₈ r' x₉ y₁ y₂ y₃ y₄ y₅ y₆ y₇
  exact (z b t x₁ t' x₂ e x₃ x₀ x₄ x x₅ s x₆ s' x₇ r x₈ r' x₉ y₁ y₂ y₃ y₄ y₅ y₆ y₇).trans (add_le_add le le_rfl)

set_option maxHeartbeats 800000 in
theorem alike_len {M ν g 𝓐 t} (h : S.Alike M ν j g a w τ δ K η 𝓐) (pos : 0 ≤ a) (mem : t + a ∈ Icc (w + a) τ) (b) : letI x := ν * E.T.len (S.top M (t + a) b) (S.bot M (t + a) b)
    x ≤ .ofReal δ + (Far.Fine.depth U j a t b + .ofReal δ) ∧ Far.Fine.depth U j a t b ≤ .ofReal δ + (x + .ofReal δ) := by
  obtain ⟨R, -, -, near, -⟩ := h.relation countable_empty {t + a} (by simpa using mem)
  obtain ⟨θ, good, lim⟩ : ∃ θ ∈ E.terms.good.sec a, E.terms.limit θ = c.toSetup.Θ a := ⟨_, E.terms.term_mem a _, E.terms.limit_term (c.Θ_mem pos)⟩
  replace near := near b _ (Finset.mem_singleton_self _) θ good lim
  have eq : Far.Fine.depth U j a t b = E.T.len (fun q => (U.row t b q).map (Bridge.onValues E.S E.R U.V q (E.letter θ q))) (U.Z j (t + a) b) := by
    let J := TestsBoundedBy.even.trans TestsBoundedBy.even
    have key := ((U.is_lim b t fun _ => le_rfl).map (S' := (U.lattices b).shadow (a + t)) (φ := (U.ambient b).act (QuaternionForms.move J (Bridge.Terms.lim E.f θ)))
      (g := fun q => Bridge.onValues E.S E.R U.V q (QuaternionForms.move J (Bridge.Terms.seq E.f θ (E.clock.term q.1)))) ⟨good.2 ((U.lattices b).move J) t, fun ξ _ =>
        .trans (congrArg ((U.lattices b).action.hom · _) ((Summit.Transport.hom_move (UltraPower.map Variety.late E.f) J (Bridge.Terms.lim E.f θ)).trans
          (by rw [← Bridge.Terms.mk_seq]; exact Blur.Steady.move_mk ..))) ((U.lattices b).action.hom_far (QuaternionForms.move J <| Bridge.Terms.seq E.f θ ·) ξ)⟩).len (U.is_lim b _ (U.le _ b · |>.1 j))
    rw [add_comm a t, show QuaternionForms.move J (Bridge.Terms.lim E.f θ) = c.toSetup.Θ a from (congrArg (QuaternionForms.move J) lim).trans 
      ((QuaternionForms.exists_move_eq J _).elim fun g e => e.trans ((c.Θ_scalar a).2 g))] at key
    simpa only [J, ← Summit.Transport.move_trans] using! key
  have copies := ENNReal.Tendsto.const_mul (a := ν) (tendsto_ultralimit₂ E.T.𝒰 fun q => E.T.ℓ q (S.top M (t + a) b q) (S.bot M (t + a) b q)) (.inr (by simp))
  replace copies := copies.congr (f₂ := fun q => E.T.ℓ q (.pi univ fun _ : Fin ν => S.top M (t + a) b q) (.pi univ fun _ => S.bot M (t + a) b q)) fun q => by rw [Gauge.pi]; simp
  rw [add_sub_cancel_right] at near
  rw [eq]
  exact ⟨le_of_tendsto_of_tendsto copies (((tendsto_ultralimit₂ ..).add_const _).const_add _) (near.mono fun q k => (gauge_rel ..).trans (add_le_add k.fst (add_le_add le_rfl k.ker'))),
    le_of_tendsto_of_tendsto (tendsto_ultralimit₂ ..) ((copies.add_const _).const_add _) (near.mono fun q k => (gauge_rel ..).trans (add_le_add k.snd (add_le_add le_rfl k.ker)))⟩

theorem rows_shift {ι : Type} [Fintype ι] (S : U.Sheet) (q) (x : ℚ) (A C : Set (Row (Bridge.Terms E.f) S.k ι)) (g) : letI F := S.carrier q
    (F.top (E.ω q) ⟨x, A, C⟩).row g = (F.top (E.ω q) ⟨0, A, C⟩).row (g - (x : ℝ) • E.ω q) ∧ (F.bot (E.ω q) ⟨x, A, C⟩).row g = (F.bot (E.ω q) ⟨0, A, C⟩).row (g - (x : ℝ) • E.ω q) := by
  have span (A : Set (Row (Bridge.Terms E.f) S.k ι)) : ((S.carrier q).span (E.ω q) x A).row g = ((S.carrier q).span (E.ω q) 0 A).row (g - (x : ℝ) • E.ω q) :=
    iSup_congr fun z => iSup_congr fun _ => congrArg (fun g => (((S.carrier q).lat z.src).row g).map _) (by push_cast; module)
  exact ⟨span A, congrArg₂ (· ⊔ ·) (span C) (congrArg (fun g => Submodule.pi univ fun _ : ι => (S.carrier q).nil.row g) (by push_cast; module))⟩

variable [NeZero d]

theorem Spreads.mono (h : Spreads S B j cell u a ε e r { t with τ, δ }) (more : u ≤ u') (short : t.τ ≤ τ) (le : δ ≤ t.δ) : Spreads S B j cell u' a ε e r t :=
  ⟨h.built, ⟨h.fits.1, h.fits.2, fun m => Icc_subset_Icc_right more (h.fits.3 m)⟩, h.src, h.fit, h.le.imp fun _ => .imp_right fun k σ s x y z =>
    k σ s x y fun g m M alike e i => z g m M (alike_mono alike short le) e (Icc_subset_Icc_right more i)⟩

set_option maxHeartbeats 800000 in
theorem Spreads.breadth_le (h : Spreads S B j cell u a ε e r t) (mem : k ∈ Finset.Icc 1 N) (a0 : 0 ≤ a) (δ0 : 0 ≤ t.δ) (ε0 : 0 ≤ ε) (lo : t.w + u ≤ k) (hi : k + a ≤ t.τ) {ℓ : ℝ}
    (slow : ∀ x ∈ Icc 0 u, letI y := Far.Fine.depth U j a (k - x) (E.index k); y ≠ ∞ ∧ |y.toReal - ℓ| + 2 * t.δ ≤ ε) : breadth k E.T.𝒰 (S.reading.mod E.terms B) ≤ r * (ℓ + e) := by
  obtain ⟨ν, ν0, bound⟩ := h.le
  refine le_of_eq_of_le (one_mul _).symm ((bound (fun i M => cond i 1 (-1) * breadth k E.T.𝒰 M) (cond · 1 (-1) * ℓ) (fun i => isRank_breadth mem (by cases i <;> simp)) (by simpa)
    (fun g _ M alike x o i => ?_) true).trans_eq (by simp))
  obtain ⟨⟨fin, slow⟩, up, down⟩ := And.intro (slow x o) (alike_len (t := k - x) alike a0 ⟨by linarith only [lo, o.2], by linarith only [hi, o.1]⟩ (E.index k))
  have short := ne_top_of_le_ne_top (by finiteness) up
  obtain ⟨_, gen, rel⟩ := M
  obtain ⟨_, -, _, -, -, rfl, -⟩ := id alike.short
  have eq : breadth k E.T.𝒰 (Subs.sp (S.reading.top ⟨x - a, gen, rel⟩) (S.reading.bot ⟨x - a, gen, rel⟩)) =
      (E.T.len (S.top ⟨0, gen, rel⟩ (k - x + a) (E.index k)) (S.bot ⟨0, gen, rel⟩ (k - x + a) (E.index k))).toReal :=
    Tendsto.limUnder_eq <| ((ENNReal.tendsto_toReal fun e => short ((congrArg _ e).trans (ENNReal.mul_top (mod_cast ν0.ne')))).comp (tendsto_ultralimit₂ ..)).congr fun q => by
      have fin : (S.reading.top ⟨x - a, gen, rel⟩ q).IsFinite := fun _ => ne_of_eq_of_ne (congrArg (Gauged.gauge · ⊥) (rows_shift S q (x - a) gen rel _).1) (alike.finite q _)
      obtain ⟨top, bot⟩ := rows_shift S q (x - a) gen rel (E.ψ q (k • (E.L q).h))
      rw [show E.ψ q (k • (E.L q).h) - ((x - a : ℚ) : ℝ) • E.ω q = degree E.ω E.base (k - x + a) (E.index k) q by rw [E.eq k mem q]; simp only [degree]; push_cast; module] at top bot
      simp only [Function.comp_apply, E.gauge]
      exact (fin.len_sp_obj_eq_toReal.trans (congrArg _ (congrArg₂ _ top bot))).symm
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal δ0, ENNReal.toReal_mul, ENNReal.toReal_natCast] at up down
  rw [mul_left_comm, ← mul_sub, abs_mul, show |(cond i 1 (-1) : ℝ)| = 1 by cases i <;> simp, one_mul, eq, abs_le]
  constructor <;> linarith only [up, down, abs_le.1 (le_sub_iff_add_le.2 slow)]

theorem Spreads.len_le (h : Spreads S B j cell u a ε e r t) (mem : k ∈ Finset.Icc 1 N) (a0 : 0 ≤ a) (u0 : 0 ≤ u) (δ0 : 0 ≤ t.δ) (r0 : 0 < r) (lo : t.w + u ≤ k) (hi : k + a ≤ t.τ)
    {Λ y z : ℝ} (Λ0 : 0 ≤ Λ) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (small : Λ * u + y + 2 * z + 2 * t.δ ≤ ε)
    (slow : ∀ x ∈ Icc (k - u) k, ∀ x' ∈ Icc (k - u) k, letI ℓ x := Far.Fine.depth U j a x (E.index k)
      ℓ x ≤ .ofReal Λ + 2 * .ofReal z ∧ ℓ x ≤ ℓ x' + (.ofReal (Λ * |(x - x' : ℝ)| + y) + 2 * .ofReal z)) :
    ∀ᶠ q in E.T.𝒰, RamanujanBound.len ((S.reading.mod E.terms B q).obj (k • (E.L q).h)) ≤ r * (Λ + 2 * z + e + 1) := by
  have top : (k : ℚ) ∈ Icc (k - u) k := ⟨sub_le_self _ u0, le_rfl⟩
  have fin {x} (m : x ∈ Icc (k - u) k) := ne_top_of_le_ne_top (by finiteness) (slow x m x m).1
  have near {x x'} (m : x ∈ Icc (k - u) k) (m' : x' ∈ Icc (k - u) k) :
      (Far.Fine.depth U j a x (E.index k)).toReal - (Far.Fine.depth U j a x' (E.index k)).toReal ≤ ε - 2 * t.δ := by
    have le := ENNReal.toReal_le_add (slow x m x' m').2 (fin m') (by finiteness)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal z0, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at le
    have : |x - x'| ≤ u := abs_sub_le_iff.2 ⟨by linarith only [m.2, m'.1], by linarith only [m.1, m'.2]⟩
    linarith only [le, small, mul_le_mul_of_nonneg_left (show |(x - x' : ℝ)| ≤ u from mod_cast this) Λ0]
  have le := ENNReal.toReal_le_add (slow _ top _ top).1 (by finiteness) (by finiteness)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal z0, ENNReal.toReal_ofReal Λ0, ENNReal.toReal_ofNat] at le
  refine (tendsto_breadth h.fit mem).eventually_le_const ((h.breadth_le mem a0 δ0 (le_trans (by positivity) small) lo hi fun x o =>
    have m : k - x ∈ Icc (k - u) k := ⟨sub_le_sub_left o.2 _, sub_le_self _ o.1⟩
    ⟨fin m, le_sub_iff_add_le.1 (abs_sub_le_iff.2 ⟨near m top, near top m⟩)⟩).trans_lt (mul_lt_mul_of_pos_left (by linarith only [le]) r0))

end FormsAsCovers.Summit.Robustness.Whole
