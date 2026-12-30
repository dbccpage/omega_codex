import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardNullExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GoodPrimeCuspForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.FibreTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.HeckeRecurrence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open Filter Topology NumberField Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves
open Grand (Exponent HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsGauss)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Tests.Hecke (Good)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Bound.Flat (Values)
open Period.Local (euler)
open Far.Prime (IsNullUpToNormCost SatisfiesHeckeRecurrence₂ IsWord)
open Summit.Boundary (Covers Clipped)

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {G : Good n N}
  {pr : P → Graph.Pair n} {X : Summit.Model P d} {H : (convex P).Convex} {Φ Ψ : Operator P} {a b : ℝ} {Z W : P → ℝ}

set_option quotPrecheck false
local notation "𝐒" => special pr G.v

theorem points_le {Y : X.Over} {V : Values} {h : Deg H} {k : ℕ} {c t} {L : List (P → ℝ)} (am : Transport.IsAmple (Y.all.rich H) h)
    (dom : Transport.Dom (Y.all.rich H) (c • h) (Y.all.axes H).h) (lines : ∀ υ ∈ L, ∃ g : Deg H, g.1 = (k : ℝ) • (υ ⊔ 0) ∧ Transport.Dom (Y.all.rich H) h g) :
    letI T := (Y.all.cox H).sheaves (Y.all.regular H) V.R; T.IsTest (T.LiesOn Z) a t → T.Additive (T.LiesOn Z) (T.op (Summit.Hecke.points k L) t) ∧ ∀ E, T.LiesOn Z (ob E) →
      |T.op (Summit.Hecke.points k L) t (ob E)| ≤ (Prime.dominatedPointCostConstant d / 2) ^ L.length * Transport.cost d c * a * Transport.size h E := fun test => by
  let T := Summit.Hecke.resize V.R (Y.all.cox H) (Y.all.regular H) rfl am
  have mass E : T.mass (ob E) = Transport.size h E := Summit.Hecke.size_out
  suffices T.IsTest (T.LiesOn Z) ((Prime.dominatedPointCostConstant d / 2) ^ L.length * Transport.cost d c * a) (T.op (Summit.Hecke.points k L) t) from
    ⟨this.1, fun E m => mass E ▸ this.le (M := ob E) m⟩
  rw [show Prime.dominatedPointCostConstant d / 2 = T.price 1 by simp [(price_exists_degreeNormBound_eq_pow (Cox.const d 0)).choose_spec T rfl, Prime.dominatedPointCostConstant], mul_assoc]
  induction L with
  | nil =>
    rw [Summit.Hecke.points, List.map_nil, List.prod_nil, map_one, List.length_nil, pow_zero, one_mul, mul_comm]
    exact ⟨test.1, mul_nonneg test.2 (Transport.cost_twist_constant_pos ..).le, fun m => (test.le m).trans <|
      (mul_le_mul_of_nonneg_left ((Transport.size_polar _).ge.trans (Transport.size_le am.nef dom _)) test.2).trans (mul_assoc ..).ge⟩
  | cons υ l old =>
    obtain ⟨⟨g, e, k⟩, rest⟩ := List.forall_mem_cons.1 lines
    rw [Summit.Hecke.points, List.map_cons, List.prod_cons, op_mul, List.length_cons, pow_succ', mul_assoc, ← e]
    rw [← one_smul ℝ h] at k
    exact (thick_liesOn Z).isTest_X (old rest) le_rfl ⟨⟨_, k.1, rfl⟩, _, k.2, rfl⟩

variable (G pr X H Φ a W) in
def IsFaintPlusBounded (σ : Finset (Option ℝ)) : Prop := ∀ (Y : X.Over) ⦃c χ⦄, AreTestsOfNorm Y H 𝐒 c χ →
  ∃ δ s b, AreTestsOfNorm Y H 𝐒 b δ ∧ AreTestsOfNorm Y H 𝐒 (a * c) s ∧ (∀ R : ModelReadings Y H 𝐒, δ ∈ faint G pr σ R) ∧
    ∀ V M, letI T := (Y.all.cox H).sheaves (Y.all.regular H) (Values.R V); T.LiesOn 𝐒 M → T.LiesOn W M → Φ T (χ V) M = δ V M + s V M

theorem IsFaintPlusBounded.mono {σ} (h : IsFaintPlusBounded G pr X H Φ a W σ) (l : a ≤ b) : IsFaintPlusBounded G pr X H Φ b W σ := fun Y _ _ t =>
  let ⟨δ, s, _, x, y, k⟩ := h Y t; ⟨δ, s, _, x, fun V => (y V).of_le (mul_le_mul_of_nonneg_right l (t V).nonneg), k⟩

variable (X) in
theorem polars_bounded (m : Φ ∈ bounded d Z) : ∀ᶠ H in polars P, ∀ (Y : X.Over) ⦃c χ⦄, AreTestsOfNorm Y H Z c χ → ∃ a, AreTestsOfNorm Y H Z a fun V => Φ _ (χ V) := by
  obtain ⟨H₀, cv, norm⟩ := m
  choose b norm using fun R : ℕ => norm H₀ (by simpa using! Divisors.unit_mem (zero_mem _)) (R + 1) (by simp)
  exact (polars_above (Space.mem_div cv) norm X).mono fun H ⟨_, k⟩ Y _ _ t => ⟨_, fun V => k Y V (t V)⟩

variable (X) in
theorem polars_exceed (cv : IsConvex W) : ∀ᶠ U in polars P, ∃ R ≥ 1, ∀ ⦃p : Sheaves P → Prop⦄, (∀ᶠ T in above d W R, p T) →
    ∀ᶠ H in polars P, IsConvex (H.1 - U.1) → ∀ (Y : X.Over) (V : Values), p ((Y.all.cox H).sheaves (Y.all.regular H) V.R) := by
  have mem := polars_mem (Space.mem_div (Y := convex P) cv)
  refine mem.mono fun U ⟨c, dom⟩ => ⟨c ⊔ 1, le_sup_right, fun p k => ?_⟩
  filter_upwards [mem, polars_all (eventually_inf_principal.1 k) X] with H m k above Y V
  refine k Y V ⟨Submodule.span_le.2 (by rintro _ ⟨g, c, rfl⟩; exact Space.mem_div c), (c ⊔ 1 : ℝ) • (Y.all.axes H).h - ⟨W, m⟩, ?_, rfl⟩
  change (c ⊔ 1 : ℝ) • H.1 - W ∈ (convex P).Convex
  convert add_mem (add_mem dom.2 ((convex P).Convex.smul_mem (sub_nonneg.2 (le_max_left c 1)) U.2)) ((convex P).Convex.smul_mem (zero_le_one.trans (le_max_right c 1)) above) using 1
  module

section

variable {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {s : ℝ} {l : List ((P → Graph.Pair n) × ℂ)} (tame : Cusp.IsTame N φ) (cut : IsCutoff s ρ)
include tame cut

omit [IsGauss (Fld n)] in
theorem exists_word (h : ∀ x ∈ l, IsSpecial Z N x.1) : ∃ w : List (_ × (Global.Lattices n N → ℝ)), IsWord Z w ∧ Prime.word Z w = weightTestProduct N φ l Z ρ :=
  ⟨l.map fun x => (x.1, weightOf N (x.2 • φ) ρ), List.forall_mem_map.2 fun x m => ⟨h x m, _, cut.isShort (tame_smul tame _)⟩, by funext T χ; simp [Prime.word, weightTestProduct, List.foldr_map]⟩

omit [IsGauss (Fld n)] in
theorem cost_weightTestProduct_append_bound {𝓣 𝒩} {r : ℝ} (null : Prime.AreNull Z 𝒩 d) (pos : 0 ≤ a) (h : ∀ x ∈ l, IsSpecial Z N x.1 ∧ ‖x.2‖ ≤ r) {k} (special : ∀ x ∈ k, IsSpecial Z N (Prod.fst x))
    (all : ∀ m, m.map Prod.fst = l.map Prod.fst → (∀ x ∈ m, x.2 ∈ ({1, .I} : Finset ℂ)) → IsNullUpToNormCost Z 𝓣 𝒩 (weightTestProduct N φ (k ++ m) Z ρ) a) :
    IsNullUpToNormCost Z 𝓣 𝒩 (weightTestProduct N φ (k ++ l) Z ρ) ((2 * r) ^ l.length * a) := by
  induction l generalizing k with
  | nil => simpa using all [] rfl nofun
  | cons x l old =>
  obtain ⟨⟨z, le⟩, rest⟩ := List.forall_mem_cons.1 h
  have r0 := (norm_nonneg _).trans le
  have each (c) (mem : c ∈ ({1, .I} : Finset ℂ)) (t : ℝ) : IsNullUpToNormCost Z 𝓣 𝒩 (t • weightTestProduct N φ (k ++ [(x.1, c)] ++ l) Z ρ) (|t| * ((2 * r) ^ l.length * a)) :=
    let ⟨Ψ, m, norm⟩ := old rest (k := k ++ [(x.1, c)]) (List.forall_mem_append.2 ⟨special, List.forall_mem_singleton.2 z⟩) fun m e h =>
      (List.append_assoc k _ m).symm ▸ all ((x.1, c) :: m) (congrArg (x.1 :: ·) e) (List.forall_mem_cons.2 ⟨mem, h⟩)
    ⟨_, smul_sub t _ Ψ ▸ 𝒩.smul_mem t m, hasNorm_smul norm t⟩
  refine ((cost_test_bound_add (each 1 (by simp) x.2.re) (each .I (by simp) x.2.im)).of_sub (null ?_)).mono
    (by grw [Complex.abs_re_le_norm, Complex.abs_im_le_norm, le, List.length_cons]; exact le_of_eq (by ring))
  have loc {l} (h : ∀ x ∈ l, IsSpecial Z N (Prod.fst x)) : IsLocal Z d (weightTestProduct N φ l Z ρ) := let ⟨_, w, e⟩ := exists_word tame cut h; e ▸ w.isLocal
  have short (c : ℂ) := cut.isShort (tame_smul tame c)
  filter_upwards [(loc special).linear, (loc special).congr z.1.div, (loc (rest · · |>.1)).bound, z.linear (d := d) (short 1) (short .I) x.2.re x.2.im,
    (z.isLocal (d := d) (short 1)).bound, (z.isLocal (d := d) (short .I)).bound, (z.isLocal (d := d) (short x.2)).bound] with T linear congr ⟨_, t⟩ sum ⟨_, one⟩ ⟨_, two⟩ ⟨_, both⟩ _ χ test M on
  replace t := t test
  have weight : weightOf (n := n) N (x.2 • φ) ρ = x.2.re • weightOf N ((1 : ℂ) • φ) ρ + x.2.im • weightOf N (Complex.I • φ) ρ := by
    have value (c : ℂ) (y : Global.Lattices n N) : Cusp.value N (c • φ) y = c * Cusp.value N φ y := by
      simpa [Cusp.value, Function.comp_def, Pi.zero_def] using (Function.apply_extend (c * ·) (Cusp.lattice N) (g := (φ ·⁻¹)) 0 y).symm
    ext; simp [weightOf, Cusp.weight, value, -Complex.ofReal_mul]; ring
  have := (congr (both t) (((one t).smul x.2.re).add ((two t).smul x.2.im)) (fun M m _ => weight ▸ sum t M m) M on on).trans (linear (one t) (two t) _ _ M on)
  simpa only [weightTestProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.foldr_append, List.foldr_cons, List.foldr_nil] using this

end

variable (fam : IsFamily pr) (rank : 2 ≤ frank n)
include fam rank

theorem recurs_factor {pr' : P → Graph.Pair n} (e : ∀ p, (pr p).det = (pr' p).det) {φ α ρ} {g : Polynomial ℝ} (tame : Cusp.IsTame N φ) (satake : RamanujanBound.Statement.HasSatake G.v φ α)
    (cut : IsCutoff 0 ρ) (dvd : ∏ i, (.X - .C (α i)) ∣ g.map Complex.ofRealHom) (s) : SatisfiesHeckeRecurrence₂ (special pr' G.v) (fading d pr' G) N φ ρ pr g (Real.log G.v.asIdeal.absNorm) s :=
  have k := vanishingSubmodule_congr (d := d) (G := G) e; k.1 ▸ k.2 ▸ recurs fam rank tame satake cut dvd s

variable (X) in
theorem small_test_of_null (null : Ψ ∈ fading d pr G) : ∀ᶠ σ in atTop, ∀ᶠ H in polars P, ∀ ⦃Φ W a⦄, ∀ ε > 0, (∀ (Y : X.Over) ⦃c χ⦄, AreTestsOfNorm Y H 𝐒 c χ →
    (∃ b, AreTestsOfNorm Y H 𝐒 b fun V => Ψ _ (χ V)) ∧ ∀ V : Values, letI T := (Y.all.cox H).sheaves (Y.all.regular H) V.R
      ∃ s, T.IsTest (T.LiesOn 𝐒) (a * c) s ∧ ∀ M, T.LiesOn 𝐒 M → T.LiesOn W M → (Φ - Ψ) T (χ V) M = s M) → IsFaintPlusBounded G pr X H Φ (a + ε) W σ := by
  refine (exists_faint fam rank null).mono fun _ h => (h X).mono fun H h Φ W a ε p clip Y c χ test => ?_
  obtain ⟨⟨s, t, k⟩, ⟨_, bound⟩, clip⟩ := And.intro (h ε p Y test) (clip Y test)
  choose s' t' e using clip
  exact ⟨_, s' + s, _, fun V => by simpa only [neg_one_smul, ← sub_eq_add_neg] using! (bound V).add ((t V).smul (-1)), fun V => ((t' V).add (t V)).of_le (add_mul ..).ge, k,
    fun V M x y => by simp [← e V M x y]⟩

variable (X) in
theorem cost_eventually_small_test_of_bound (cv : IsConvex W) (bound : Φ ∈ bounded d 𝐒) (h : IsNullUpToNormCost 𝐒 (theories P d ⊓ 𝓟 {T | T.H - W ∈ T.Nef}) (fading d pr G) Φ a) :
    ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - W) → IsFaintPlusBounded G pr X H Φ (a + 1) 𝐒 σ := by
  obtain ⟨Ψ, null, norm⟩ := h
  refine (small_test_of_null X fam rank null).mono fun σ h => ?_
  filter_upwards [h, polars_all (eventually_inf_principal.1 norm) X, polars_mem (Space.mem_div (Y := convex P) cv), polars_bounded X bound] with H h norm mem bound above
  refine h 1 one_pos fun Y c χ test => ?_
  have t V := norm Y V ⟨(Y.all.axes H).h - ⟨W, mem⟩, above, rfl⟩ (test V)
  obtain ⟨_, bound⟩ := bound Y test
  exact ⟨⟨_, fun V => by simpa only [neg_one_smul, ← sub_eq_add_neg] using! (bound V).add ((t V).smul (-1))⟩, fun V => ⟨_, t V, by simp⟩⟩

variable (X) in
theorem exists_far_bound_pow {Q : Type} [Divisors Q] {pr₀ : Q → Graph.Pair n} {φ α ρ} {maps : List (P → Q)} (fam₀ : IsFamily pr₀) (tame : Cusp.IsTame N φ)
    (satake : RamanujanBound.Statement.HasSatake G.v φ α) (cut : IsCutoff 0 ρ) (tempered : ∀ i : Fin (frank n), ‖α i‖ ≤ 1)
    (each : ∀ π ∈ maps, Exact.Pulls π ∧ IsFamily (pr₀ ∘ π) ∧ ∀ p, (pr₀ (π p)).det = (pr p).det) : ∃ W, IsConvex W ∧ ∃ e : ℕ, ∃ C ≥ 0, ∀ s ≥ 0, ∀ ⦃r l⦄,
      (∀ x ∈ l, ‖Prod.snd x‖ ≤ r ∧ ∃ π ∈ maps, x.1 = pr₀ ∘ π) → ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - W) →
        IsFaintPlusBounded G pr X H (weightTestProduct N φ l 𝐒 (cutoffAt n ρ s)) ((2 * r) ^ l.length * (C * (s + 1) ^ e) ^ l.length + 1) 𝐒 σ := by
  obtain ⟨⟨g, temp, dvd⟩, U, cU, cost⟩ := And.intro (Prime.exists_tempered tempered) (Prime.cost_exists_null_upTo_power_norm N fam₀ rank)
  obtain ⟨C, C0, cost⟩ := cost d tame cut temp {1, .I} _ (Real.log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm G.v))) 1 le_rfl
  have sum {k} (sub : k ⊆ maps) : IsConvex (k.map (U ∘ ·)).sum := list_sum_mem (S := (convex P).Convex) (List.forall_mem_map.2 fun π m => (each π (sub m)).1 cU)
  refine ⟨_, sum (.refl _), g.natDegree, C, C0, fun s s0 r l h => ?_⟩
  have special {π} (m : π ∈ maps) : IsSpecial 𝐒 N (pr₀ ∘ π) := (vanishingSubmodule_congr (d := d) (G := G) (each π m).2.2).1 ▸ isSpecial (each π m).2.1 rank G.not_mem
  have sp (x) (m : x ∈ l) : IsSpecial 𝐒 N x.1 := let ⟨_, _, i, e⟩ := h x m; e ▸ special i
  obtain ⟨w, is, eq⟩ := exists_word tame (cut.cutoffAt (n := n) s) sp
  refine cost_eventually_small_test_of_bound X fam rank (sum (.refl _)) (eq ▸ bounded_word is)
    (cost_weightTestProduct_append_bound (k := []) tame (cut.cutoffAt s) areNull_fading (by positivity) (fun x m => ⟨sp x m, (h x m).1⟩) nofun fun k e two => ?_)
  rw [show l.length = k.length by simpa using congrArg List.length e.symm]
  refine cost inf_le_left areNull_fading s s0 fun x m => ?_
  obtain ⟨y, i, same⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
  obtain ⟨-, π, i, eq⟩ := h y i
  rw [← same, eq]
  refine ⟨two x m, special i, recurs_factor (each π i).2.1 rank (each π i).2.2 (tame_smul tame _) (satake_smul satake _) cut dvd s, π, (each π i).1, rfl, ?_⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem i
  exact eventually_inf_principal.2 ((eventually_theories_of_rich (Space.eventually_nef (Y := whole P) (sum (k := a ++ b) (by simp)))).mono fun T a (b : T.H - _ ∈ T.Nef) =>
    Set.mem_of_eq_of_mem (by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; module) (add_mem a b))

set_option maxHeartbeats 800000 in
theorem exists_boundary_cover_small_test {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {τ s : ℝ} {g : Polynomial ℝ} {l : List ((P → Graph.Pair n) × ℂ)} {v : _ → P → ℝ}
    {B : (convex P).Convex} {π : P → P} (tame : Cusp.IsTame N φ) (cut : IsCutoff 0 ρ) (τ0 : 0 < τ) (g0 : g ≠ 0) (neg : X.Negligible B.1 0) (pulls : Exact.Pulls π)
    (less : ∀ p, Grand.Limit.majorant (π p) ≤ Grand.Limit.majorant p) (keeps : ∀ x ∈ l, ∀ p, x.1 (π p) = x.1 p)
    (h : ∀ x ∈ l, IsFamily x.1 ∧ (∀ p, (x.1 p).det = (pr p).det) ∧ Summit.Boundary.IsSolid X B (v x) x.1 ∧ SatisfiesHeckeRecurrence₂ 𝐒 (fading d pr G) N (x.2 • φ) ρ x.1 g τ s) :
    ∀ᶠ U in polars P, ∀ ε > 0, ∀ δ > 0, ∃ S, Covers X B (l.map v).sum δ S ∧ ∀ D ∈ S, (∃ E : P → ℝ, D = E ∘ π) ∧
      ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - U.1) → IsFaintPlusBounded G pr X H (weightTestProduct N φ l 𝐒 (cutoffAt n ρ s)) ε D σ := by
  have short (a : ℂ) (s) : ∃ σ, IsShort (weightOf N (a • φ) (cutoffAt n ρ s)) σ := ⟨_, (cut.cutoffAt s).isShort (tame_smul tame a)⟩
  have sp x (m : x ∈ l) : IsSpecial 𝐒 N x.1 := (vanishingSubmodule_congr (d := d) (G := G) (h x m).2.1).1 ▸ isSpecial (h x m).1 rank G.not_mem
  have words {k} (sub : k ⊆ l) := exists_word tame (cut.cutoffAt (n := n) s) fun x (m : x ∈ k) => sp x (sub m)
  let good (U : (convex P).Convex) (ε u δ) := ∃ S, Covers X B u δ S ∧ ∀ D ∈ S, (∃ E : P → ℝ, D = E ∘ π) ∧
    ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - U.1) → IsFaintPlusBounded G pr X H (weightTestProduct N φ l 𝐒 (cutoffAt n ρ s)) ε D σ
  have add {U ε u u' δ δ'} : good U ε u δ → good U ε u' δ' → good U ε (u + u') (δ + δ') := fun ⟨_, a, b⟩ ⟨_, x, y⟩ => ⟨_, a.add x, List.forall_mem_append.2 ⟨b, y⟩⟩
  have mono {U ε u u' δ δ'} (h : good U ε u δ) (a : u' ≤ u) (b : δ ≤ δ') : good U ε u' δ' := h.imp fun _ => .imp_left (·.mono a b)
  have zero {U ε} : good U ε 0 0 := ⟨[], ⟨by simp, 0, zero_mem _, le_rfl, neg, by simp⟩, nofun⟩
  suffices each : ∀ x ∈ l, ∀ᶠ U in polars P, ∀ ε > 0, ∀ δ > 0, good U ε (v x) δ from (l.finite_toSet.eventually_all.2 each).mono fun U each ε p =>
    List.sum_induction (fun u => ∀ δ > 0, good U ε u δ) (fun _ _ h k δ p => mono (add (h _ (half_pos p)) (k _ (half_pos p))) le_rfl (add_halves δ).le)
      (fun _ p => mono zero le_rfl p.le) (List.forall_mem_map.2 (each · · ε p))
  intro x m
  obtain ⟨fx, det, ⟨toric, base⟩, recurs⟩ := h x m
  have z := sp x m
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  obtain ⟨w, is, eq⟩ := words (k := a ++ b) (by simp)
  obtain ⟨⟨a', ia, ea⟩, b', ib, eb⟩ := And.intro (words (k := a) (by simp)) (words (k := b) (by simp))
  obtain ⟨q, one, rapid⟩ := Box.isRapid (tame_smul tame x.2) (ψ := fun y => ρ (s + y)) (by have := cut.1.continuous; fun_prop)
    (.intro (isCompact_closedBall (-s) (1 / 4)) fun y o => by_contra fun k => o (by simpa [Real.dist_eq, add_comm] using cut.2 (Complex.ofReal_ne_zero.1 k))) τ0
  replace rapid : FormsAsCovers.Boundary.Good.IsRapid q fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ)) := by
    convert Summit.Boundary.isRapid_exp rapid (-((frank n - 1) / 2 * s)) (-((frank n - 1) / 2 * τ)) using 3 with j y
    refine .trans ?_ (congrFun (Summit.Boundary.weight_smul _ _ _) y)
    unfold weightOf
    congr 1; funext σ
    simp only [cutoffAt, ← Complex.ofReal_mul, mul_assoc (ρ _), ← Real.exp_add]; ring_nf
  obtain ⟨G₀, cv, e, parts⟩ := Summit.Boundary.exists_parts_over d fx z (fun p q => ((x.1 p).chain.fieldMirror_z.symm.trans (Graph.z_eq_of_fieldAnomaly (x.1 p).second).symm).trans (by
    simpa only [det, Grand.Chain.fieldMirror_z] using (on_special fam rank q).1.2)) one rapid (fun _ => short ..) g0
  obtain ⟨H₀, cH, norm⟩ := bounded_word (d := d) is
  filter_upwards [polars_exceed X cv, polars_exceed X cH] with U ⟨R, R1, nef⟩ ⟨R', R2, others⟩ ε ε0 δ δ0
  obtain ⟨A, norm⟩ := norm H₀ (by simpa using! Divisors.unit_mem (zero_mem _)) R' R2
  have unit (ψ) {δ} (δ0 : 0 < δ) : good U ε (fun p => |(x.1 p).chain.val ψ|) δ := by
    obtain ⟨θ, p, narrow, small⟩ : ∃ θ > 0, θ ≤ δ ∧ (|R ^ e * A| + 1) * θ ≤ ε :=
      let ⟨θ, p, l⟩ := exists_pos_mul_lt ε0 (|R ^ e * A| + 1); ⟨δ ⊓ θ, lt_min δ0 p, inf_le_left, by grw [min_le_right, l]⟩
    obtain ⟨ψ', same⟩ : ∃ ψ', ∀ c : Grand.Chain n, (Tube.view c 1).val ψ' = c.val ψ :=
      have k (γ : GL (Fin n) Grand.𝔸) : ∃ ψ', ∀ c : Grand.Chain n, (γ • c).val ψ' = c.val ψ := ⟨γ • ψ, fun c => by rw [Grand.Chain.smul_val, inv_smul_smul]⟩; k _
    obtain ⟨E, le, k⟩ := parts ψ' 0 θ p
    have div (i) : E i ∘ π ∈ (whole P).Div := pulls.div (k i).1
    choose V mem Ψ span clip using fun i => (k i).2 π (fun p => ⟨keeps x m p, by simp only [special, leg, leg', Pi.inf_apply, ← det, keeps x m]⟩) (div i)
    have sum : ∑ i, V i ∈ Summit.Boundary.base x.1 := sum_mem fun i _ => mem i
    have cv {V} := Summit.Boundary.base_convex fx (V := V)
    refine ⟨.ofFn fun i => (E i ∘ π - V i) ⊔ 0, ⟨List.forall_mem_ofFn_iff.2 fun i => ⟨le_sup_right,
      Space.sup_div (Y := whole P) (sub_mem (div i) (Space.mem_div (Y := whole P) (cv (mem i)).1)) (zero_mem _)⟩,
      _, Space.mem_div (Y := convex P) (cv sum).1, (cv sum).2, base _ sum, fun q => ?_⟩, List.forall_mem_ofFn_iff.2 fun i =>
      ⟨⟨(E i - V i) ⊔ 0, funext fun q => congrArg (fun a => max (E i (π q) - a) 0) (Summit.Boundary.base_congr (mem i) (keeps x m q).symm)⟩, ?_⟩⟩
    · simp only [List.sum_ofFn, Pi.add_apply, Finset.sum_apply, Pi.sup_apply, ← same]
      grw [← keeps x m q, le, less, X.le_weak, mul_le_mul_of_nonneg_right narrow (X.weak_pos q).le, ← Finset.sum_le_sum fun i _ => le_max_left ((E i ∘ π - V i) q) _]; simp
    replace clip := (clip i).mono (D' := (E i ∘ π - V i) ⊔ 0) (by simp +contextual [le_of_lt]) le_rfl
    obtain ⟨null, bound⟩ := (Submodule.span_le (p := (fading d pr G ⊓ bounded d 𝐒).comap (Summit.Hecke.after (Prime.word 𝐒 w)))).2 (Set.range_subset_iff.2 fun j =>
      have e : Summit.Hecke.after (Prime.word 𝐒 w) (Summit.Boundary.recurrence 𝐒 x.1 (fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ))) g j) =
          ∑ e ∈ g.support, g.coeff e • Prime.word 𝐒 ((x.1, weightOf N (x.2 • φ) (cutoffAt n ρ (s + (j + e) * τ))) :: w) := by
        funext T χ; simp [Summit.Boundary.recurrence, Prime.word, Summit.Hecke.after]
      Submodule.mem_comap.2 (e ▸ Submodule.mem_inf.2
        ⟨recurs j w is, sum_mem fun _ _ => Submodule.smul_mem _ _ (bounded_word (List.forall_mem_cons.2 ⟨⟨z, short ..⟩, is⟩))⟩)) (span i)
    refine (small_test_of_null X fam rank null).mono fun σ main => ?_
    filter_upwards [main, nef (eventually_inf_principal.2 (Eventually.mono clip fun T k m => k R R1 m.2)), others norm, polars_all (z.comm (short x.2 s).choose_spec (ia.isLocal (d := d))) X,
      polars_bounded X (bounded_word ib), polars_bounded X bound] with H main clip norm comm t bound above
    refine (main (a := |R ^ e * A| * θ) θ p fun Y c χ test => .intro (bound Y test) fun V => (clip above Y V (norm above Y V (test V))).imp fun _ =>
      .imp (·.of_le (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (R ^ e * A)) (mul_nonneg p.le (test V).nonneg)]))
        fun e M on y => .trans (sub_left_inj.2 ?_) (e M on y)).mono (by rwa [← add_one_mul])
    simpa [eq, ea, eb, weightTestProduct] using (comm Y V ((t Y test).choose_spec V) M on).symm
  obtain ⟨k, ψ, u, du, u0, nu, le⟩ := toric _ (half_pos δ0)
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos δ0) k
  refine mono (add (u := (δ / 2) • X.weak + u) (δ := δ / 2) ⟨[], ⟨by simp, u, du, u0, nu, by simp⟩, nofun⟩ (Finset.sum_hom_rel (s := .univ) (r := good U ε) zero
    fun i _ _ => add (unit (ψ i) θ0))) (fun p => (le p).trans_eq ?_) (by simp; linarith)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; ring

end FormsAsCovers.Summit.Far.Wild
