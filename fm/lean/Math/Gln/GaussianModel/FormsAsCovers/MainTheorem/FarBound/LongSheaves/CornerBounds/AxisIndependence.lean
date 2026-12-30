import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory RamanujanBound Transport QuaternionForms GaussianFoundations GaussianFoundations.Laurent Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open GaussianFoundations.TestsBoundedBy (even)
open _root_.FormsAsCovers.Summit.Diagonal.Pairing
open Grand.Limit (Divisors)
open Grand.Variety (Consts Serves)
open FormsAsCovers.Bound.Flat (Values)
open GenericFibreTheory.Rational (Spaces)
open Lift (huge lean)
open scoped NNReal

open Robustness.Ranks (koszulHomologyLength₃)
open Double (defect_eq_mul_of_rank_eq_mul len_of_ranks)

section
variable {K Φ V N P : Type} [OpField K] [OpField Φ] [Consts K Φ] [Fintype V] {Λ Λ' : Degrees K Φ} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱}
  {y : Bool → Module.End 𝒱.R N} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} {deg : V → Deg H} {g : Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}

theorem coords_axesOf (am : IsAmple (X.self.all.rich H) g) {x : Fin (d + 1) → Subring.center X.self.Ring} (mem : ∀ i, (x i).1 ∈ X.self.all.sec g) :
    coords (axesOf am x) = (⟨_, Diagonal.PartialClassEmbedding.fn_central <| x ·⟩) := funext fun i => Subtype.ext (congrArg X.self.fn (Tests.Filtration.value_of (g := g) (mem i)))

variable {P' ι M : Type} [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d' n' k r : ℕ} [NeZero d'] {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex}
  {L : Levels f.lines H H'} [AddCommGroup M] [Module 𝒱.R M] {deg' : V → Deg H} {G : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {h : Deg H'} {m η e : ℝ≥0}

theorem IsUnder.sound_at {σ : Ray n deg (L.fits.mid L.h) F} {ρ : Ray n' deg' (L.fits.mid h) G} (under : IsUnder 0 W W y σ φ k ρ (-(r + 2))) (long : 2 * r + d + 4 ≤ k) 
    {x : Fin (d + 1) → Subring.center X.self.Ring} (mem : ∀ i, (x i).1 ∈ X.self.all.sec (L.fits.mid h))
    {S : Sheet M X H 𝒱} {𝒰 ξ} (c : Codes ρ φ W 𝒰 ξ k e (W.hi.map (y false)) (W.hi.map (y true) ⊔ W.hi.map (y false)) S) (am : IsAmple (X.self.all.rich H) (L.fits.mid h))
    (fair : ∀ j ∈ Icc 2 (2 * r + 2 : ℤ), koszulHomologyLength₃ (axesOf am x) S.mod.ground (j • L.fits.mid h) ≤ η ∧ len (S.mod.obj (j • L.fits.mid h)) ≤ m)
    (dead : ∀ x ∈ L.kill, ActsByAnnihilator L.fits F (actingElements φ W y) {x | W.hi ≤ W.lo.comap (φ x)} x) :
    IsSound L (L.fits.mid L.h - L.fits.mid h) σ φ W y r (m + 4 * e) (η + rayRowConstant d * (4 * e)) := by
  have wide : IsAmple (X.self.all.rich H) _ := L.fits.ample (Y := X.self) L.ample
  have more i : (x i).1 ∈ X.self.all.sec (L.fits.mid L.h) := X.self.sec_le under.le (mem i)
  refine ⟨under.big, sub_nonneg.2 under.le, dead, axesOf wide x, rfl, fun i => ?_, fun j l => ?_⟩
  · rw [coords_axesOf wide more, show (axesOf wide x).h - (L.fits.mid L.h - L.fits.mid h) = L.fits.mid h from sub_sub_cancel ..]; exact Diagonal.PartialClassEmbedding.fn_mem (mem i)
  have key := under.formulaModule_koszulDefect_le_and_len_le (j := r + 2 + j) (𝔸 := axesOf am x) (𝔹 := axesOf wide x) c rfl rfl (by rw [coords_axesOf wide more, coords_axesOf am mem]) (by omega)
  rw [neg_add_cancel_left, NNReal.coe_zero, mul_zero, add_zero] at key
  specialize fair (r + 2 + j) (mem_Icc.2 (by omega))
  exact ⟨key.1.trans (add_le_add_left fair.1 _), key.2.trans (add_le_add_left fair.2 _)⟩

end

section
variable {P P' K Ψ α ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n r i j k : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {f : Line.Product ι X X'} {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} [OpField K] [OpField Ψ] [Consts K Ψ]
  {Λ₀ Λ Λ' Λ₁ Λ₂ : Degrees K Ψ} {deg deg' : Fin (4 * n + 1) → Deg H} {G : Λ₁.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {F : Λ₂.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)}
  {σ : Ray n deg (L.fits.mid L.h) G} {A g : Deg H} {e ε m η ν κ : ℝ≥0} {C : ℝ}
variable [Serves K Ψ] [Fintype α] [DecidableEq α] {S : Diagonal.Pairing X'} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R]
  {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ : π.link.Lowering S Λ₀} {s : Script list δ n (t • g) U} {fl : Subquotient₃.Flow X Λ t} {γ : X.k →ₒ K}
  (u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d) (u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ₂.sec d)
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x) (real : s.IsTrue γ) {ψ : Ψ →+* Module.End 𝓢.R (Block α → 𝓢.N)}
  (each : ∀ x, ψ x = (φ.comp (moveHom (evenMap even)) x).compLeft _)
variable {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {p : S.Rule} {θ : X.self.Cˣ} (blur : IsBlur π.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J (entries s.q ∪ entries p))
  (undo : ∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S π.link θ) (moveHom s.b.J x) x) (same : 𝓢.G = Words.length (valuesOf 𝓢)) {Y : Block α → Submodule 𝓢.R 𝓢.N}
  {Y' Z Z' : Submodule 𝓢.R 𝓢.N} (plain : ArePlain ε 𝓢 s Y Y' Z') (rel : ∀ a, Y (.rel a) = Z) (finds : s.Finds 𝓢 p (Y .main) Z e) {W : Words.Pair (Block α → 𝓢.N) (valuesOf 𝓢)}
  (near : Wide.IsNear ε s Y Y' Z' W (Far.times (φ.comp (moveHom (evenMap even))) F.ring (Y .main)))

local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)

include acts real each blur undo same plain rel finds near in
set_option maxHeartbeats 400000 in
theorem sound_at {h : Deg H'} {ρ : Ray n deg' (L.fits.mid h) F} (big : IsFormula W 𝐲 G ψ) (narrow : Narrows (𝒱 := valuesOf 𝓢) σ ψ 𝐲 ρ)
    {v : Fin (d + 1) → Subring.center X.self.Ring} (axes : ∀ i, (v i).1 ∈ X.self.all.sec (L.fits.mid h))
    (le : (L.fits.mid h).1 ≤ L.fits.mid L.h) (lo : W.lo ≤ W.hi) (long : 3 * r + d + 6 ≤ n) (act : F.act = (s.frame u fl u').act)
    (follows : ∀ ⦃v w x⦄, x ∈ sectionsOfDegree X H (deg' w - deg' v) → Follows s fl φ v w x (F.act v w x)) (am : IsAmple (X.self.all.rich H) (L.fits.mid h))
    (rows : ∀ j ∈ Icc 1 (2 * r + d + 4), ∃ b : Deg H, (L.fits.mid (j • h)).1 ≤ b.1 ∧ Estimates e 𝓢 ((twists n s.D (t • g) (0, ρ.row (-(r + 2) + j)) + 0) ∘ π.link.fst)
      (Far.kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row (L.fits.mid (j • h))) (M.row b))
    (fair : ∀ j ∈ Icc 2 (2 * r + 2 : ℤ), koszulHomologyLength₃ (axesOf am v) M.mod.ground (j • L.fits.mid h) ≤ η ∧ len (M.mod.obj (j • L.fits.mid h)) ≤ m)
    (dead : ∀ x ∈ L.kill, ActsByAnnihilator L.fits G (actingElements ψ W 𝐲) {x | W.hi ≤ W.lo.comap (ψ x)} x) : letI x := 4 * fault s ε e (2 * r + d + 4)
    IsSound L (L.fits.mid L.h - L.fits.mid h) σ ψ W 𝐲 r (share s * m + x) (share s * η + rayRowConstant d * x) := by
  have word := isWord_of_le (F := moved F ((-(r + 2) : ℤ) • L.fits.mid h)) big.1 narrow.ring
  have ranks ⦃x y⦄ (a : x ⟶ y) : (blur.corner undo s.b.off s.b.n).rank a = share s * M.rank a := blur.rank_corner undo s.b.off s.b.n a
  obtain ⟨c⟩ := codes_of_isWord u u' acts real blur undo same plain rel finds near (shifted ρ (-(r + 2)) (2 * r + d + 4) (by omega)) act
    (fun _ _ _ m => follows (by rwa [sub_sub_sub_cancel_right] at m)) each word le_rfl rfl rows 1
  refine IsUnder.sound_at (ρ := shifted ρ (-(r + 2)) (2 * r + d + 4) (by omega)) ⟨big, narrow.act, fun b _ _ _ m => narrow.comm b (by rwa [sub_sub_sub_cancel_right] at m), le, by omega, fun _ _ => congrFun narrow.row _, word, lo, big.sends, .refl⟩
    le_rfl axes c am (fun j m => ?_) dead
  rw [defect_eq_mul_of_rank_eq_mul ranks, len_of_ranks ranks]; exact (fair j m).imp (mul_le_mul_of_nonneg_left · (share s).2) (mul_le_mul_of_nonneg_left · (share s).2)

end

variable {K Ψ P P' α ι : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n i j k k' w : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype α] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {g A A₁ A₂ : Deg H}
  {S : Diagonal.Pairing X'} {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ₀ : π.link.Lowering S Λ₀} (s : Script list δ₀ n (t • g) U) (fl : Subquotient₃.Flow X Λ t)
  {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] (Y : Block α → Submodule 𝓢.R 𝓢.N) (Z' : Submodule 𝓢.R 𝓢.N) (p : S.Rule) (e : ℝ≥0)
  {ε δ m η G : ℝ≥0} (z : Sizes d d' (Fintype.card ι))
variable {s fl Y Z' p e z} {u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d} {γ : X.k →ₒ K}
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} {χ : Ψ →+* Module.End (valuesOf 𝓢).R (Block α → 𝓢.N)} {V V₁ V₂ : Widths Ψ} {Y' Z : Submodule 𝓢.R 𝓢.N} (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z')
  {ρ : Ray n (centred n g) g (s.frame u fl u')} {f : Line.Product ι X X'} {L : Levels f.lines H H'} {D₁ D₂ : Lift.Support (X'.self.all.rich H')} {M₀ M : Sheet 𝓢.T.A X H (valuesOf 𝓢)}

local notation "𝐅" => Script.frame s u fl u'
local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)
local notation "𝐦" => RingHom.comp χ (moveHom (evenMap even))

namespace Piece.IsReady
variable {x} (h : x.IsReady (γ := γ) (Z := Z) (p := p) (e := e) (ρ := ρ) (A := A) (A₁ := A₁) (A₂ := A₂))
include h

set_option maxHeartbeats 600000 in
theorem sound_any {o : Deg H'} (eq : g + A = L.fits.mid L.h) (mid : L.fits.mid o = g) (am : IsAmple (X.self.all.rich H) g)
    (rows : IsMeasured s fl Y Z' p e M₀ ρ.row g (-(radius z + 2)) (2 * radius z + d + 4))
    (fair : ∀ (𝔹) [Same (X.self.all.axes H) 𝔹], 𝔹.h = g → ∀ j ∈ Icc 2 (2 * radius z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ 𝔹 M₀.mod.ground (j • g) ≤ η ∧ len (M₀.mod.obj (j • g)) ≤ m)
    (dead : ∀ y ∈ L.kill, ActsByAnnihilator L.fits 𝐅 x.preservingScalars x.annihilatingScalars y) (long : 3 * radius z + d + 6 ≤ n) : letI a := 4 * fault s (ε + ε) e (2 * radius z + d + 4)
    IsSound L A (coreRay h.wide.ray eq) 𝐦 x.wide 𝐲 (radius z) (share s * m + a) (share s * η + rayRowConstant d * a) := by
  subst mid
  obtain ⟨θ, undo⟩ := exists_undoes s p rows.blur.countable
  obtain ⟨v, chart, mem, -⟩ := X.self.all.params am.nef
  have same := IsAmple.same (𝔸' := axesOf am v) am (noZero_axesOf am chart)
  have := sound_at (h := o) (r := radius z) u u' x.acts h.real (fun _ => x.each _) rows.blur undo h.same h.plain h.rel h.finds (h.near h.narrow) h.isFormula
    (h.narrows h.narrow eq (add_zero _) h.wide.nonneg) mem (eq ▸ le_add_of_nonneg_right h.wide.nonneg) (word_mono le_rfl x.le.2) long rfl
    (Widens.follows x.acts h.real (fun k y m => h.scalars k y (x.widths.1 k m)) h.narrow) am (fun j m => by rw [map_nsmul]; exact rows.rows j m) (fair (axesOf am v) rfl)
    fun y m => (dead y m).imp fun _ => .imp_left fun ⟨⟨⟨_, a⟩, b, c⟩, k⟩ => ⟨x.mem_actingElements a b c, x.kills k _⟩
  rwa [sub_eq_of_eq_add' eq.symm] at this

set_option maxHeartbeats 1000000 in
theorem test_any {C C' B a v β σ : ℝ} {N : ℕ} {b : Far.Scales.Band P'} {l : List (Far.Scales.LinePolynomialData d' b)} {T : Global.Walls f l} (lifts : HasLifts d' k C) (twins : Double.HasAgreeingTests d' k' C')
    (rounds : HasRounds ι d d' N n G) (range : ∀ a ∈ [k, k'], (d' < a ∧ a < z.N) ∧ a ≤ n) (long : 3 * radius z + d + 6 ≤ n ∧ k < N) (late : L.Late z i) (lt : i + d' < j)
    {L₂ : Levels f.lines H H'} (high : L₂.Late z j) (same : L.fits.mid L.h = L₂.fits.mid L₂.h) (wider : L.kill ⊆ L₂.kill ∧ 2 • L₂.h - L.h ∈ (X'.self.all.rich H').nef)
    (bounded : ∀ V, IsBounded L j (T.last w V) (B * cost d' 2)) {N₀ N₁ : Type} [AddCommGroup N₀] [Module (valuesOf 𝓢).R N₀] [AddCommGroup N₁] [Module (valuesOf 𝓢).R N₁]
    {S₀ : Sheet N₀ X H (valuesOf 𝓢)} {S₁ : Sheet N₁ X H (valuesOf 𝓢)} (ranks : ∀ ⦃a b⦄ (s : a ⟶ b), M₀.rank s = S₀.rank s ∧ M.rank s = S₁.rank s)
    (suits : Suits L A i D₁ ∧ Suits L₂ A j D₂) (none : D₁.charts = ∅) (B0 : 0 < B) (normed : T.Normed w D₁ (L.norm B i) ∧ T.Normed w D₂ (L.norm B j))
    (light : huge d' * (|v| * B + |β| * huge d') ≤ 1) {o : Deg H'} (mid : L.fits.mid o = g) (am : IsAmple (X.self.all.rich H) g)
    (eq : g + A = L.fits.mid L.h ∧ g + A₁ = L.fits.mid D₁.h ∧ g + A₂ = L.fits.mid D₂.h)
    (narrow : IsMeasured s fl Y Z' p e M₀ ρ.row g (-(radius z + 2)) (2 * radius z + d + 4))
    (fair : ∀ (𝔹) [Same (X.self.all.axes H) 𝔹], 𝔹.h = g → ∀ j ∈ Icc 2 (2 * radius z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ 𝔹 S₀.mod.ground (j • g) ≤ η ∧ len (S₀.mod.obj (j • g)) ≤ m)
    (rows : IsMeasured s fl Y Z' p e M ρ.row (L.fits.mid D₁.h) 0 k') {𝒲 : Values} (J : Spaces (valuesOf 𝓢).R ⥤ Spaces 𝒲.R) [J.Additive] (keeps : ∀ {U V} (s : U ⟶ V), rank (J.map s) = rank s) {R}
    (round : Rounded D₁ (k' + 1) a ((S₁.mod.free L.fits (z.period i)).map J) R) (thick : Robustness.ExactTestTheory.IsAlong R) (dead : ∀ y ∈ L₂.kill, ActsByAnnihilator L.fits 𝐅 x.preservingScalars x.annihilatingScalars y)
    {𝒦 ξ gap} (charts : AreCharts n L.fits D₂.h 𝐅 𝒦 D₂.charts ξ x.preservingScalars x.annihilatingScalars) (period : IsLong n L.fits D₂.h (z.period j) gap)
    (has : ∀ Q, IsInside (R := (valuesOf 𝓢).R) 𝒦 D₂.charts ξ x.annihilatingScalars Q → D₂.Has Q)
    (central : ∀ q : Lift.Frac (X'.self.all.rich H'), q.1 ∈ D₂.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c)) {y : Fin 3 × Bool → ℝ}
    (value : ∀ c, Double.Lifted (Lift.sixPartsOrZero D₂ ![fun _ Y => v * (4 ^ j) ^ Fintype.card ι * T.value w Y - β * lean D₂.h Y, 0, 0] c) x.top
      (𝐦 <| (coreRay h.top.ray eq.2.2).arrow (z.period j) ξ ·) 𝐲 (y c)) (excess : y (0, true) - y (1, true) ≤ σ)
    (small : ε ≤ δ ∧ share s * e ≤ δ ∧ share s * η ≤ δ ∧ share s * a ≤ δ ∧ share s * m / 2 ^ i ≤ δ ∧ gap / (z.period j : ℕ) * (Words.length (valuesOf 𝓢)).real x.b ⊥ ≤ δ) :
    letI δ := cornerTestConstant z k' G * δ; v * (share s * ((4 ^ i) ^ Fintype.card ι * T.test w H' R.obj.chi)) ≤
      σ + End.oneSidedCornerConstant k k' z C C' * δ + |β| * (huge d' * (cost d' 1 * ((d' + 1) * (↑(share s * m + δ) + (growth z + End.fee z) * δ)))) := by
  obtain ⟨θ, undo⟩ := exists_undoes s p rows.blur.countable
  have le {B D : Deg H} (gap : 0 ≤ (L.fits.mid L.h - D).1) (e : g + B = D) : B.1 ≤ A.1 := sub_nonneg.1 (by simpa only [← e, ← eq.1, add_sub_add_left_eq_sub] using! gap)
  have alike ⦃a b⦄ (s : a ⟶ b) : M₀.rank s = (1 : ℝ≥0) * S₀.rank s := (ranks s).1.trans (one_mul _).symm
  have sound := h.sound_any (m := m) (η := η) eq.1 mid am narrow 
    (fun 𝔹 _ e => by simpa only [Double.defect_eq_mul_of_rank_eq_mul alike, Double.len_of_ranks alike, NNReal.coe_one, one_mul] using fair 𝔹 e) (dead · <| wider.1 ·) long.1
  have low := h.narrows h.low eq.1 eq.2.1 (le suits.1.gap.1 eq.2.1)
  obtain ⟨codes⟩ := codes_of_isWord (L := k') u u' x.acts h.real rows.blur undo h.same h.plain h.rel h.finds (h.near h.low) (coreRay h.low.ray eq.2.1) rfl
    (Widens.follows x.acts h.real (fun k y m => h.scalars k y (x.widths.1 k m)) h.low) (fun _ => x.each _) (isWord_of_le h.isFormula.1 low.ring) (range k' (by simp)).2 rfl
    (fun j m => by simpa only [map_nsmul, zero_add (j : ℤ)] using! rows.rows j m) 1
  have word : IsWord (core h.top.frame) 𝐦 x.top := x.steady.top.isWord fun a m => x.moves h.top.frame.isRing a (core_le _ m)
  have good : IsGood x.preservingScalars (core h.top.frame) (coreRay h.top.ray eq.2.2).list x.annihilatingScalars _ _ 𝐦 x.top :=
    ⟨word, fun _ m => x.isGeneric h.top ⟨ρ.list_subset am m, h.top.list_subset am (eq.2.2 ▸ L.fits.ample (Y := X.self) D₂.ample) _ m⟩,
      fun a ⟨⟨_, k⟩, b, c⟩ => by rw [RingHom.comp_apply, moveHom_apply, move_central k.central]; exact ⟨word_takes _ k.central b, word_takes _ k.central c⟩, fun _ m => x.kills m _⟩
  obtain ⟨Q, q, inside⟩ := AreCharts.exists_rounds (F := core h.top.frame) ⟨charts.small, charts.base, charts.dead⟩ good rounds period ENNReal.toReal_nonneg
  obtain ⟨_, p₁, p₂, iso, near⟩ := q.span word
  have under {a : ℝ≥0} (b) (e : a + b = cornerTestConstant z k' G := by rw [cornerTestConstant]; ring) : a * δ ≤ cornerTestConstant z k' G * δ := mul_le_mul_left (le_self_add.trans e.le) _
  let c : ℝ≥0 := 8 * (13 + 6 * (2 * radius z + d + 4 : ℕ))
  have faults : 4 * Wide.fault s (ε + ε) e (2 * radius z + d + 4) ≤ c * δ := (mul_le_mul_right (fault_le small.1 small.2.1) _).trans_eq (by ring)
  have sum : cornerTestConstant z k' G = 3 + c + rayRowConstant d * c + 2 * (13 + 6 * k') + 2 + 5 * G := by rw [cornerTestConstant]; ring
  have more : G * (gap / (z.period j : ℕ) * (Words.length (valuesOf 𝓢)).real x.b (x.b ⊓ .pi .univ x.lo) + 4 * ε) ≤ (cornerTestConstant z k' G * δ : ℝ≥0) := by
    refine le_trans ?_ (NNReal.coe_le_coe.2 (mul_le_mul_left (le_add_self.trans sum.ge) δ))
    grw [(mul_le_mul_of_nonneg_left (ENNReal.toReal_mono x.plain.2 (Gauge.anti_right _ bot_le)) (div_nonneg period.mem.1 (Nat.cast_nonneg _)) :
      _ * Gauge.real _ x.b (x.b ⊓ .pi .univ x.lo) ≤ _).trans small.2.2.2.2.2, NNReal.coe_le_coe.2 small.1]
    exact le_of_eq (by push_cast; ring)
  have one : δ ≤ cornerTestConstant z k' G * δ := (one_mul δ).ge.trans (under (2 + c + rayRowConstant d * c + 2 * (13 + 6 * k') + 2 + 5 * G))
  refine (End.test_le (G := core h.wide.frame) (φ := 𝐦) (W' := x.wide) (y := 𝐲) (δ := cornerTestConstant z k' G * δ) (ν := cornerTestConstant z k' G * δ) (κ := share s) lifts twins range late lt high same wider
    (fun y m => (dead y m).imp fun _ => .imp_left fun ⟨⟨⟨_, a⟩, b, c⟩, k⟩ => ⟨x.mem_actingElements a b c, x.kills k _⟩) bounded suits none B0 normed light sound low
    ⟨word_mono le_rfl x.le.2, word_mono le_rfl x.le.2⟩ codes (share_pos s) (fun _ _ a => (rows.blur.rank_corner undo s.b.off s.b.n a).trans (congrArg _ (ranks a).2)) J keeps round thick word
    (h.narrows h.top eq.1 eq.2.2 (le (same ▸ suits.2.gap.1) eq.2.2)) ⟨x.steady.close.1, worse x.steady.close.le (by grw [small.1, ← under (a := 3) (c + rayRowConstant d * c + 2 * (13 + 6 * k') + 2 + 5 * G)]; exact le_of_eq (by ring))⟩
    ⟨fun m => good.sends _ (charts.base m).1, fun m => (charts.base m).2⟩ (fun q m => ⟨central q m, let ⟨⟨_, a⟩, b, c⟩ := (charts.base m).1; x.mem_actingElements a b c⟩)
    ⟨has Q inside, _, p₁, p₂, fun c m l => iso c m (by convert add_mem (nsmul_mem D₂.ample.nef (N - (k + 1))) l using 1; rw [sub_nsmul _ long.2]; abel),
      fun j m => (near j (Icc_subset_Icc_right long.2 m)).trans more⟩ value excess ⟨?_, ?_, le_rfl, small.2.2.2.1.trans one, ?_⟩).trans ?_
  · grw [small.2.2.1, faults, ← under (a := 1 + rayRowConstant d * c) (2 + c + 2 * (13 + 6 * k') + 2 + 5 * G)]; exact le_of_eq (by ring)
  · exact (fault_le small.1 small.2.1).trans (under (3 + c + rayRowConstant d * c + 2 + 5 * G))
  · grw [add_div, small.2.2.2.2.1, div_le_self (by positivity) (one_le_pow₀ one_le_two), faults, ← under (a := 1 + c) (2 + rayRowConstant d * c + 2 * (13 + 6 * k') + 2 + 5 * G)]; exact le_of_eq (by ring)
  have := Lift.huge_pos (r := d'); have := cost_twist_constant_pos d' 1
  grw [faults.trans (under (3 + rayRowConstant d * c + 2 * (13 + 6 * k') + 2 + 5 * G))]

end FormsAsCovers.Summit.Far.Wide.Piece.IsReady
