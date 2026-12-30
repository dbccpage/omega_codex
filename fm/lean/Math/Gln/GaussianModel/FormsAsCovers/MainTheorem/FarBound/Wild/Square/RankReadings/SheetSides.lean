import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ComparableSheetSides

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Submodule Join
open Grand.Variety (ev od emb)
open Set (Icc)
open FormsAsCovers.Blur.ModuleRanks
open scoped ENNReal NNReal Grand.Volume

variable {P : Type} [Divisors P] {d N ν r k : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n]
  [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Middle.Legs c) X.self.Fn] {far : Bool}

structure Join.IsSpread {I : Type} {R V : I → Type} [∀ q, Ring (R q)] [∀ q, RamanujanBound.BigLength (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] (Z : Bridge.Widths X far)
    (Q : ℕ → P → ℝ) (f : c.M.X.F →ₒ X.self.Fn) (l : Filter I) (term : I → ℕ) (S : I → Diagonal.Pairing X) (U : P → ℝ) (Y : I → P → ℝ) (𝓛 : Finset ℚ) (g : c.𝔾)
    (𝓐 : Finset (Op (Sht (matrices Ω) n))) (𝓠 : Finset ℚ) (e₀ : ℚ) (Λ B δ : ℝ≥0) (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (R q) (V q))
    (W : ℚ → ℚ × ℚ → ∀ q, Submodule (R q) (V q)) : Prop where
  base (t : ℚ) : ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ b ∈ 𝓛 ×ˢ 𝓛, a ≤ b → ∀ q, ∀ s ∈ X.self.secs ((b.1 - a.1 : ℝ) • U + (b.2 - a.2 : ℝ) • Y q), (S q).x (od (ev s)) = (S q).y (od (ev s)) →
    W t a q ≤ (W t b q).comap (φ q (s, s))
  full (t b q k) : W t b q ≤ (W t b q).comap (φ q (emb X.self.C _ k, emb X.self.C _ k))
  near : ∀ t ∈ 𝓠, ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ ζ ≥ (0 : ℚ), a + (ζ, ζ) ∈ 𝓛 ×ˢ 𝓛 → Λ * (ζ : ℝ) ≤ e₀ → ∀ᶠ q in l, ParametrisedFamilies.gauge _ (W t a q) ⊥ ≤ B ∧ ParametrisedFamilies.gauge _ (W t (a + (ζ, ζ)) q) (W t a q) ≤ δ
  ratios : ∀ b, ∀ t ∈ 𝓠, ∀ t' ∈ 𝓠, ∀ F : Frac Z Q f g e₀ (t' - t), ∀ y ∈ 𝓐, ‖F.a - y‖ ≤ e₀ →
    ∀ᶠ q in l, ParametrisedFamilies.gauge _ ((W t b q).map (φ q (letters f g (t' - t) F.a))) (W t' b q ⊔ (φ q (F.error F.a (term q))).range) ≤ δ

namespace Middle.Input

variable {E : Scene c X N far} {T a w τ e e₀ : ℚ} {m K B δ Λ η ε : ℝ≥0} (D : Input E T m) (𝓑 : Set E.β) (level : E.β → ℚ) (U : P → ℝ) (Y : E.I × ℕ → P → ℝ) (𝓛 : Finset ℚ)
  (place : ℚ × ℚ → E.β)

variable (Λ) in
structure IsPlanar : Prop where
  pos : 0 ≤ U ∧ 0 ≤ Y
  ray : ∀ x ∈ 𝓛, place (x, x) ∈ 𝓑 ∧ level (place (x, x)) = x
  steps : ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ b ∈ 𝓛 ×ˢ 𝓛, a ≤ b → ∀ q, ∀ s ∈ X.self.secs ((b.1 - a.1 : ℝ) • U + (b.2 - a.2 : ℝ) • Y q),
    (∀ t, D.row t (place a) q ≤ (D.row t (place b) q).comap (D.acts q s)) ∧ ∃ z ∈ (E.L q).𝒜 (E.base (place b) q - E.base (place a) q), (E.ρ q).val z = ev s
  rank : ∀ a ∈ 𝓛 ×ˢ 𝓛, ∀ ζ ≥ (0 : ℚ), a + (ζ, ζ) ∈ 𝓛 ×ˢ 𝓛 → (D.rank (place (a + (ζ, ζ))) : ℝ) ≤ D.rank (place a) + Λ * (ζ : ℝ)

variable {D 𝓑 level U Y 𝓛 place} {O : E.Over X₁ H} {S : D.Sheet} {M : Formal (Robustness.Bridge.Terms E.f) S.k} {θ : ℝ}

section
variable {j : Bool} {g : c.𝔾} {𝓐 : Finset (Op (Sht (matrices Ω) n))} {x : Row (Robustness.Bridge.Terms E.f) S.k M.Ω} {𝓠 𝓣 : Finset ℚ}
  {W : ℚ → E.β → ∀ q, Submodule (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q)} (rel : S.IsRelation ν a e₀ B δ M x j g 𝓐 𝓣 W) (mem : ∀ {t}, t ∈ 𝓠 → t - e + a ∈ 𝓣)
include rel mem

set_option maxHeartbeats 800000 in
theorem Sheet.IsRelation.isSpread (plane : D.IsPlanar Λ 𝓑 level U Y 𝓛 place) (small : 8 * δ < ε) :
    IsSpread E.Z E.Q E.f E.T.𝒰 (E.clock.term ·.1) (E.S ·.1) U Y 𝓛 g 𝓐 𝓠 e₀ Λ B ε (S.pair M ν (od.comp ev)) fun t b => W (t - e + a) (place b) := by
  have base (t b i b' j l q s m same) := rel.base (t := t - e + a) same (plane.steps b i b' j l q s m).1 (plane.steps b i b' j l q s m).2
  have gauge (q) := fam_eq'.trans (E.gauge q).symm
  have lt : 4 * (δ + δ : ℝ≥0∞) < ε := lt_of_eq_of_lt (by push_cast; ring) (ENNReal.coe_lt_coe.2 small)
  refine ⟨base, fun _ _ => rel.full _ _, fun t m b i ζ z j near => ?_, fun b t m t' m' => ?_⟩
  · have l : b ≤ b + (ζ, ζ) := le_add_of_nonneg_right ⟨z, z⟩
    have one (q) : 1 ∈ X.self.secs (((b + (ζ, ζ)).1 - b.1 : ℝ) • U + ((b + (ζ, ζ)).2 - b.2 : ℝ) • Y q) :=
      ⟨1, X.self.all.one (add_nonneg (smul_nonneg (sub_nonneg.2 (Rat.cast_le.2 l.1)) plane.pos.1) (smul_nonneg (sub_nonneg.2 (Rat.cast_le.2 l.2)) (plane.pos.2 q))), map_one X.self.fn⟩
    have unit (q) := (plane.steps b i _ j l q 1 (one q)).2
    have rank := (plane.rank b i ζ z j).trans (add_le_add le_rfl near)
    replace base (q) := base t b i _ j l q 1 (one q) (by simp only [map_one])
    generalize place (b + (ζ, ζ)) = b' at unit rank base ⊢
    have mono : W (t - e + a) (place b) ≤ W (t - e + a) b' := fun q v k => Set.mem_of_eq_of_mem (DFunLike.congr_fun (map_one (S.pair M ν (od.comp ev) q)) v).symm (base q k)
    have close := rel.near _ (mem m) rank mono fun q => (unit q).imp fun _ => .imp_right (·.trans (map_one _))
    simp only [gauge]
    exact (rel.bounded _ (mem m) (place b)).and ((Bridge.tendsto_ultralimit₂ ..).eventually_le_const (close.trans_lt ((le_mul_of_one_le_left' (by norm_num)).trans_lt lt)))
  have key (z : ℚ) (eq : z = t' - e + a - (t - e + a)) (F : Frac E.Z E.Q E.f g e₀ z) (y) (i : y ∈ 𝓐) (l : ‖F.a - y‖ ≤ e₀) : ∀ᶠ q in E.T.𝒰, letI φ := S.pair M ν (od.comp ev) q
      E.T.ℓ q ((W (t - e + a) (place b) q).map (φ (Join.letters E.f g z F.a))) (W (t' - e + a) (place b) q ⊔ (φ (F.error F.a (E.clock.term q.1))).range) ≤ ε := by
    subst eq; exact (Bridge.tendsto_ultralimit₂ ..).eventually_le_const ((rel.ratios (place b) _ (mem m) _ (mem m') F y i l).trans_lt lt)
  simp only [gauge]
  exact key _ ((add_sub_add_right_eq_sub ..).trans (sub_sub_sub_cancel_right ..)).symm

set_option maxHeartbeats 800000 in
theorem Sheet.IsRelation.centred (h : S.IsShort M ν a w τ δ K x) (built : S.IsBuilt) (sub : ∀ t ∈ 𝓠, 0 ≤ t) (grid : D.IsGrid O 𝓑 level r θ Λ) (small : δ < η)
    (p : X₁.self.Fn →+* X.self.Fn) (G C : ∀ q, Join.Lattice H ((D.acts q).comp p)) (sub' : C ≤ G) (u v : ℚ → X.self.Fnˣ) (deg : ℚ → E.I × ℕ → Deg H)
    (orders : ∀ (t : ℚ) q, (u t).1 ∈ X.self.secs ↑((t : ℝ) • O.h q - deg t q) ∧ (u t)⁻¹.1 ∈ X.self.secs ↑(deg t q - (t : ℝ) • O.h q))
    (shows : ∀ b ∈ 𝓑, level b ∈ 𝓠 → letI row (G : ∀ q, Join.Lattice H ((D.acts q).comp p)) q := ((G q).row (deg (level b) q)).map (D.acts q (v (level b)))
      D.Shows j a (level b - e) b (η / 2) (row G) (row C)) :
    letI A := S.side O 𝓑 ⟨e - a, M.gen, M.rel⟩ x ν; letI A' := D.trueSide p G C
    ∀ b ∈ 𝓑, letI t := level b; t ∈ 𝓠 → ∀ᶠ q in E.T.𝒰,
      Compare.IsNearIsoToQuotients (((A q).top (A' q)).row (deg t q)) ((W (t - e + a) b q).map (S.pair M ν (od.comp ev) q (↑(u t)⁻¹, ↑(v t)⁻¹)) :) ((A q).ker (A' q) · |>.row (deg t q)) (12 * η) := by
  intro b i m
  refine (rel.ties (mem m) small (shows b i m) (fun q => map_mono (sub' q _)) (fun q => S.short_le 𝓑 x 0 ∅ q _)
    ((E.T.len_lim ..).symm.trans ((Bridge.gap_eq E.gauge ..).symm.trans (built.near_short i x 0 _)))).mono fun q ties => ?_
  have row : E.ψ q (O.deg q ((level b : ℝ) • O.h q)) = (level b : ℝ) • E.ω q + E.base b q := by
    rw [O.reads q _ (mod_cast sub _ m), smul_add, map_add, map_smul, O.ω_eq, grid.base b i]
  have shift : level b - (e - a) = level b - e + a - 0 := by ring
  have := (S.stable O (S.short 𝓑 x (e - a) q)).sides_quotient_comparison (S.stable O ((S.carrier q).bot (E.ω q) ⟨e - a, M.gen, M.rel⟩)) (orders (level b) q) (D.acts q) _
    ⟨(congrArg _ row).trans (congrArg (fun g => ((S.restrictedGeneratorSheaf 𝓑 x.src q).row g).map ((S.carrier q).mat x.q))
      (show _ = Summit.Robustness.degree E.ω E.base (level b - e + a) b q - ((0 + x.deg : ℚ) : ℝ) • E.ω q by simp only [Summit.Robustness.degree]; push_cast; module)),
      (congrArg _ row).trans ((S.carrier q).row_twist (E.ω q) _ M.gen M.rel (e' := M.e) (h.out.choose_spec.2.2.1 ▸ shift)).2⟩ ties
  exact fun k => k.rec ((this false).imp_right fun h j => j.rec (h false) (h true)) ((this true).imp_right fun h j => j.rec (h false) (h true))

end

set_option maxHeartbeats 800000 in
theorem IsRuled.exists_spread {h : E.I × ℕ → Deg H} {Tame Good : (∀ q, Side X₁ H (E.R q)) → Prop} (ruled : D.IsRuled r Λ O 𝓑 level θ k h)
    (plane : D.IsPlanar Λ 𝓑 level U Y 𝓛 place) (built : S.IsBuilt)
    {j g ξ 𝓐 p} {deg : ℚ → E.I × ℕ → Deg H} {𝓠 : Finset ℚ} (alike : S.Alike M ν j g a w τ δ K ξ 𝓐) (step : Sheet.IsStep c w τ e₀ m K B δ) (a0 : 0 ≤ a) (le : e₀ ≤ ξ)
    (twist : e ∈ Icc 0 (1 / 16)) (window : w ≤ 1 / 32 ∧ r + 1 + a ≤ τ) (sub : ∀ t ∈ 𝓠, (t : ℝ) ∈ Icc (1 / 8 : ℝ) (r + 1)) (small : 8 * δ < ε ∧ δ < η) (u v : ℚ → X.self.Fnˣ)
    (orders : ∀ (t : ℚ) q, (u t).1 ∈ X.self.secs ↑((t : ℝ) • O.h q - deg t q) ∧ (u t)⁻¹.1 ∈ X.self.secs ↑(deg t q - (t : ℝ) • O.h q))
    (has : D.HasSide 𝓑 level r j a e (η / 2) p (v ·) deg Good)
    (tame : ∀ M x, S.IsSlim O 𝓑 M x ν h r θ K Λ → E.terms.Good {x} → Tame (S.side O 𝓑 M x ν)) :
    ∃ A A', Tame A ∧ Good A' ∧ O.Copies k ν δ A (Whole.read S ⟨e - a, M.gen, M.rel⟩) ∧ ∃ (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (E.R q) ((A q).V × (A' q).V)) (W : _),
      IsSpread E.Z E.Q E.f E.T.𝒰 (E.clock.term ·.1) (E.S ·.1) U Y 𝓛 g 𝓐 𝓠 e₀ Λ B ε φ W ∧ (∀ q s, (A q).both (A' q) s = φ q (O.hom s, p s)) ∧
      ∀ t ∈ 𝓠, t ∈ 𝓛 → ∀ᶠ q in E.T.𝒰,
        Compare.IsNearIsoToQuotients (((A q).top (A' q)).row (deg t q)) ((W t (t, t) q).map (φ q (↑(u t)⁻¹, ↑(v t)⁻¹))) ((A q).ker (A' q) · |>.row (deg t q)) (12 * η) := by
  refine alike.exists_short.elim fun x short => has.elim fun G has => has.elim fun C has => short.out.elim fun _ out => ?_
  have le' := has.1; have good := has.2.1; have shows := has.2.2; have deg' := out.2.1
  have r0 : (0 : ℚ) ≤ r := r.cast_nonneg
  refine ⟨S.side O 𝓑 ⟨e - a, M.gen, M.rel⟩ x ν, D.trueSide p G C, tame ⟨e - a, M.gen, M.rel⟩ x ⟨built, short.formed, short.hasSize built ?_, ?_, ⟨_, ruled.grid⟩, ruled.wide, ruled.flat⟩
    short.good, good, ?_, ?_⟩
  · constructor <;> linarith only [window.1, window.2, r0, a0]
  · change e - a + x.deg ∈ _; constructor <;> linarith only [twist.1, twist.2, deg']
  · refine built.exists_module (M := ⟨e - a, M.gen, M.rel⟩) O (by linarith only [ruled.short, ruled.wide, r.zero_le, d.zero_le]) ruled.window alike.gen.1.1 fun t m b => ?_
    obtain ⟨low, high⟩ : (1 : ℚ) ≤ t ∧ (t : ℚ) ≤ r := mod_cast (Finset.mem_Icc.1 m).imp_right (·.trans ruled.short)
    have eq {z : ℚ} (zero : z = 0) (A R q) := (S.carrier q).row_twist (J := M.Ω) (E.ω q) (E.base b q) A R (show t - (e - a) = t - e + a - z by linarith only [zero])
    have near := (out.2.2.2 b (t - e) ⟨by linarith only [low, twist.2, window.1], by linarith only [high, twist.1, window.2, a0]⟩).2
    exact gap_rows (eq rfl {x} ∅ · |>.1) (eq out.2.2.1 M.gen M.rel · |>.1) (eq out.2.2.1 M.gen M.rel · |>.2) near
  have range (t) (m : t ∈ 𝓠) : 1 / 8 ≤ t ∧ t ≤ r + 1 := by rify; exact sub t m
  have rel := alike.exists_relation short step a0 built le (𝓣 := 𝓠.image (· - e + a))
    (Finset.forall_mem_image.2 fun t m => by constructor <;> linarith only [range t m, twist.1, twist.2, window.1, window.2])
  refine rel.elim fun W rel => ?_
  have mem {t} (m : t ∈ 𝓠) := Finset.mem_image_of_mem (· - e + a) m
  have spread := rel.isSpread mem plane small.1
  have ties := rel.centred mem short built (fun t m => by linarith only [range t m]) ruled.grid small.2 p G C le' u v deg orders fun b i m => shows b i (sub _ m)
  refine ⟨S.pair M ν (od.comp ev), fun t b => W (t - e + a) (place b), spread, fun _ _ => rfl, fun t m i => ?_⟩
  replace ties := ties _ (plane.ray t i).1
  rw [(plane.ray t i).2] at ties; exact ties m

end Middle.Input

end FormsAsCovers.Summit.Robustness
