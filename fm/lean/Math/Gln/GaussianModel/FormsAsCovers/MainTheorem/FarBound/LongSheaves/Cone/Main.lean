import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodedWords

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

variable {K Ψ P P' α ι : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n i j k k' w : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype α] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {g A A₁ A₂ : Deg H}
  {S : Diagonal.Pairing X'} {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ₀ : π.link.Lowering S Λ₀} (s : Script list δ₀ n (t • g) U) (fl : Subquotient₃.Flow X Λ t)
  {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] (Y : Block α → Submodule 𝓢.R 𝓢.N) (Z' : Submodule 𝓢.R 𝓢.N) (p : S.Rule) (e : ℝ≥0)
  {ε δ m η G : ℝ≥0} (z : Sizes d d' (Fintype.card ι))

structure IsMeasured (M : Sheet 𝓢.T.A X H (valuesOf 𝓢)) (row : ℤ → Fin (4 * n + 1)) (a : Deg H) (o : ℤ) (k : ℕ) : Prop where
  blur : IsBlur π.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J (entries s.q ∪ entries p)
  rows : ∀ j ∈ Icc 1 k, ∃ b : Deg H, (j • a).1 ≤ b.1 ∧
    Estimates e 𝓢 ((twists n s.D (t • g) (0, row (o + j)) + 0) ∘ π.link.fst) (Far.kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row (j • a)) (M.row b)

abbrev radius : ℕ := z.M + 2 * z.N + 2 * d + 2

def cornerTestConstant (k : ℕ) (G : ℝ≥0) : ℝ≥0 := 8 * (rayRowConstant d + 1) * (13 + 6 * (2 * radius z + d + 4 : ℕ)) + 12 * k + 5 * G + 31

theorem exists_undoes (count : (entries s.q ∪ entries p).Countable) : ∃ θ : X.self.Cˣ, ∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S π.link θ) (moveHom s.b.J x) x :=
  have poly (p : S.Rule) : ∀ a ∈ entries p, ∃ D, a ∈ S.poly D D := let ⟨D, _, x, y, z⟩ := p.deg
    Set.forall_mem_insert.2 ⟨⟨D, AddSubmonoid.subset_closure ⟨_, x, _, y, p.val_den.symm⟩⟩, fun _ m => ⟨D, z m⟩⟩
  δ₀.toDescent.exists_undo s.b.J count fun a m => Or.elim m (poly s.q a) (poly p a)

theorem share_pos : 0 < share s := NNReal.coe_pos.1 ((inv_pos.2 s.b.sum_pos).trans_eq s.b.rank.symm)

variable {s fl Y Z' p e z} {u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d} {γ : X.k →ₒ K}
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} {χ : Ψ →+* Module.End (valuesOf 𝓢).R (Block α → 𝓢.N)} {V V₁ V₂ : Widths Ψ} {Y' Z : Submodule 𝓢.R 𝓢.N} (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z')
  {ρ : Ray n (centred n g) g (s.frame u fl u')} {f : Line.Product ι X X'} {L : Levels f.lines H H'} {D₁ D₂ : Lift.Support (X'.self.all.rich H')} {M₀ M : Sheet 𝓢.T.A X H (valuesOf 𝓢)}

local notation "𝐅" => Script.frame s u fl u'
local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)
local notation "𝐦" => RingHom.comp χ (moveHom (evenMap even))

theorem fault_le (a : ε ≤ δ) (b : share s * e ≤ δ) : fault s (ε + ε) e k ≤ 2 * (13 + 6 * k) * δ := by
  rw [fault]; grw [a, b.trans (le_self_add (b := δ))]; exact le_of_eq (by ring)

theorem core_le {deg : Fin (4 * n + 1) → Deg H} (F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)) : (core F).ring ≤ F.ring :=
  Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 F.const) fun _ ⟨_, _, _, m, e⟩ => e ▸ F.mem m)

theorem IsNear.mono {W T T'} (h : Wide.IsNear ε s Y Y' Z' W T) (l : T' ≤ T) : Wide.IsNear ε s Y Y' Z' W T' := { h with
  finite := ne_top_of_le_ne_top h.finite (Gauge.mono_left _ l)
  steady := (Gauge.mono_left _ l).trans h.steady
  dead := (Gauge.mono_left _ (inf_le_inf_right _ l)).trans h.dead }

variable (γ Z p e ρ A A₁ A₂) in
structure Piece.IsReady (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z') : Prop where
  real : s.IsTrue γ
  same : 𝓢.G = Words.length (valuesOf 𝓢)
  plain : ArePlain (ε + ε) 𝓢 s Y Y' Z'
  rel (a : α) : Y (.rel a) = Z
  finds : s.Finds 𝓢 p (Y .main) Z e
  scalars (k : ℕ) : ∀ y ∈ V.of k, ∃ z ∈ Subring.center X.self.Fn, IsScalar s fl u u' φ z y
  wide : Widens A V ρ
  narrow : Widens 0 V₁ ρ
  low : Widens A₁ V₁ ρ
  top : Widens A₂ V₂ ρ

namespace Piece.IsReady
variable {x} (h : x.IsReady (γ := γ) (Z := Z) (p := p) (e := e) (ρ := ρ) (A := A) (A₁ := A₁) (A₂ := A₂))
include h

theorem isFormula : IsFormula x.wide 𝐲 (core h.wide.frame) 𝐦 :=
  h.wide.isFormula x.acts h.real (fun _ => x.each _) h.scalars (x.steady.wide.isWord (x.moves h.wide.frame.isRing)) x.sends

theorem narrows {B W g'} (k : Widens B W ρ) (eq : g + A = L.fits.mid L.h) (eq' : g + B = g') (le : B.1 ≤ A.1) :
    Narrows (𝒱 := valuesOf 𝓢) (coreRay h.wide.ray eq) 𝐦 𝐲 (coreRay k.ray eq') := h.wide.narrows k x.acts h.real (fun _ => x.each _) h.scalars eq eq' le

theorem near {B} (k : Widens B V₁ ρ) : Wide.IsNear (ε + ε) s Y Y' Z' x.wide (Far.times (φ.comp (moveHom (evenMap even))) (core k.frame).ring (Y .main)) :=
  (x.isNear h.wide h.same).mono (Far.times_mono (core_le _) le_rfl)

set_option maxHeartbeats 400000 in
theorem sound {o : Deg H'} (eq : g + A = L.fits.mid L.h) (mid : L.fits.mid o = g) (am : IsAmple (X.self.all.rich H) g)
    (rows : IsMeasured s fl Y Z' p e M₀ ρ.row g (-(radius z + 2)) (2 * radius z + d + 4))
    (fair : ∀ j ∈ Icc 2 (2 * radius z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ (ρ.axes am) M₀.mod.ground (j • g) ≤ η ∧ len (M₀.mod.obj (j • g)) ≤ m)
    (dead : ∀ y ∈ L.kill, ActsByAnnihilator L.fits 𝐅 x.preservingScalars x.annihilatingScalars y) (long : 3 * radius z + d + 6 ≤ n) : letI a := 4 * fault s (ε + ε) e (2 * radius z + d + 4)
    IsSound L A (coreRay h.wide.ray eq) 𝐦 x.wide 𝐲 (radius z) (share s * m + a) (share s * η + rayRowConstant d * a) := by
  subst mid
  obtain ⟨θ, undo⟩ := exists_undoes s p rows.blur.countable
  have := sound_of_isFormula_of_narrows (h := o) (r := radius z) u u' x.acts h.real (fun _ => x.each _) rows.blur undo h.same h.plain h.rel h.finds (h.near h.narrow) h.isFormula
    (h.narrows h.narrow eq (add_zero _) h.wide.nonneg) rfl (eq ▸ le_add_of_nonneg_right h.wide.nonneg) (word_mono le_rfl x.le.2) long rfl
    (Widens.follows x.acts h.real (fun k y m => h.scalars k y (x.widths.1 k m)) h.narrow) am (fun j m => by rw [map_nsmul]; exact rows.rows j m) fair
    fun y m => (dead y m).imp fun _ => .imp_left fun ⟨⟨⟨_, a⟩, b, c⟩, k⟩ => ⟨x.mem_actingElements a b c, x.kills k _⟩
  rwa [sub_eq_of_eq_add' eq.symm] at this

set_option maxHeartbeats 1000000 in
theorem test_le {C C' B a v β σ : ℝ} {N : ℕ} {b : Far.Scales.Band P'} {l : List (Far.Scales.LinePolynomialData d' b)} {T : Global.Walls f l} (lifts : HasLifts d' k C) (twins : Double.HasAgreeingTests d' k' C')
    (rounds : HasRounds ι d d' N n G) (range : ∀ a ∈ [k, k'], (d' < a ∧ a < z.N) ∧ a ≤ n) (long : 3 * radius z + d + 6 ≤ n ∧ k < N) (late : L.Late z i) (lt : i + d' < j)
    {L₂ : Levels f.lines H H'} (high : L₂.Late z j) (same : L.fits.mid L.h = L₂.fits.mid L₂.h) (wider : L.kill ⊆ L₂.kill ∧ 2 • L₂.h - L.h ∈ (X'.self.all.rich H').nef)
    (bounded : ∀ V, IsBounded L j (T.last w V) (B * cost d' 2)) {N₀ N₁ : Type} [AddCommGroup N₀] [Module (valuesOf 𝓢).R N₀] [AddCommGroup N₁] [Module (valuesOf 𝓢).R N₁]
    {S₀ : Sheet N₀ X H (valuesOf 𝓢)} {S₁ : Sheet N₁ X H (valuesOf 𝓢)} (ranks : ∀ ⦃a b⦄ (s : a ⟶ b), M₀.rank s = S₀.rank s ∧ M.rank s = S₁.rank s)
    (suits : Suits L A i D₁ ∧ Suits L₂ A j D₂) (none : D₁.charts = ∅) (B0 : 0 < B) (normed : T.Normed w D₁ (L.norm B i) ∧ T.Normed w D₂ (L.norm B j))
    (light : huge d' * (|v| * B + |β| * huge d') ≤ 1) {o : Deg H'} (mid : L.fits.mid o = g) (am : IsAmple (X.self.all.rich H) g)
    (eq : g + A = L.fits.mid L.h ∧ g + A₁ = L.fits.mid D₁.h ∧ g + A₂ = L.fits.mid D₂.h)
    (narrow : IsMeasured s fl Y Z' p e M₀ ρ.row g (-(radius z + 2)) (2 * radius z + d + 4))
    (fair : ∀ j ∈ Icc 2 (2 * radius z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ (ρ.axes am) S₀.mod.ground (j • g) ≤ η ∧ len (S₀.mod.obj (j • g)) ≤ m)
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
  have sound := h.sound (m := m) (η := η) eq.1 mid am narrow (by simpa only [Double.defect_eq_mul_of_rank_eq_mul alike, Double.len_of_ranks alike, NNReal.coe_one, one_mul] using fair) (dead · <| wider.1 ·) long.1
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

end Piece.IsReady
end FormsAsCovers.Summit.Far.Wide
