import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.HilbertTestDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LocalTestCombination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology _root_.FormsAsCovers.Summit.Far.Line
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)
open Subquotient₃ (IsNearlyRegularOnWindow HasApproximateTest)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d₀ d : ℕ} [NeZero d₀] [NeZero d]

section
variable {P₀ P R : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Ring R] [Algebra ℚ R] [BigLength R] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {f : Product ι X₀ X} {r : ℚ}
  (F : f.Frobenius r) {H h : (convex P).Convex} (dom : H.1 ∘ f.stretch r ∈ Deg h) {M : SecMod R X h} {a b p : Deg H}

theorem isoError_restrict {a' b'} (x : F.hom.isPull.deg dom a = a') (y : F.hom.isPull.deg dom b = b') : isoError ((M.restrict F.hom dom).act a b 1) = isoError (M.act a' b' 1) := by
  subst x y; exact congrArg (isoError <| M.act _ _ ·) (map_one F.hom.up)

theorem ground_kill {M : SecMod R X H} (pos : 0 ≤ p.1) (k : b - a = p → M.act a b 1 = 0) : M.ground.act a b ((X.self.all.cox H).form p).x = 0 := by
  rw [form_x pos]
  by_cases eq : b - a = p
  · rw [GrMod.mk'_act (eq ▸ Tests.Filtration.of_mem ..), Tests.Filtration.value_of (X.self.all.one pos), map_one, k eq]
  exact M.ground.act_of_ne (Tests.Filtration.of_mem ..) fun e => eq (sub_eq_of_eq_add e.symm)

set_option maxHeartbeats 800000 in
theorem isNearThickComplex_restrict {K K' W : ℕ} {q m δ η E Q} (eq : F.hom.isPull.deg dom p = q) (am : IsAmple (X.self.all.rich H) p) (pos : 0 ≤ p.1) (even : IsEven K' q m δ M)
    (round : IsRounding (X.self.all.rich h) K' W q η (X.self.all.of · 1) M.ground E) (k : F.self.IsDirect dom E Q) (le : K ≤ K' ∧ K + d + 1 ≤ W) {ε} (small : η ≤ ε) :
    IsNearThickComplex K p m ε (M.restrict F.hom dom) Q := by
  subst eq
  have mem {K K' a} (l : K ≤ K') (i : a ∈ upTo (X.self.all.rich H) K p) : F.hom.isPull.deg dom a ∈ upTo (X.self.all.rich h) K' (F.hom.isPull.deg dom p) :=
    upTo_mono even.ample.nef l ⟨F.hom.isPull.convex i.1, F.hom.isPull.convex i.2⟩
  refine ⟨am, pos, even.len_le, even.thin.imp fun A l a i => (l _ (mem le.1 i)).imp_right fun l θ o => (isoError_restrict F dom rfl rfl).trans_le (l θ o),
    (thickOn_iff_loss am pos).1.2 ((thickOn_iff_loss am pos).2.2 (round.thick.congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_))), ?_⟩
  · exact ((k.loss_of (g := θ • p) p (X.self.all.one (smul_nonneg z.le pos))).trans (by rw [map_one]; rfl)).symm
  obtain ⟨⟨Z, u, v, l⟩, ⟨i⟩⟩ := And.intro round.near (k.iso 0)
  let res {A B : GrMod (X.self.all.deg h) (Spaces R)} (u : A ⟶ B) : (F.self.map dom).res A ⟶ (F.self.map dom).res B := ⟨fun _ => u.app _, fun _ _ _ => u.comm ..⟩
  have keep {A B C : GrMod (X.self.all.deg H) (Spaces R)} (u : A ⟶ B) (i : B ≅ C) (a) : isoError ((u ≫ i.hom).app a) = isoError (u.app a) := by
    have : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
    rw [isoError_eq, isoError_eq, GrMod.comp_app, rank_comp_mono, len_congr (asIso (i.hom.app a))]
  refine ⟨_, res u ≫ (F.groundIso dom M).hom, res v ≫ i.symm.hom, fun a m => ?_⟩
  obtain ⟨iso, l⟩ := l _ (mem le.2 m)
  rw [keep, keep, k.irreg_eq, add_assoc]
  exact add_le_of_nonpos_of_le (isoError_eq_zero_iff.2 iso).le (l.trans small)

end

variable (z : Sizes d₀ d (Fintype.card ι)) (c N₀ o : ℕ) (c₀ : ℝ)

def HasCornerTestApproximation (N : ℕ) (C ε δ : ℝ) (K : ℕ) : Prop := ∀ {P₀ P I : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  {f : Product ι X₀ X} {H₀ H h 𝒱 r} (F : f.Frobenius r) {L : Levels f.lines H₀ H} (dom : H.1 ∘ f.stretch r ∈ Deg h) {M : SecMod (FormsAsCovers.Bound.Flat.Values.R 𝒱) X h} {g : I → Deg h}
  {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} {p t e A m v a B n n'} {x : ℝ}, letI π := F.hom.isPull.deg dom; letI q := (convex P).polar h
  π p = q → IsAmple (X.self.all.rich H) p → 0 ≤ p.1 → L.Late z n → 1 / 2 ^ n ≤ δ → n + d < n' → Dom (X.self.all.rich H) ((c : ℝ) • p) (L.wide n') → (L.pol n').1 ≤ x • p.1 →
  (∀ y ∈ L.kill, y = (X.self.all.cox H).form y.g ∧ y.g.1 ∈ Set.Icc 0 (y.g.1 ∘ (f.pair · 0) ∘ f.fst) ∧ Dom (X.self.all.rich H) ((K : ℝ)⁻¹ • p) y.g ∧ ∃ i, (g i).1 ≤ π y.g) →
  IsNearlyRegularOnWindow M g (K + d + 1) e A (fun _ => m) → HasApproximateTest M T o N₀ c₀ e v → e ∈ Set.Icc 0 (δ * m) → T.IsPlain → T.γ = q → 0 ≤ a → 0 < B → IsCapped L p t n n' B →
  (∀ E : (X.self.all.axes h).Mod 𝒱.R, ThickOn (X.self.all.cox h) q E → |(4 ^ n') ^ Fintype.card ι * t (E.obj.chi ∘ π) - Diagonal.PartialClassEmbedding.value T.t E| ≤ a * size q E) →
    IsSum z L (M.restrict F.hom dom) p t N n n' C ε m v (C * (a + (B + 1) * ε) * m)

set_option maxHeartbeats 1600000 in
theorem exists_hasCornerTestApproximation [Nonempty ι] (c1 : 1 ≤ c) (c0 : 0 ≤ c₀) (least) : ∃ N ≥ least, ∃ C > 0, ∀ᶠ K in atTop, ∀ ε > 0, ∃ δ > 0, HasCornerTestApproximation z c N₀ o c₀ N C ε δ K := by
  obtain ⟨N, enough, C, C0, sums⟩ := exists_hasSums z c1 o least
  obtain ⟨K₁, sums, K0⟩ := (sums.and (eventually_gt_atTop 0)).exists
  obtain ⟨D, round⟩ := exists_roundings d (K₁ + d + 1 + N₀)
  have := cost_twist_constant_pos d o
  obtain ⟨C', l₁, l₂⟩ := exists_ge_ge (2 * C) (cost d o * (3 * (d + 1)) + 1)
  refine ⟨N, enough, C', by linarith, (eventually_ge_atTop (D + K₁)).mono fun K far ε ε0 => ?_⟩
  obtain ⟨γ, γ0, sums⟩ := sums ε ε0
  obtain ⟨δ, δ0 : 0 < δ, one, two, three⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_le (D + 1) γ0).and <| (eventually_mul_le (D + 1) one_pos).and
    (eventually_mul_le (c₀ * (D + 1)) ε0)).exists
  refine ⟨δ, δ0, ?_⟩
  intro P₀ P I _ _ _ X₀ X f H₀ H h 𝒱 r F L dom M g T p t e A m v a B n n' x eq am pos late fine apart wide le killers ripe scores ⟨e0, small⟩ plain deg a0 B0 capped close
  have m0 : 0 ≤ m := nonneg_of_mul_nonneg_right (e0.trans small) δ0; have γm := mul_nonneg γ0.le m0; have more : 0 ≤ D * e := by positivity
  have error {x} (l : (D + 1) * δ ≤ x) : (D + 1) * e ≤ x * m := by grw [small, ← mul_assoc, l]
  have top : 0 ≤ h.1 := fun x => (pos (f.stretch r x)).trans_eq (congrFun (congrArg Subtype.val eq) x)
  have even := ripe.isEven top (by linarith only [error two, more]) le_rfl
  obtain ⟨U, ρ⟩ := exists_retraction X
  obtain ⟨S⟩ : Nonempty (Power 𝒱.R U) := inferInstance
  obtain ⟨E, rounding⟩ := (round K (by omega) ρ S even).1
  obtain ⟨E', direct⟩ := F.self.exists_isDirect dom E
  obtain ⟨U, S, Q, w, m', o', each, sum⟩ := sums (L := L) (fun y i => ⟨f.le_part_of (killers y i).2.1.1 (killers y i).2.1.2, 1, by
      rw [(killers y i).1, form_x (killers y i).2.1.1, Tests.Filtration.value_of (X.self.all.one (killers y i).2.1.1), map_one, map_one]⟩) late
    (fine.trans ((le_mul_of_one_le_left δ0.le (by simp)).trans one)) apart (isNearThickComplex_restrict F dom eq am pos even rounding direct (by omega) (by linarith only [error one, e0, γm])) wide le
    (fun y i => by
      obtain ⟨form, mem, narrow, j, l⟩ := killers y i
      refine ⟨narrow.of_le am.nef (by gcongr; omega), fun a b => ?_⟩
      rw [form]
      exact ground_kill mem.1 fun e => (congrArg _ (map_one F.hom.up)).trans (ripe.kill j (le_sub_iff_add_le'.1 (by rw [← e] at l; exact l)))) B0 capped
  refine ⟨U, S, Q, w, m', ⟨o'.1, by linear_combination o'.2 + m * l₁⟩, fun j s => (each j s).imp_right fun l => by linarith only [l, l₁, C0], ?_⟩
  have thick := (thickOn_iff_loss .polar top).1.2 ((thickOn_iff_loss .polar top).2.2 rounding.thick)
  have first : |Diagonal.PartialClassEmbedding.value T.t ((tw _ _ (-(o • (convex P).polar h))).obj E) - v| ≤ c₀ * ((D + 1) * e) := by
    obtain ⟨Z, u, v, near⟩ := rounding.near
    refine scores u v (Subquotient₃.thick_of_thickOn plain deg top thick) _ (by linarith only [more]) fun n i => ?_
    obtain ⟨_, l⟩ := near _ (nsmul_upTo even.ample.nef (le_add_left (mem_Icc.1 i).2))
    rw [isoError_of_isIso]; linarith only [l, e0]
  have start : size ((convex P).polar h) E ≤ 3 * (d + 1) * m := (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ (2 * m + m) fun i k => have k := mem_range_succ_iff.1 k
    (rounding.len_le (nsmul_upTo even.ample.nef (by omega))).2.trans (add_le_add (even.len_le i k) (by linarith only [error two, e0]))).trans_eq (by simp; ring))
  have second := close _ (thick.twist (X.self.all.rich h).toAmple (-(o • (convex P).polar h)))
  rw [show ((tw _ _ (-(o • (convex P).polar h))).obj E).obj.chi ∘ F.hom.isPull.deg dom = ((tw (X.self.all.axes H) _ (-(o • p))).obj E').obj.chi from funext fun a =>
    (Frame.chi_shift ..).trans (.trans (by rw [← eq]; rfl) ((Frame.chi_shift ..).trans (congrFun direct.chi_eq _)).symm)] at second
  refine (abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le ((abs_sub_le ..).trans (add_le_add second first))) sum).trans ?_)
  grw [size_tw (K := o) even.ample.nef (Nat.cast_smul_eq_nsmul ℝ o ((convex P).polar h) ▸ (Dom.of_abs even.ample.nef (by simp)).neg), start, small]
  have : 0 ≤ a * m + ε * m * (cost d o * (3 * (d + 1))) := by positivity
  linear_combination B * ε * m * l₁ + (a + ε) * m * l₂ + m * three + this

end FormsAsCovers.Summit.Far.Global
