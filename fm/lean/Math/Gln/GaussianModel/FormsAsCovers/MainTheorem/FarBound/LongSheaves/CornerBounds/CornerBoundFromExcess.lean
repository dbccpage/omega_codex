import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.GlobalParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.TopPartTests

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open CategoryTheory RamanujanBound Transport Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open Grand.Limit (Divisors)
open GenericFibreTheory.Rational (Spaces)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Lift (huge lean)
open Lift.Worlds (limitTest)
open Wide (slack blame growth)
open scoped NNReal

variable {P P' K Ψ ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n i j k k' w : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {f : Line.Product ι X X'} {L : Levels f.lines H H'} (z : Sizes d d' (Fintype.card ι)) {c e m η ν κ δ : ℝ≥0}
  {𝒱 𝒲 : Values} {C C' B a u β ε : ℝ}

theorem slack_le (small : η ≤ δ) (late : m / 2 ^ i ≤ δ) (le : i ≤ j) : slack z m η j ≤ slack z 1 1 0 * δ := by
  refine Real.toNNReal_le_iff_le_coe.2 (le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) δ.coe_nonneg))
  have : (m : ℝ) / 2 ^ j ≤ δ := le_trans (by push_cast; gcongr; simp) (NNReal.coe_le_coe.2 late)
  simp only [Sizes.error, NNReal.coe_one]
  grw [add_div, this, div_le_self (a := (growth z * η : ℝ)) (by positivity) (one_le_pow₀ one_le_two), small]; exact le_of_eq (by ring!)

theorem blame_le (small : η ≤ δ) (le : e ≤ c * δ) : C * blame z η k e ≤ |C| * (blame z 1 k c * δ) :=
  mul_le_mul (le_abs_self C) (mod_cast by unfold blame; grw [small, le]; exact le_of_eq (by ring)) (NNReal.coe_nonneg _) (abs_nonneg C)

def fee : ℝ≥0 := 1 + z.L * slack z 1 1 0

variable (k k' C C') in
def oneSidedCornerConstant : ℝ := 2 * |C| * blame z 1 k (fee z) + cost d' 2 * (z.N * (10 * z.L + 3 * z.stretch) * slack z 1 1 0) + 2 * |C'| * blame z 1 k' (fee z) * huge d'

theorem abs_lean_le (D : Lift.Support (X'.self.all.rich H')) {Q : (X'.self.all.axes H').Mod 𝒱.R}
    (rows : ∀ j ∈ Icc 1 z.N, len ((Language.Thick.coh 0 Q).obj (j • D.h)) + Frame.irreg Q (j • D.h) ≤ a) : |lean D.h Q| ≤ huge d' * (cost d' 1 * ((d' + 1) * a)) := by
  have back : size D.h Q = size D.h ((Shear.tw _ _ (-D.h)).obj ((Shear.tw _ _ D.h).obj Q)) := by simp only [size_eq_sum, Tests.Mods.row_tw, neg_add_cancel_right]
  refine (D.abs_lean_le Q).trans (((D.window 𝒱.R).mass_le _).trans (mul_le_mul (by linarith [Lift.le_huge (r := d') (n := 1), Lift.huge_pos (r := d')]) ?_ (size_nonneg ..) Lift.huge_pos.le))
  refine back.trans_le ((size_tw D.ample.nef (by rw [one_smul]; exact (Dom.refl D.ample.nef).neg) _).trans (mul_le_mul_of_nonneg_left ?_ (cost_twist_constant_pos ..).le))
  refine (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ a fun j m => ?_).trans_eq (by simp))
  rw [Tests.Mods.row_tw, ← succ_nsmul]
  exact (add_sub_cancel ..).ge.trans (rows _ (mem_Icc.2 ⟨by omega, by nlinarith only [z.long, mem_range.1 m]⟩))

variable {z} [OpField K] [OpField Ψ] [Grand.Variety.Consts K Ψ] {Λ Λ₁ Λ₂ : Degrees K Ψ} {deg deg₁ deg₂ : Fin (4 * n + 1) → Deg H} {G : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}
  {F₁ : Λ₁.Frame fun v w => sectionsOfDegree X H (deg₁ w - deg₁ v)} {F₂ : Λ₂.Frame fun v w => sectionsOfDegree X H (deg₂ w - deg₂ v)} {σ : Ray n deg (L.fits.mid L.h) G} {A : Deg H} {N M M' : Type}
  [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup M] [Module 𝒱.R M] [AddCommGroup M'] [Module 𝒱.R M'] {φ : Ψ →+* Module.End 𝒱.R N} {W W' : Words.Pair N 𝒱} {y : Bool → Module.End 𝒱.R N}
  {b : Far.Scales.Band P'} {l : List (Far.Scales.LinePolynomialData d' b)} {T : Global.Walls f l} {D₁ D₂ : Lift.Support (X'.self.all.rich H')}

set_option maxHeartbeats 1600000 in
theorem test_le (lifts : HasLifts d' k C) (twins : Double.HasAgreeingTests d' k' C') (range : ∀ a ∈ [k, k'], (d' < a ∧ a < z.N) ∧ a ≤ n) (late : L.Late z i) (lt : i + d' < j)
    {L₂ : Levels f.lines H H'} (high : L₂.Late z j) (same : L.fits.mid L.h = L₂.fits.mid L₂.h) (wider : L.kill ⊆ L₂.kill ∧ 2 • L₂.h - L.h ∈ (X'.self.all.rich H').nef)
    (dead : ∀ x ∈ L₂.kill, Wide.ActsByAnnihilator L.fits G (Wide.actingElements φ W' y) {x | W'.hi ≤ W'.lo.comap (φ x)} x) (bounded : ∀ V, Wide.IsBounded L j (T.last w V) (B * cost d' 2))
    (suits : Wide.Suits L A i D₁ ∧ Wide.Suits L₂ A j D₂) (none : D₁.charts = ∅) (B0 : 0 < B) (normed : T.Normed w D₁ (L.norm B i) ∧ T.Normed w D₂ (L.norm B j))
    (light : huge d' * (|u| * B + |β| * huge d') ≤ 1) (sound : Wide.IsSound L A σ φ W' y (z.M + 2 * z.N + 2 * d + 2) m η)
    {ρ₁ : Ray n deg₁ (L.fits.mid D₁.h) F₁} (narrow : Wide.Narrows σ φ y ρ₁) (lo : W'.lo ≤ W'.hi ∧ W.lo ≤ W.hi) {S : Sheet M X H 𝒱} {S' : Sheet M' X H 𝒱} {ξ₁}
    (codes : Codes ρ₁ φ W' ∅ ξ₁ k' e (W'.hi.map (y false)) (W'.hi.map (y true) ⊔ W'.hi.map (y false)) S') (pos : 0 < κ) (ranks : ∀ ⦃a b⦄ (s : a ⟶ b), S'.rank s = κ * S.rank s)
    (J : Spaces 𝒱.R ⥤ Spaces 𝒲.R) [J.Additive] (keeps : ∀ {U V} (s : U ⟶ V), rank (J.map s) = rank s) {R : (X'.self.all.axes H').Mod 𝒲.R}
    (round : Rounded D₁ (k' + 1) a ((S.mod.free L.fits (z.period i)).map J) R) (thick : Robustness.ExactTestTheory.IsAlong R)
    {ρ₂ : Ray n deg₂ (L.fits.mid D₂.h) F₂} (word : IsWord F₂ φ W) (under : Wide.Narrows σ φ y ρ₂) (close : Wide.Close ν W W' .id) {ξ} (acts : Ray.Acts f F₂ φ W D₂.charts ξ)
    (fracs : ∀ q : Lift.Frac (X'.self.all.rich H'), q.1 ∈ D₂.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ (ξ q).1 ∈ Wide.actingElements φ W' y)
    {E} (first : Rounded D₂ (k + 1) ν ((ρ₂.mod word).free L.fits (z.period j)) E) {x : Fin 3 × Bool → ℝ}
    (value : ∀ c, Double.Lifted (Lift.sixPartsOrZero D₂ ![fun _ Y => u * (4 ^ j) ^ Fintype.card ι * T.value w Y - β * lean D₂.h Y, 0, 0] c) W (φ <| ρ₂.arrow (z.period j) ξ ·) y (x c))
    (excess : x (0, true) - x (1, true) ≤ ε) (small : η ≤ δ ∧ e ≤ δ ∧ ν ≤ δ ∧ κ * a ≤ δ ∧ m / 2 ^ i ≤ δ) :
    u * (κ * ((4 ^ i) ^ Fintype.card ι * T.test w H' R.obj.chi)) ≤ ε + oneSidedCornerConstant k k' z C C' * δ + |β| * (huge d' * (cost d' 1 * ((d' + 1) * (m + (growth z + fee z) * δ)))) := by
  obtain ⟨hη, he, hν, ha, hm⟩ := small
  have big := Lift.huge_pos (r := d'); have gain : 0 < z.gain := by unfold Sizes.gain; positivity
  have period (i) : ((z.period i : ℕ) : ℝ) ^ Fintype.card ι = z.gain * (4 ^ i) ^ Fintype.card ι := by rw [z.cast_period, mul_pow]; rfl
  have rate {j} (le : i ≤ j) : δ + z.L * slack z m η j ≤ fee z * δ := by grw [slack_le z hη hm le, fee]; exact le_of_eq (by ring)
  have one := le_self_add.trans (rate le_rfl); have more {x : ENNReal} (l : x ≤ e) : x ≤ ↑(fee z * δ) := l.trans (ENNReal.coe_le_coe.2 (he.trans one))
  obtain ⟨V, Q, stands, near⟩ := sound.exists_top (e := fee z * δ) (s := (huge d' * z.gain * B)⁻¹) (t := T.last w) lifts twins range late lt high same wider dead suits.1 none
    (fun c => normed.1.isTest (s := bif c then (4 ^ i) ^ Fintype.card ι / (huge d' * B) else 0) (μ := 0) (by
      cases c; · simp
      rw [Bool.cond_true, abs_zero, abs_of_pos (by positivity), Levels.norm, zero_mul, add_zero]; exact le_of_eq (by field_simp))) (by positivity)
    (fun V => ⟨normed.1.isBounded B0.le suits.1 V, bounded V⟩)
    (fun V Q has => by rw [normed.1.limit_tilt has, normed.1.limit_tilt has, period, Bool.cond_true, Bool.cond_false]; field_simp; ring) narrow lo.1
    { codes with fills := more codes.fills, onto := (more <| codes.onto · ·), sound := (more <| codes.sound · ·), complete := (more <| codes.complete · ·) } pos ranks J keeps
    ⟨ha.trans one, le_add_self.trans (rate le_rfl)⟩ round
  have has := suits.2.has stands.killed
  rw [Lift.sixPartsOrZero_eq _ _ fun c V => by
    fin_cases c
    exacts [normed.2.isTest (le_of_eq_of_le (by rw [abs_mul, abs_of_pos (a := _ ^ _) (by positivity), Levels.norm]; field_simp) light) V, D₂.isTest_zero, D₂.isTest_zero]] at value
  have each (c) := (stands.value (p := Lift.six D₂ _ _ (c, true)) word suits.2 { under with } lo.2 close acts fracs (value (c, true)) first).trans
    (blame_le z hη ((add_le_add hν le_rfl).trans (rate (j := j) (by omega))))
  have far : |x (0, true) - (_ + limitTest (fun _ Y => u * (4 ^ j) ^ Fintype.card ι * T.value w Y - β * lean D₂.h Y) V Q)| ≤ _ := each 0
  have null : |x (1, true) - (_ + limitTest (fun _ _ => 0) V Q)| ≤ _ := each 1
  rw [normed.2.limit_tilt has] at far; rw [Lift.Worlds.limitTest_eq (x := 0) fun _ _ _ _ => rfl] at null
  have tilt : β * lean D₂.h Q ≤ |β| * (huge d' * (cost d' 1 * ((d' + 1) * (m + (growth z + fee z) * δ)))) := by
    grw [le_abs_self (β * _), abs_mul, abs_lean_le z (a := m + (growth z + fee z) * δ) D₂ fun a mem => (stands.rows suits.2 a mem).trans
      (mod_cast by grw [le_add_self.trans (rate (j := j) (by omega)), hη, add_mul, add_assoc])]
  have unit : |u| * B ≤ 1 := by
    have : 1 ≤ huge d' := by linarith [Lift.le_huge (r := d') (n := 0)]
    exact ((le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) this)).trans light
  have ascent : |u * ((4 ^ j) ^ Fintype.card ι * T.last w V Q - κ * ((4 ^ i) ^ Fintype.card ι * T.test w H' R.obj.chi))| ≤
      (cost d' 2 * (z.N * (10 * z.L + 3 * z.stretch) * slack z 1 1 0) + 2 * |C'| * blame z 1 k' (fee z) * huge d') * δ := by
    have := cost_twist_constant_pos d' 2; have : 0 ≤ z.stretch := by rw [Sizes.stretch_def]; positivity
    rw [period, period, T.last_eq w thick, mul_assoc z.gain, mul_assoc z.gain, mul_left_comm _ z.gain, ← mul_sub, abs_mul, abs_of_pos gain, ← le_div_iff₀' gain] at near
    grw [abs_mul, near, slack_le z hη hm le_rfl, blame_le z hη le_rfl]
    exact le_of_eq_of_le (by push_cast; field_simp) (mul_le_of_le_one_left (by positivity) unit)
  unfold oneSidedCornerConstant
  linarith! only [excess, tilt, neg_le_of_abs_le ascent, neg_le_of_abs_le far, le_of_abs_le null]

end FormsAsCovers.Summit.Far.End
