import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FormulaModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Ascent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.PolarisationPencils

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open Robustness.Ranks (koszulHomologyLength₃ koszulHomologyLength_eq_of_iso nef_sub nef_trans)
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Words (Pair)
open Lift.Worlds (Part)
open scoped NNReal Grand.GradedComplexes

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P P' ι V K Φ N : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ}
  {deg : V → Deg H} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] (L : Levels f.lines H H') (z : Sizes d d' (Fintype.card ι)) (A : Deg H)

local notation "𝐀" => X'.self.all.rich H'

structure Suits (i : ℕ) (D : Lift.Support 𝐀) : Prop where
  finite : D.charts.Finite
  nef : 2 • L.pol i - D.h ∈ (𝐀).nef
  long (x : ι) : 4 ^ i / 4 ≤ f.lines.breadth x D.h
  gap : (L.fits.mid L.h - L.fits.mid D.h).1 ∈ Set.Icc 0 A.1
  has {𝒲 : Values} {Q : (X'.self.all.axes H').Mod 𝒲.R} : IsKilled L Q → D.Has Q

variable {L z A} in
theorem Suits.gaps {i j l : ℕ} {D} (s : Suits L A i D) (le : j ≤ l) : (j • L.fits.mid L.h - L.fits.mid (j • D.h)).1 ∈ Set.Icc 0 (l • A).1 := by
  rw [map_nsmul, ← nsmul_sub]; exact ⟨nsmul_nonneg s.gap.1 j, (nsmul_le_nsmul_left s.gap.1 le).trans (nsmul_le_nsmul_right s.gap.2 l)⟩

variable {L z A} in
theorem IsRounding.rounded {Y : X.Over} {W : WideMod Y H 𝒱.R} {i k m η M M' e Q D} (r : Wide.IsRounding L z W m η i M e Q) (l : L.Late z i) (s : Suits L A i D) (le : k ≤ z.N) (iso : M' ≅ M)
    (w : ∀ j ≤ k, ∀ t < z.L, IsNearlyRegularAlongRay L W m η (L.fits.mid (j • D.h) + t • L.fits.mid L.h)) : Rounded D k (z.L * e) M' Q := by
  obtain ⟨Z, u, v, near⟩ := r.near
  have nef := D.ample.nef
  have top {c} (m : k • D.h - c ∈ (𝐀).nef) : (2 * z.N) • L.pol i - c ∈ (𝐀).nef :=
    nef_trans (nef_sub (L.ample_pol i).nef (Nat.mul_le_mul_left 2 le)) (nef_trans (by rw [mul_nsmul, ← nsmul_sub]; exact nsmul_mem s.nef k) m)
  refine ⟨s.has r.killed, Z, u ≫ iso.inv, v, fun c x y => ?_, fun j m => ?_⟩
  · exact IsIso.comp_isIso' (near c x (top y)).1 ((GrMod.eval _ _ c).map_isIso iso.inv)
  rw [mem_Icc] at m
  replace top := top (nef_sub nef m.2)
  refine (near (j • D.h) (nsmul_mem nef j) top).2 ⟨fun x => ⟨?_, ?_⟩, .of_nef (f.lines.convex_zero (nsmul_mem nef j : j • D.h ∈ (𝐀).nef)) ?_⟩ (w j m.2)
  · rw [map_nsmul, nsmul_eq_mul]; exact (s.long x).trans (le_mul_of_one_le_left (f.lines.width x nef) (mod_cast m.1))
  · have : 0 ≤ f.lines.breadth x (_ - _) := f.lines.width x top
    rw [map_sub, sub_nonneg, map_nsmul _ (2 * z.N), nsmul_eq_mul] at this; grw [this, (l.breadth x).2]
  rw [Nat.cast_smul_eq_nsmul, ← L.mid_pol i, ← map_nsmul, ← map_sub]; exact f.lines.convex_zero top

variable {n : ℕ} {G : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Ray n deg (L.fits.mid L.h) G) (φ : Φ →+* Module.End 𝒱.R N) (W' : Pair N 𝒱) (y : Bool → Module.End 𝒱.R N)

abbrev actingElements : Set Φ := {x | Sends W' W' (φ x) ∧ ∀ b, Commute (y b) (φ x)}

def Reads (k i : ℕ) (e : ℝ≥0) (p : Part 𝐀) (x : ℝ) : Prop := Suits L A i p.D ∧ ∃ (Λ' : Degrees K Φ) (n' : ℕ) (deg' : V → Deg H)
  (F : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)) (ρ : Ray n' deg' (L.fits.mid p.D.h) F) (W : _) (under : IsUnder e W W' y σ φ k ρ 0) (ξ ω E : _)
  (u : Bool → (Ops.mk (spaceOf W) ω ⟶ ⟨spaceOf W, ω⟩)), Ray.Acts f F φ W p.D.charts ξ ∧
    (∀ q : Lift.Frac _, q.1 ∈ p.D.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ (ξ q).1 ∈ actingElements φ W' y) ∧
    (pencilOf (z.period i) ρ φ W ξ).e = ω ∧ (∀ b, (u b).f = onPairs W W (y b)) ∧ Rounded p.D (k + 1) e ((ρ.mod under.word).free L.fits (z.period i)) E ∧
    x = p.family.limit.c 𝒱 (cokernel (u false)) - p.family.limit.c 𝒱 (cokernel (biproduct.desc u))

structure IsSound (r : ℕ) (m η : ℝ≥0) : Prop where
  big : IsFormula W' y G φ
  nonneg : 0 ≤ A.1
  dead : ∀ x ∈ L.kill, ActsByAnnihilator L.fits G (actingElements φ W' y) {x | W'.hi ≤ W'.lo.comap (φ x)} x
  fair : ∃ 𝔹 : Axes (X.self.all.deg H) d, 𝔹.h = L.fits.mid L.h ∧ (∀ i, (coords 𝔹 i).1 ∈ sectionsOfDegree X H (𝔹.h - A)) ∧ ∀ j : ℤ, j.natAbs ≤ r →
    koszulHomologyLength₃ 𝔹 (sheet σ big.isWord).mod.ground (j • L.fits.mid L.h) ≤ η ∧ len ((sheet σ big.isWord).mod.obj (j • L.fits.mid L.h)) ≤ m

def growth : ℕ := 1 + 2 * (rayRowConstant d + 1) * spread d (2 * z.N)

variable {L z A σ φ W' y} {m η : ℝ≥0} (sound : IsSound L A σ φ W' y (z.M + 2 * z.N + 2 * d + 2) m η)

abbrev IsSound.sheet := relax (Wide.sheet σ sound.big.isWord) (A := (2 * z.N) • A) (nsmul_nonneg sound.nonneg _)

omit [NeZero d'] in
theorem IsSound.kill {x} (mem : x ∈ L.kill) (T a b) : (sound.sheet.mod.free L.fits T).act a b x.x = 0 := free_kill (fun a b e => by
  have m := low_mem L.fits (f := f) (e ▸ x.mem)
  have zero := (sound.dead x mem).act (s := ∅) (m := 0) (η := 0) ⟨sound.big.isWord, nofun, fun _ k => keeps_part _ k.1 k.2, fun _ k =>
    (sup_le (Submodule.map_le_iff_le_comap.2 (sound.big.sends _).hi) (Submodule.map_le_iff_le_comap.2 (sound.big.sends _).hi)).trans (le_trans k (Submodule.comap_mono le_sup_right))⟩ σ e
  have into c : Sends ((Wide.sheet σ sound.big.isWord).row c) (sound.sheet.row c) .id := sends_id le_sup_left (sends_le _ (le_add_of_nonneg_right (nsmul_nonneg sound.nonneg _))).lo
  have : Epi (onPairs _ _ .id : spaceOf ((Wide.sheet σ sound.big.isWord).row (L.fits.mid a)) ⟶ spaceOf (sound.sheet.row (L.fits.mid a))) := (epi_iff_rank _).2 (by simp [len_coker (into _)])
  exact zero_of_epi_comp _ (((into _).comp_eq (sound.sheet.sends m)).trans ((((Wide.sheet σ sound.big.isWord).sends m).comp_eq (into _)).symm.trans ((zero =≫ _).trans zero_comp)))) a b

variable {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (r : IsRetraction X U) (J : Power 𝒱.R U)

omit [NeZero d'] in
theorem IsSound.flawless (j : ℤ) (l : j.natAbs ≤ 2 * z.N + z.L) {c} (gap : (j • L.fits.mid L.h - c).1 ∈ Set.Icc 0 ((2 * z.N) • A).1) :
    IsNearlyRegularAlongRay (Y := X.self) L (sound.sheet.mod.sharp r J) (m + growth z * η) (growth z * η) c := by
  obtain ⟨𝔹, e, zero, fair⟩ := sound.fair
  have wide : IsAmple (X.self.wide.rich H) 𝔹.h := e ▸ L.fits.ample L.ample
  refine ⟨wide.axesOf (fun i => (Diagonal.PartialClassEmbedding.termMap X H).alg (𝔹.x i)) (fun i => (Diagonal.PartialClassEmbedding.termMap X H).alg_mem _ _ (𝔹.mem i))
    fun i => term_commute (𝔹.mem i) (𝔹.central i), e, fun i small a (eq : a = c + i • 𝔹.h) => ?_⟩
  have le := z.le; rw [abs_le] at small
  obtain ⟨u, v⟩ := len_and_flaw_relax_le (η := η) (b := (j + i) • L.fits.mid L.h) (c := a) (L := 2 * z.N) (Wide.sheet σ sound.big.isWord) zero (nsmul_nonneg sound.nonneg _)
    (by rwa [eq, e, add_smul, add_sub_add_right_eq_sub]) fun t k => le_of_eq_of_le (congrArg _ (by rw [e, add_smul (j + i)])) (fair (j + i + t) (by omega)).1
  have p : (0 : ℝ) ≤ spread d (2 * z.N) * η ∧ (0 : ℝ) ≤ rayRowConstant d * spread d (2 * z.N) * η := ⟨by positivity, by positivity⟩
  refine ⟨((flaw_eq_flaw_restrict (𝔹 := 𝔹) _ (Diagonal.PartialClassEmbedding.termMap X H).alg_mem rfl fun _ => rfl).trans ((koszulHomologyLength_eq_of_iso (sound.sheet.mod.groundIso r J)).trans (J.defect_map₂ ..))).trans_le (u.trans ?_),
    (J.len_obj _).trans_le (v.trans ?_)⟩ <;> rw [growth] <;> push_cast <;> linarith only [p, η.coe_nonneg, (fair (j + i) (by omega)).2]

variable (z m η) in
def slack (i : ℕ) : ℝ≥0 := (z.error i (m + growth z * η) (growth z * η)).toNNReal

include r in
theorem IsSound.exists_levels : ∃ Q : ∀ i, L.Late z i → (X'.self.all.axes H').Mod J.values.R, ∀ i l, IsKilled L (Q i l) ∧
    (∀ ⦃k D⦄, k ≤ z.N → Suits L A i D → Rounded D k ↑(z.L * slack z m η i) ((sound.sheet.mod.free L.fits (z.period i)).map J.J) (Q i l)) ∧
    ∀ j l' ⦃t B⦄, i + d' < j → IsBounded L i t B → IsBounded L j t B →
      |(z.period i : ℕ) ^ Fintype.card ι * t (Q i l) - (z.period j : ℕ) ^ Fintype.card ι * t (Q j l')| ≤ z.gain * B * (z.N * (6 * z.L + 3 * z.stretch) * slack z m η i) := by
  have w : IsStraight L z _ _ _ := fun j l => sound.flawless r J j l (by rw [sub_self]; exact ⟨le_rfl, nsmul_nonneg sound.nonneg _⟩)
  have iso T := (sound.sheet.mod.free_sharp L.fits T r J).some
  have kill x (mem : x ∈ L.kill) T a b : ((f.shiftOf X.self).free L.fits T (sound.sheet.mod.sharp r J)).act a b x.x = 0 :=
    have : IsIso ((iso T).hom.app a) := (GrMod.eval _ _ a).map_isIso (iso T).hom
    zero_of_epi_comp ((iso T).hom.app a) (((iso T).hom.comm ..).symm.trans (((congrArg J.J.map (sound.kill mem T a b)).trans (J.J.map_zero ..) =≫ _).trans zero_comp))
  have each i (l : L.Late z i) := exists_rounding l w kill 1
  simp only [one_mul, PNat.one_coe, Nat.cast_one, one_pow, div_one] at each
  choose Q round using each
  refine ⟨Q, fun i l => ?_⟩
  rw [NNReal.coe_mul, slack, Real.coe_toNNReal _ (by unfold Sizes.error; positivity)]
  exact ⟨(round i l).killed, fun k D le s => (round i l).rounded (𝒱 := J.values) l s le (iso _) fun j a t b => sound.flawless r J (j + t) (by omega)
    (by rw [add_smul, natCast_zsmul, natCast_zsmul, add_sub_add_right_eq_sub]; exact s.gaps (by omega)), fun j l' t B lt a b => ascent l w kill lt a b (round i l) (round j l')⟩

variable {Λ' : Degrees K Φ} {n' i k : ℕ} {deg' : V → Deg H} {F : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {ν e : ℝ≥0} {W : Pair N 𝒱}

variable (z η) in
def blame (k : ℕ) (e : ℝ≥0) : ℝ≥0 := 2 * e + spread d (2 * z.N) * η + k * (spread d (2 * z.N) * η)

omit [DecidableEq ι] [NeZero d'] in
theorem le_blame : e ≤ blame z η k e := le_add_right (le_add_right (le_mul_of_one_le_left' one_le_two))

theorem IsSound.codes {D ξ} (s : Suits L A i D) {ρ : Ray n' deg' (L.fits.mid D.h) F} (under : IsUnder ν W W' y σ φ k ρ 0) (le : ν ≤ e) (range : d' < k ∧ k < z.N)
    (acts : Ray.Acts f F φ W D.charts ξ) (fracs : ∀ q : Lift.Frac _, q.1 ∈ D.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ (ξ q).1 ∈ actingElements φ W' y) :
    Nonempty (Codes ρ φ W D.charts ξ k (blame z η k e) (W.hi.map (y false)) (W.hi.map (y true) ⊔ W.hi.map (y false)) sound.sheet) :=
  let ⟨_, large, zero, fair⟩ := sound.fair
  IsUnder.codes (ν := e) (η := η) (l := 2 * z.N) { under with close := ⟨under.close.1, under.close.le.trans (mod_cast le)⟩ } large zero (nsmul_nonneg sound.nonneg _)
    (fun j m => s.gaps ((mem_Icc.1 m).2.trans (by omega))) acts (mem_Icc.2 (by omega)) fracs fun j le => (fair j (by have := z.le; omega)).1

theorem IsSound.reads {C p x Q} (lifts : HasLifts d' k C) (range : d' < k ∧ k < z.N) (h : Reads L z A σ φ W' y k i ν p x)
    (q : Rounded (R := J.values.R) p.D (k + 1) e ((sound.sheet.mod.free L.fits (z.period i)).map J.J) Q) : |x - p.expectedLength (V := J.values) Q| ≤ C * blame z η k (ν + e) := by
  obtain ⟨s, _, _, _, F, ρ, W, under, ξ, ω, E, u, acts, fracs, arrows, maps, word, rfl⟩ := h
  obtain ⟨c⟩ := sound.codes s under (e := ν + e) le_self_add range acts fracs
  exact le_of_eq_of_le (by simp) (lifts (κ := 1) (𝒲 := J.values) p under.word J.J u under.range.2 s.finite acts arrows (fun b => ⟨under.sends b, maps b⟩) c one_pos
    ((one_mul _).trans_le (NNReal.coe_le_coe.2 (le_add_self.trans le_blame))) (fun _ _ _ => (one_mul _).symm) J.rank_map ⟨word.has, word.span.imp fun _ => .imp fun _ => .imp fun _ =>
      .imp_right fun h j m => (h j m).trans (NNReal.coe_le_coe.2 (le_self_add.trans le_blame))⟩ q)

end FormsAsCovers.Summit.Far.Wide
