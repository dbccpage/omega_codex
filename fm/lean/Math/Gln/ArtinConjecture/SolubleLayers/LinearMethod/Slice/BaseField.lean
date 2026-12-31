import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.DominantTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.Specialisation
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {B L : BundledLayer D.toR}
open G.TwistRankBound (Sp)
open G (Pair ents diff enough part ev)
open G.Gauge (pmap)

theorem Gen.two_ne (y : Gen X) : (2 : y.V.κ) ≠ 0 := Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)

abbrev Gen.sp (y : Gen X) : Sp y.Ω y.V.κ := ⟨y.V.O, y.V.inc, y.V.red, Subtype.val_injective, fun a => (y.V.isUnit_iff a).2⟩

namespace Can

theorem above_L (s : L.Splits Q) (le : L.U ≤ B.U) : Above B.U L.U (layerLine B Q) (layerLine L Q) (Prod.map id (BundledLayer.res le)) :=
  ⟨s.above le, fun _ => rfl⟩

theorem above_K (s : L.Splits Q) : Above D.K L.U (lnK Q) (layerLine L Q) Prod.fst := by
  refine ⟨?_, fun _ => rfl⟩
  rw [show (fun q => (lnK Q q).w) = fun q : Q => q.1.w from funext fun _ => one_smul (𝔾 p) _]
  exact ⟨s.linesK.distinct, s.lines.distinct, fun z => G.PlaceDescent.smul_mem_prime (L.lift z.2).2 _, fun q v h => s.exists_mem_prime_of_mem_primesUnderProbes ⟨_, q.2, h⟩⟩

variable (M y L Q) in
structure Up : Prop where
  laws : M.Laws
  pure : M.Pure
  anti : y.x.Anti
  reg : M.Reg y.x
  covers : y.Covers ⊥
  univ : M.Universal y Q
  enough : enough (rk D.toR D.K) ≤ Q.card
  splits : L.Splits Q
  unram : UnramOutside D.K L.U y.x.T.S

theorem splits_top (s : L.Splits Q) : (⊤ : D.Layer).Splits Q := ⟨s.distinct, fun q _ => q.split_K1.trans D.K1_le_Kω⟩

theorem eventually_up (hM : M.Laws) (am : M.Ample) (pu : M.Pure) (s : L.Splits Q) (en : enough (rk D.toR D.K) ≤ Q.card) :
    ∀ᶠ y : Gen X in big X, y.x.Anti → Up M Q y L := by
  filter_upwards [hM.eventually_reg am, hM.eventually_universal am (splits_top s), eventually_unram X L,
    eventually_big.2 ⟨⊥, Classical.arbitrary _, fun (_ : Gen X) h _ => h⟩] with y a b c d an
  exact ⟨hM, pu, an, a, d, b (an.thru Q), en, s, c⟩

variable (M y) in
structure BasePair (g : Pair Q y.V.O) : Prop extends SkewPair id (rk D.toR D.K) (pmap y.V.inc g) where
  poly : ∀ t, pminor (g t) = M.BaseFieldPolynomials false y.x Q t
  univ : ∀ N : Pair Q y.V.κ, SkewPair id (rk D.toR D.K) N → Spec (ents (pmap y.V.red g)) (ents N)

namespace BasePair
variable {g : Pair Q y.V.O} (h : BasePair M y g)
include h

theorem poly' (t) : pminor (pmap y.V.inc g t) = y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t := h.poly t ▸ funext fun _ => (y.V.inc.map_det _).symm

theorem spec {N : Pair Q y.V.κ} (k : SkewPair id (rk D.toR D.K) N) : Spec (ents (pmap y.V.inc g)) (ents N) :=
  (Spec.of_inj y.V.inc y.sp.inj y.V.red (ents g)).trans (h.univ N k)

theorem general (en : enough (rk D.toR D.K) ≤ Q.card) : G.General (rk D.toR D.K) (pmap y.V.inc g) := by
  obtain ⟨U, hU⟩ := G.exists_univ y.two_ne (c := (id : Q → Q)) (fun _ => rfl) (rk D.toR D.K)
  exact (hU.general y.two_ne (fun _ => rfl) (G.even_rk le_rfl) (by simpa using en)).of_spec (h.spec hU.toSkewPair) h.rank

end BasePair

theorem full (h : M.Universal y Q) (b) : Full id (rk D.toR D.K) fun k => y.V.red (M.BaseFieldPolynomials b y.x Q k.1 k.2) :=
  fun H k => (h (fun _ => H) fun _ => k).comp (Prod.mk b)

theorem val_map (x : Pt X O) (j : O →+* O') (t b) (L : Fld D) :
    (M.sys t b L).val ((x.map j).to L 1) = j ((M.sys t b L).val (x.to L 1)) := by
  unfold Pt.to; rw [KuriharaNumbers.BoundaryTwist.mul_one, KuriharaNumbers.BoundaryTwist.mul_one]; rfl

namespace Up
variable (u : Up M Q y L)
include u

theorem mono (le : L.U ≤ B.U) : Up M Q y B := { u with splits := u.splits.mono le, unram := fun w hw _ k => le (u.unram w hw k) }

theorem atK (b) : At b .K y.x 1 (lnK Q) := at_K u.splits (u.anti.thru Q) b

theorem atL : At false (.of L) y.x 1 (layerLine L Q) := at_L u.splits (u.anti.thru Q) u.unram

theorem one {b F} {W : ι → PlaceAboveAuxiliaryPrime D} (h : At b F y.x 1 W) (t) : (y.V.inc ∘ M.A t b F y.x 1 W) ∅ = 1 := by
  rw [comp_apply, u.laws.A_empty y.near h t (u.laws.isUnit u.reg t h), map_one]

theorem AL_baseField_eq_part_AK (t) : M.LayerPolynomials (.K D.toR) y.x Q t = part Prod.fst (M.BaseFieldPolynomials false y.x Q t) := by
  refine .trans (.symm ?_) (u.laws.A_comp y.near (u.atK false) t Prod.fst_injective)
  have k := u.mono (B := .K D.toR) L.le_K
  exact u.laws.A_congr y.near k.atL t (fun _ _ => rfl) fun z => ⟨rfl, G.PlaceDescent.mem_prime_symm ((above_K k.splits).mem z)⟩

theorem valuation_bracket_eq_one (b t) {i j} (n : i ≠ j) : y.V.O.valuation (G.br (y.V.inc ∘ M.BaseFieldPolynomials b y.x Q t) i j) = 1 := by
  obtain ⟨U, hU⟩ := G.exists_univ y.two_ne (c := (id : Q → Q)) (fun _ => rfl) (rk D.toR D.K)
  obtain ⟨S, hS⟩ := Sp.of_spec (full u.univ b U hU.toSkewPair)
  generalize M.BaseFieldPolynomials b y.x Q = a at hS
  have : S.R (G.br (y.V.red ∘ a t) i j) (G.br (pminor (U t)) i j) := (hS (t, _)).sub ((hS (t, _)).mul (hS (t, _)))
  rw [G.bracket_principalMinor _ n] at this
  refine (y.V.O.valuation_eq_one_iff (G.br (a t) i j)).1 ((y.V.isUnit_iff _).2 ?_)
  simpa [G.br] using this.ne_zero (neg_ne_zero.2 (mul_ne_zero (hU.ne_zero (fun _ => rfl) t n.symm) (hU.ne_zero (fun _ => rfl) t n)))

theorem exists_specialisation_of_full_family {Ω : Type} [Field Ω] {x : Pt X Ω} (le : y.x.T ≤ x.T) (f : x.IsFull Q) : ∃ S : Sp Ω y.Ω,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F} {W : ι → PlaceAboveAuxiliaryPrime D}, At false F y.x 1 W → (∀ i, (W i).1 ∈ Q) → ∀ t J,
      S.R (M.A t false F x 1 W J) ((y.V.inc ∘ M.A t false F y.x 1 W) J) := by
  obtain ⟨S, _, g, e1, e2⟩ := SliceTheory.exists_common_localRing_of_dominates x.f (y.V.inc.comp (y.x.raise le).f) fun a h => by
    obtain ⟨S, k, j, e⟩ := u.anti.raise le
    rw [e, RingHom.comp_apply, RingHom.comp_apply, f.covers k a h, map_zero, map_zero]
  obtain ⟨z, rfl, e⟩ : ∃ z : Pt X S.A, z.map S.i = x ∧ z.map S.f = (y.x.raise le).map y.V.inc :=
    ⟨⟨x.T, g⟩, congrArg (Pt.mk x.T) e1, congrArg (Pt.mk x.T) e2⟩
  refine ⟨S, fun {ι} _ _ F W h mem t J => ?_⟩
  have n : z.Near := fun a k => S.unit _ <| show (z.map S.f).tw.coef a ≠ 0 from e ▸ (((y.raise le).near a k).map y.V.inc).ne_zero
  have hz : At false F z 1 W := ⟨h.branch, (h.raise le).unram, KuriharaNumbers.KuriharaLevel.isFin_one,
    fun i => S.inj ((f.thru _ (mem i)).trans S.i.map_one.symm), h.distinct⟩
  have v := u.laws.isUnit (y := y.raise le) (u.laws.reg_raise u.covers u.reg le) t (h.raise le)
  have w : IsUnit ((M.sys t false F).val (z.to F 1)) := S.unit _ (by rw [← val_map, e, val_map]; exact (v.map _).ne_zero)
  have c {A A' : Type} [CommRing A] [CommRing A'] (j : A →+* A') : j ∘ (1 : 𝔾 p → A) = 1 := funext fun _ => j.map_one
  have a1 := u.laws.A_map n hz t w S.i fun _ _ => rfl
  have a2 := u.laws.A_map n hz t w S.f fun _ _ => rfl
  have a3 := u.laws.A_map (x := y.x.raise le) (y.raise le).near (h.raise le) t v y.V.inc fun _ _ => rfl
  rw [c] at a1 a2 a3
  rw [← u.laws.A_raise y.near h t le v, ← a3, ← e, a1, a2]
  exact ⟨_, rfl, rfl⟩

theorem exists_base : ∃ g : Pair Q y.V.O, BasePair M y g := by
  obtain ⟨U, hU⟩ := G.exists_univ y.two_ne (c := (id : Q → Q)) (fun _ => rfl) (rk D.toR D.K)
  have : IsLocalHom y.V.red := ⟨fun a h => (y.V.isUnit_iff a).2 h.ne_zero⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := (hU.general y.two_ne (fun _ => rfl) (G.even_rk le_rfl) (by simpa using u.enough)).exists_skew y.Ω
    y.V.red y.V.red_surjective (c := id) (fun _ => rfl) hU.skew (a := fun k => M.BaseFieldPolynomials false y.x Q k.1 k.2) (by
      obtain ⟨Ω, _, _, _, x, le, f, g, _, r, -, h⟩ := u.pure L Q u.splits u.enough y.x.T
      obtain ⟨S, hS⟩ := u.exists_specialisation_of_full_family le f
      replace hS := hS (u.atK false) Subtype.property
      refine fun F hF => ((S.spec fun ⟨t, J⟩ => ?_).trans (Spec.of_inj y.V.inc y.sp.inj (.id _) _)) F (hF Ω g r)
      have k := hS t ∅
      rw [u.one (u.atK false)] at k
      have : S.R (M.BaseFieldPolynomials false x Q t J / _) _ := (hS t J).div k one_ne_zero
      rwa [(h t).2.2.1 J, mul_div_cancel_left₀ _ (k.ne_zero one_ne_zero), div_one] at this) (fun t J => by
      have k := u.mono (B := .K D.toR) L.le_K
      simpa [u.AL_baseField_eq_part_AK, part, Finset.image_image, comp_def, Finset.card_image_of_injective _ (Prod.mk_left_injective _)] using
        u.laws.AL_image_cGal_eq_neg_one_pow_mul y.near t (u.laws.isUnit u.reg t k.atL) k.splits k.unram u.anti (J.image (·, 1))) (full u.univ _ U hU.toSkewPair)
  exact ⟨g, ⟨fun t a b => congrArg y.V.inc (h2 t a b), h3⟩, fun t => funext fun J => congrFun h1 (t, J), fun N k => h4.trans (hU.spec N k)⟩

theorem exists_stable {g : Pair Q y.V.O} (h : BasePair M y g) : ∃ P : Pair (Q × L.Gal) y.Ω, (diff P).rank ≤ rk D.toR L.U ∧
    ∀ t, GaugeRigidity.Stable (pmap y.V.inc g t) (P t) ∧ pminor (P t) = y.V.inc ∘ M.LayerPolynomials L y.x Q t := by
  obtain ⟨Ω, _, _, _, x, le, f, st⟩ := u.pure L Q u.splits u.enough y.x.T
  obtain ⟨S, hS⟩ := u.exists_specialisation_of_full_family le f
  exact GaugeRigidity.exists_stable st (h.general u.enough) (u.one u.atL) (fun t => by rw [h.poly']; exact hS (u.atK false) Subtype.property t)
    (hS u.atL fun z => z.1.2)

end Up
end Can
end ArtinSoluble.L.SliceTheory
