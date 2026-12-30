import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Kummer
import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.Basic.Padic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part02

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms ProPGrothendieck.MotivicMarkedExtensions.T1 Curve

namespace Lift
variable {p : ℕ} [hp : Fact p.Prime] {X : Curve p} {v : ValuationSubring X.Ω}
  [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v) {Y : X.Cover} {π : PadicAlgCl p} {a : X.Ω}

theorem exists_isDworkRoot : ∃ π : PadicAlgCl p, IsDworkRoot p Φ.abs (algebraMap _ X.Ω π) := by
  have h0 := Nat.sub_pos_of_lt hp.1.one_lt
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-p : PadicAlgCl p) h0
  have e : algebraMap _ X.Ω π ^ (p - 1) = -p := by rw [← map_pow, hπ, map_neg, map_natCast]
  refine ⟨π, Φ.isNonarchimedean, ne_zero_pow h0.ne' (by simp [e, hp.1.ne_zero]), ?_, ?_⟩
  · rw [← pow_lt_one_iff_of_nonneg (Φ.abs.nonneg _) h0.ne', ← map_pow, e, Φ.abs.map_neg,
      ← Φ.mem_nonunits_iff, Φ.isTypeTwo.isPadic.natCast_mem_nonunits]
  · rw [← pow_sub_one_mul hp.1.ne_zero, e, neg_mul]

theorem hasDivisorMod (hY : X.IsEtale Y) {f : Φ.field Y} (h0 : f ≠ 0)
    (h : ∀ U : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (PadicAlgCl p) (Φ.field Y), ∃ t, ∃ e ∈ U.1, e⁻¹ ∈ U.1 ∧ f = t ^ p * e) :
    X.HasDivisorMod p f ∅ := fun w hw => by
  obtain ⟨x, hx, h1⟩ := exists_uniformizer hw
  obtain ⟨t, e, (he : e.1 ∈ w), (hi : e.1⁻¹ ∈ w), rfl⟩ := h ⟨w.comap (algebraMap (Φ.field Y) X.Ω), fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact ((hasOrder_of_isAlgebraic hw ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩) (by simpa)).mem_iff hw).2 le_rfl,
    fun e => absurd ((h1.inv.mem_iff hw).1 (e.ge (ValuationSubring.mem_top
      (⟨x, bot_le (a := Y ⊔ X.geometric) hx⟩⁻¹ : Φ.field Y)))) (by decide)⟩
  have order (f : Φ.field Y) (h0 : f ≠ 0) : ∃ m, X.HasOrder w f m :=
    exists_hasOrder hw (sup_le hY.le X.geometric_le_universalCover f.2) (by simpa)
  obtain ⟨m, hm⟩ := order t (ne_zero_pow hp.1.ne_zero (left_ne_zero_of_mul h0))
  obtain ⟨n, hn⟩ := order e (right_ne_zero_of_mul h0)
  obtain rfl : n = 0 := le_antisymm (neg_nonneg.1 ((hn.inv.mem_iff hw).1 hi)) ((hn.mem_iff hw).1 he)
  exact ⟨_, (hm.pow p).mul hn hw, by simp⟩

theorem exists_hasDivisorMod (coordinate : CoordinateStep) (generic : GenericFibreStep)
    (hY : Φ.IsSmooth Y) {κ R : Type} [Field κ] [Field R] [Algebra κ R] (hR : IsCurve κ R)
    {ρ : PadicAlgCl p → κ} {d : Derivation κ R R} {r : X.Ω → R} (hρ : CurvesPositiveChar.IsConstantResidueMap ρ)
    (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) ρ d r) (hπ : IsDworkRoot p Φ.abs (algebraMap _ X.Ω π))
    (ha : a ∈ Y ⊔ X.geometric) (ha1 : Φ.abs a ≤ 1) (he : IsEtaleClass p κ (r a)) :
    ∃ u ∈ Y ⊔ X.geometric, ∃ b ∈ Y ⊔ X.geometric, Φ.abs u ≤ 1 ∧ Φ.abs b ≤ 1 ∧
      Φ.abs (a - u - (b ^ p - b)) < 1 ∧ X.HasDivisorMod p (1 + algebraMap _ X.Ω π ^ p * u) ∅ := by
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  obtain ⟨_, _, _, -⟩ := coordinate κ R hR
  obtain ⟨galois, g, -, -, hg, -⟩ := generic p X v Φ Y hY.isEtale
  let w := Φ.abs.comp (algebraMap (Φ.field Y) X.Ω).injective
  have res : IsResidueMap w fun f => r f :=
    ⟨fun f f' => Φ.isNonarchimedean f f', fun {f f'} h h' => (hr.1 f f.2 f' f'.2 h h').1,
      fun {f f'} h h' => (hr.1 f f.2 f' f'.2 h h').2.1, fun {f} h => (hr.1 f f.2 f f.2 h h).2.2.1,
      fun z => (hr.2.2 z).elim fun f h => ⟨⟨f, h.1⟩, h.2⟩⟩
  obtain ⟨hx, hx1, -⟩ := hY.good.1.1
  obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p κ ⟨R⟩ d (r Φ.x)
    ((hr.1 _ hx _ hx hx1 hx1).2.2.2.trans (Φ.D_x ▸ res.map_one))).2.1
  obtain ⟨special, s, -, hs⟩ := CurvesPositiveChar.reductionDivisorsAndGenus_holds p X.Ω Φ.abs Φ.D (Φ.field Y) Φ.ne_two Φ.isNonarchimedean
    Φ.abs_algebraMap g Φ.x hg galois Φ.D_x hY.good κ ρ ⟨R⟩ d r K hρ hr hK
  obtain ⟨_, _, _, hg⟩ := hg
  have red : IsReduction (R := R) w (fun f => r f) s g :=
    ⟨res, Φ.abs_algebraMap, fun c h => ⟨_, hr.2.1 c h⟩, hg ▸ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus, special,
      fun f h => (hs _).1 f h fun _ => rfl, fun A hA z hz =>
        ((hs A).2 hA z ((AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_riemannRochSpace _ z).1 hz)).imp fun f h =>
          ⟨⟨Submodule.subset_span h.1, h.2.1⟩, h.2.2⟩⟩
  obtain ⟨u, b, hu, hb, h, h0, hU⟩ := red.exists_kummer (π := π) (a := ⟨a, ha⟩)
    ⟨res.isNonarchimedean, fun e => hπ.ne_zero (congrArg Subtype.val e), hπ.lt_one, Subtype.ext hπ.pow_eq⟩
    ha1 fun P => he P.1 ⟨P.2.2, P.2.1⟩
  exact ⟨u, u.2, b, b.2, hu, hb, h, hasDivisorMod Φ hY.isEtale h0 hU⟩

end Lift

open Lift in
theorem liftStep_of (coordinate : CoordinateStep) (generic : GenericFibreStep)
    (special : SpecialFibreStep) : LiftStep := by
  rintro p hp X v Y a ⟨_, Φ, hY⟩ ha hav he
  have := Φ.isTypeTwo.isPadic.charP
  obtain ⟨hR, ρ, d, hρ, hr⟩ := special p X v Φ Y hY
  obtain ⟨c, hπ⟩ := exists_isDworkRoot Φ
  obtain ⟨u, hu, b, hb, hu1, hb1, hab, hdiv⟩ :=
    exists_hasDivisorMod Φ coordinate generic hY hR hρ hr hπ ha ((Φ.mem_iff a).1 hav) he
  have hπY : algebraMap _ X.Ω c ∈ Y ⊔ X.geometric := (Φ.field Y).algebraMap_mem c
  generalize algebraMap _ X.Ω c = π at hπ hπY hdiv
  have hle := sup_le hY.isEtale.le X.geometric_le_universalCover
  have hf : 1 + π ^ p * u ∈ Y ⊔ X.geometric := add_mem (one_mem _) (mul_mem (pow_mem hπY p) hu)
  obtain ⟨y, hyU, hy⟩ : ∃ y ∈ X.universalCover, (1 + π * y) ^ p = 1 + π ^ p * u := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + π ^ p * u) hp.1.pos
    rw [← hs] at hdiv hf ⊢
    have := (mem_universalCover_iff_hasDivisorMod hp.1.ne_zero
      (ne_zero_pow hp.1.ne_zero hdiv.ne_zero) (hle hf)).2 hdiv
    exact ⟨(s - 1) / π, div_mem (sub_mem this (one_mem _)) (hle hπY),
      by rw [mul_div_cancel₀ _ hπ.ne_zero, add_sub_cancel]⟩
  have hyu := hπ.isogeny_eq_iff.2 hy
  have hy1 := hπ.val_le_of_isogeny (hyu.symm ▸ hu1)
  have near := hyu ▸ hπ.val_isogeny_sub hy1
  have fixed {f : X.Ω} (h : f ∈ Y ⊔ X.geometric) (σ : geometricGroup X Y) : σ.1 f = f := σ.2 ⟨f, h⟩
  obtain ⟨χ, hχ⟩ := hπ.exists_character Φ.mem_iff (fun _ => Φ.mem_nonunits_iff) (geometricGroup X Y) hy1
    (fixed hπY) (fun σ ζ h => fixed (le_sup_right (a := Y)
      (mem_geometric_of_isAlgebraic (isAlgebraic_of_pow_eq_one hp.1.ne_zero h))) σ)
    (fixed (hy.symm ▸ hf))
  simp only [Subgroup.smul_def, AlgEquiv.smul_def] at hχ
  rw [← Φ.mem_iff] at hy1 hb1 hu1
  refine ⟨χ, y + b, ⟨⟨_, isEtale_adjoin (Set.finite_singleton y) (by simpa), fun σ h => (hχ σ).2.2 ?_⟩,
    fun σ h => (hχ σ).2.2 (h.2 y hy1)⟩, add_mem hy1 hb1, ?_,
    fun σ h => by rw [map_add, fixed hb, (hχ σ).2.1 h], fun σ => ?_⟩
  · rw [mem_fixingSubgroup_adjoin.1 h y rfl, sub_self]
    exact zero_mem _
  · have frobenius : (y + b) ^ p - (y ^ p + b ^ p) ∈ v.nonunits :=
      v.coe_mem_nonunits_iff.2 <| (residue_eq_zero_iff
        ((⟨y, hy1⟩ + ⟨b, hb1⟩) ^ p - (⟨y, hy1⟩ ^ p + ⟨b, hb1⟩ ^ p) : v)).1 <| by
          simp only [map_sub, map_add, map_pow, add_pow_char, sub_self]
    rw [← Φ.mem_nonunits_iff] at near hab
    rw [show (y + b) ^ p - (y + b) - a =
      (y + b) ^ p - (y ^ p + b ^ p) - (u - (y ^ p - y)) - (a - u - (b ^ p - b)) by ring]
    exact sub_mem (sub_mem frobenius near) hab
  · rw [map_add, fixed hb, add_sub_add_right_eq_sub]
    exact (hχ σ).1

end MainClauses.AnabelianReciprocity.PadicSection.Covers
