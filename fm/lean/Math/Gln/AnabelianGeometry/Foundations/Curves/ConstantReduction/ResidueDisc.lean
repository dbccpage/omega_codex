import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Divisors
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GaussRingUnits

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem constantReduction_disc (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) [Algebra (IsLocalRing.ResidueField w) L] (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (hres : ∀ (c : k) (h : algebraMap k κ c ∈ w),
      algebraMap (IsLocalRing.ResidueField w) L (IsLocalRing.residue w ⟨_, h⟩) = algebraMap k L c)
    (G : PadicSections.V.GoodRed κ w F L) (hGL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hxi : ∀ (xi : L →ₐ[k] κ) (P : B.HPlace κ F),
        (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap κ F (xi a)) < 1) →
        ∀ W : B.HPlace (IsLocalRing.ResidueField w) L, W.1 = w.comap xi.toRingHom → G.RedAt P W)
    (hover : ∀ (P : B.HPlace κ F) (Q : B.HPlace (IsLocalRing.ResidueField w) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)
    (f : G.A) (y : B.HPlace k L)
    (hf : ∀ x, reducedPlace hF hL htr hcomp w hw hk x = y → (f : F) ∈ x.1) :
    G.res f ∈ y.1 ∧ ∀ x, reducedPlace hF hL htr hcomp w hw hk x = y →
      w.valuation (vl x (f : F) - algebraMap k κ (vl y (G.res f))) < 1 := by
  have hset := isClosedEquicharValuedField_of_trdeg_one w hw hk htr
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hC := isClosedEquicharValuedField_iff_closedRankOne.1 hset
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ F hF
  set rp := reducedPlace hF hL htr hcomp w hw hk with hrp
  set tR := placeOverConstantResidueField (L := L) w hw hk htr hres with htR
  have hinj : Function.Injective tR := by
    intro a b hab
    exact Subtype.ext (congrArg (fun V : B.HPlace (IsLocalRing.ResidueField w) L => V.1) hab)
  have hat : ∀ V, G.RedAt V (tR (rp V)) := fun V =>
    constantReduction_redAt hF hL htr hcomp w hw hk hres G hxi hover V
  have hdisc : ∀ V, G.RedAt V (tR y) → rp V = y := fun V hV =>
    hinj ((h V (hdeg V)).2 _ _ (hat V) hV)
  have hZ := PadicSections.G.FrobeniusTraceConstantExtension.discUnitReductionVanishing_holds κ w F L hC G hND h (tR y)
  have hun : ∀ g : G.A, G.res g ≠ 0 → G.A.valuation (g : F) = 1 := by
    intro g hg
    by_contra hne
    exact hg ((G.res_eq_zero g).2 (lt_of_le_of_ne ((G.A.valuation_le_one_iff _).2 g.2) hne))
  have P1 : ∀ g : G.A, (∀ x, rp x = y → (g : F) ∈ x.1) → G.res g ∈ y.1 := by
    intro g hg
    by_cases h0 : G.res g = 0
    · rw [h0]; exact y.1.zero_mem
    · have := (hZ g g.2 (hun g h0) (fun V hV => hg V (hdisc V hV))).1
      rw [PadicSections.V.Defs_red_mem G g.2] at this
      exact this
  refine ⟨P1 f hf, fun x hx => ?_⟩
  have hfy := P1 f hf
  set c := vl y (G.res f) with hc
  have hcy := valuation_sub_vl_lt_one hL y _ hfy
  have hcA : algebraMap κ F (algebraMap k κ c) ∈ G.A := (G.int_iff _).2 (hk c)
  have hrc : G.res ⟨_, hcA⟩ = algebraMap k L c := by
    obtain ⟨h1, h2⟩ := hGL (algebraMap k L c)
    have : (⟨_, hcA⟩ : G.A) = ⟨_, h1⟩ := Subtype.ext (hcomp c).symm
    rw [this, h2]
  set g : G.A := f - ⟨_, hcA⟩ with hgdef
  have hfx : (f : F) ∈ x.1 := hf x hx
  have hgx : (g : F) ∈ x.1 := x.1.sub_mem hfx (x.2.1 _)
  have hvg : vl x (g : F) = vl x (f : F) - algebraMap k κ c := by
    apply vl_eq_of_isFunField_of_valuation_lt_one hF
    rw [show (g : F) - algebraMap κ F (vl x (f : F) - algebraMap k κ c) =
        (f : F) - algebraMap κ F (vl x (f : F)) by
      show (f : F) - algebraMap κ F (algebraMap k κ c) - _ = _
      rw [map_sub]; ring]
    exact valuation_sub_vl_lt_one hF x _ hfx
  have hrg : G.res g = G.res f - algebraMap k L c := by rw [hgdef, map_sub, hrc]
  rw [← hvg]
  by_contra hb
  push Not at hb
  set b := vl x (g : F) with hbdef
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb
    exact absurd hb (not_le.2 zero_lt_one)
  have hbinv : b⁻¹ ∈ w := by
    rw [← w.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hb
  have hbA : algebraMap κ F b⁻¹ ∈ G.A := (G.int_iff _).2 hbinv
  set h' : G.A := g * ⟨_, hbA⟩ with hh'
  have hh'x : (h' : F) ∈ x.1 := x.1.mul_mem _ _ hgx (x.2.1 _)
  have hvh : vl x (h' : F) = 1 := by
    show vl x ((g : F) * algebraMap κ F b⁻¹) = 1
    rw [vl_mul_of_isFunField hF x _ _ hgx (x.2.1 _), ConstantResidueValue.placeValue_algebraMap₅, ← hbdef, mul_inv_cancel₀ hb0]
  have hxh : x.1.valuation ((h' : F) - 1) < 1 := by
    have := valuation_sub_vl_lt_one hF x _ hh'x
    rwa [hvh, map_one] at this
  have hry : y.1.valuation (G.res h') < 1 := by
    rw [hh', map_mul, map_mul, hrg]
    have h2 : G.res ⟨_, hbA⟩ ∈ y.1 := by
      rw [G.res_const b⁻¹ hbinv]
      exact (tR y).2.1 _
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((y.1.valuation_le_one_iff _).2 h2)) hcy
  set e : G.A := h' - 1 with he
  have hre : G.res e = G.res h' - 1 := by rw [he, map_sub, map_one]
  have hre0 : G.res e ≠ 0 := by
    intro h0
    rw [hre, sub_eq_zero] at h0
    rw [h0, map_one] at hry
    exact lt_irrefl _ hry
  have hreg : ∀ V, G.RedAt V (tR y) → (e : F) ∈ V.1 := by
    intro V hV
    have hVy := hdisc V hV
    have hfV : (f : F) ∈ V.1 := hf V hVy
    have hgV : (g : F) ∈ V.1 := V.1.sub_mem hfV (V.2.1 _)
    exact V.1.sub_mem (V.1.mul_mem _ _ hgV (V.2.1 _)) V.1.one_mem
  have hZe := (hZ e e.2 (hun e hre0) hreg).2.1 ⟨x, hx ▸ hat x, hxh⟩
  rw [PadicSections.V.Defs_red_mem G e.2] at hZe
  have hZe' : y.1.valuation (G.res h' - 1) < 1 := by
    have : G.res ⟨(e : F), e.2⟩ = G.res h' - 1 := hre
    rw [this] at hZe
    exact hZe
  have h1 : y.1.valuation (1 : L) < 1 := by
    have : (1 : L) = G.res h' - (G.res h' - 1) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hry hZe')
  rw [map_one] at h1
  exact lt_irrefl _ h1

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
