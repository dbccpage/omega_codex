import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Reciprocity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.Lemmas
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.FromReciprocity
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem trivAt_of_isHecke_of_apply_eq_one {l : ℕ} [Fact l.Prime] [Finite ka] (hK : B.IsFunField ka K)
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {M0 : Finset (B.HPlace ka K)}
    {x0 : B.HPlace ka K} (hx0 : x0 ∉ M0) {c : Ide ka K →* (PadicAlgCl l)ˣ} (hc : IsHecke M0 c)
    (h1 : c (piE pi (Finsupp.single x0 1)) = 1) : TrivAt x0 c := by
  intro y hy
  have ha : (((y : B.HPlace ka K → Kˣ) x0 : Kˣ) : K) ≠ 0 := Units.ne_zero _
  obtain ⟨Dc, hDc⟩ := (base_holds ka K hK).2.2.2.2.1 _ ha
  have hv := hDc x0 _ (hpi x0)
  have hpi0 : x0.1.valuation (pi x0 : K) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  have hu : c (y * piE pi (Finsupp.single x0 (-Dc x0))) = 1 := by
    refine hc.2.2 _ (fun v => ?_) (fun v hv' => ?_)
    · by_cases hvx : v = x0
      · subst hvx
        simp only [piE, Subgroup.coe_mul, Pi.mul_apply, Finsupp.single_eq_same, Units.val_mul,
          Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hv]
        rw [← zpow_add₀ hpi0, add_neg_cancel, zpow_zero]
      · simp [piE, hy v hvx, Finsupp.single_apply, Ne.symm hvx]
    · have hvx : v ≠ x0 := fun h => hx0 (h ▸ hv')
      simp [piE, hy v hvx, Finsupp.single_apply, Ne.symm hvx]
  have hsplit : y = (y * piE pi (Finsupp.single x0 (-Dc x0))) * piE pi (Finsupp.single x0 (Dc x0)) := by
    rw [mul_assoc, ← piE_add_eq_mul, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero,
      piE_zero_eq_one, mul_one]
  rw [hsplit, map_mul, hu, one_mul, piE_single_eq_zpow, map_zpow, h1, one_zpow]


def ideleAtPlace (x : B.HPlace ka K) (y : Ide ka K) : Ide ka K :=
  ⟨fun v => if v = x then (y : B.HPlace ka K → Kˣ) v else 1,
    (Set.finite_singleton x).subset fun v hv => by
      by_contra h
      apply hv
      simp only [Set.mem_singleton_iff] at h
      simp [h]⟩

theorem isHecke_erase {l : ℕ} [Fact l.Prime] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch) (x : B.HPlace ka K)
    (hloc : ∀ u : Ide ka K, IsLocU x u → ch u = 1) : IsHecke (M.erase x) ch := by
  refine ⟨hch.1, hch.2.1, fun y hy hM => ?_⟩
  set e := ideleAtPlace x y with he
  have he1 : ch e = 1 := hloc e ⟨fun w hw => by simp [he, ideleAtPlace, hw], by
    simpa [he, ideleAtPlace] using hy x⟩
  have hcomp : ∀ v, ((y * e⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) v =
      if v = x then 1 else (y : B.HPlace ka K → Kˣ) v := by
    intro v
    by_cases hvx : v = x
    · simp [he, ideleAtPlace, hvx]
    · simp [he, ideleAtPlace, hvx]
  have h2 : ch (y * e⁻¹) = 1 := by
    refine hch.2.2 _ (fun v => ?_) (fun v hv => ?_)
    · rw [hcomp v]; split_ifs
      · simp
      · exact hy v
    · rw [hcomp v]; split_ifs with hvx
      · simp
      · exact hM v (Finset.mem_erase.2 ⟨hvx, hv⟩)
  have : y = (y * e⁻¹) * e := by rw [inv_mul_cancel_right]
  rw [this, map_mul, h2, he1, one_mul]

theorem character_eq_one_on_inertia_of_rational_place {l p : ℕ} [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p) [Finite ka] [CharP ka p]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (xi : HE.GK K →* (PadicAlgCl l)ˣ) (M' : Finset (B.HPlace ka K))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hch : IsHecke M' ch) (hG : GalOf pi M' ch xi)
    (x : B.HPlace ka K) (hloc : ∀ u : Ide ka K, IsLocU x u → ch u = 1)
    (x0 : B.HPlace ka K) (hx0 : x0 ∉ M') (hd : x0.deg = 1)
    (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1) (i : HE.GK K) (hi : HE.InertAt i w) :
    xi i = 1 := by
  have hch0 := isHecke_erase hch x hloc
  obtain ⟨⟨N, hN, hNch⟩, -, -⟩ := hch
  set c := ch (piE pi (Finsupp.single x0 1)) with hc
  have hcfin : IsOfFinOrder c⁻¹ :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, by rw [inv_pow, hNch, inv_one]⟩
  obtain ⟨et0, -, ho0, hin0, hfr0⟩ :=
    existsDegreeCharacter_holds l p hp ka K hK (orderOf c⁻¹) hcfin.orderOf_pos c⁻¹ rfl
  obtain ⟨E, hE, hEp⟩ := exists_pow_eq_one_of_isOpen_ker et0 ho0
  obtain ⟨th, ⟨hth, -⟩, hGth⟩ := artinReciprocityCharacters_of_reciprocity tameClassFieldCharacter_bId reciprocity_holds₂ l p hp hlp ka K hK pi hpi ∅ E hE
    (Or.inr rfl) et0 ⟨ho0, fun w hw _ i hi => hin0 w hw i hi, hEp⟩
  have hthx0 : th (piE pi (Finsupp.single x0 1)) = c⁻¹ := by
    rw [← hGth.2.2 x0 (Finset.notMem_empty x0) _ (isFrobeniusOverPlace_chosenFrobenius hp hK x0),
      hfr0 x0 _ (isFrobeniusOverPlace_chosenFrobenius hp hK x0), hd, pow_one]
  have hx0e : x0 ∉ M'.erase x := fun h => hx0 (Finset.mem_of_mem_erase h)
  have hch' : IsHecke (M'.erase x) (ch * th) :=
    isHecke_mul hch0 (isHecke_mono hth (Finset.empty_subset _))
  have htriv : TrivAt x0 (ch * th) := trivAt_of_isHecke_of_apply_eq_one hK pi hpi hx0e hch'
    (by rw [MonoidHom.mul_apply, hthx0, ← hc, mul_inv_cancel])
  obtain ⟨et, -, -, hGe, -⟩ :=
    tameClassFieldCharacter_bCF l p hp hlp ka K hK pi hpi (M'.erase x) x0 (ch * th) hx0e hd hch' htriv
  have hGe' : GalOf pi M' (ch * th) et :=
    ⟨hGe.1, fun w hw hb i hi => hGe.2.1 w hw (fun y hy => hb y (Finset.mem_of_mem_erase hy)) i hi,
      fun v hv g hg => hGe.2.2 v (fun h => hv (Finset.mem_of_mem_erase h)) g hg⟩
  have hGx : GalOf pi M' (ch * th) (xi * et0) := by
    refine ⟨?_, fun w hw hb i hi => ?_, fun v hv g hg => ?_⟩
    · refine Subgroup.isOpen_mono (H₁ := xi.ker ⊓ et0.ker) (fun g hg => ?_) (hG.1.inter ho0)
      rw [MonoidHom.mem_ker, MonoidHom.mul_apply, (MonoidHom.mem_ker).1 hg.1,
        (MonoidHom.mem_ker).1 hg.2, mul_one]
    · rw [MonoidHom.mul_apply, hG.2.1 w hw hb i hi, hin0 w hw i hi, mul_one]
    · rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hG.2.2 v hv g hg,
        hGth.2.2 v (Finset.notMem_empty v) g hg]
  have heq := cFInjL_holds l p hp hlp ka K hK pi hpi M' (ch * th) et (xi * et0) hGe' hGx
  have hwt : w ≠ ⊤ := by
    intro htop
    apply x.2.2
    rw [← hw, htop, below_top_eq_top]
  have hei : et i = 1 := hGe.2.1 w hwt
    (fun y hy hb => Finset.ne_of_mem_erase hy (Subtype.ext (hb.symm.trans hw))) i hi
  rw [heq, MonoidHom.mul_apply, hin0 w hwt i hi, mul_one] at hei
  exact hei

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
