import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Membership

universe u

namespace PadicSections
namespace K

open B

section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isUnif_valuation_eq {V : HPlace k F} {t s : F} (ht : IsUnif V t) (hs : IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

theorem hasOrderBoundAt_iff_valuation_le {P0 : HPlace k F} {D : HDiv k F} {t : F} (ht : IsUnif P0 t) (f : F) :
    HasOrderBoundAt P0 D f ↔ P0.1.valuation f ≤ P0.1.valuation t ^ (-(D P0)) := by
  refine ⟨fun h => h t ht, fun h s hs => ?_⟩
  rw [← isUnif_valuation_eq ht hs]; exact h

theorem hasOrderBoundAwayFrom_add_single_iff (P0 : HPlace k F) (D : HDiv k F) (f : F) :
    HasOrderBoundAwayFrom P0 (D + Finsupp.single P0 1) f ↔ HasOrderBoundAwayFrom P0 D f := by
  have e : ∀ V : HPlace k F, V ≠ P0 → (D + Finsupp.single P0 1 : HDiv k F) V = D V := fun V hV => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hV, add_zero]
  exact ⟨fun h V t hV ht => by rw [← e V hV]; exact h V t hV ht,
    fun h V t hV ht => by rw [e V hV]; exact h V t hV ht⟩

theorem exists_valuation_sub_const_le_of_deg_one (P0 : HPlace k F) (hd : P0.deg = 1) {t x : F} (ht : IsUnif P0 t)
    (hx : P0.1.valuation x ≤ 1) : ∃ c : k, P0.1.valuation (x - algebraMap k F c) ≤ P0.1.valuation t := by
  have h1 : (1 : F) ∈ P0.ring := P0.1.one_mem
  have hxR : x ∈ P0.ring := (P0.1.valuation_le_one_iff x).1 hx
  have he : (Submodule.Quotient.mk (⟨1, h1⟩ : P0.ring) :
      P0.ring ⧸ (P0.max).comap P0.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    show ¬ (P0.1.valuation (1 : F) < 1)
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ he).1 hd (Submodule.Quotient.mk ⟨x, hxR⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : P0.1.valuation (c • (1 : F) - x) < 1 := hc
  have h3 : P0.1.valuation (x - algebraMap k F c) < 1 := by
    rw [← Valuation.map_neg, neg_sub, Algebra.algebraMap_eq_smul_one]; exact h2
  exact ⟨c, ht.2 _ h3⟩

end

end K
end PadicSections

namespace PadicSections
namespace K

open B

section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem orderBoundedAtSubmodule_le_add_single (P0 : HPlace k F) (D : HDiv k F) :
    OrderBoundedAtSubmodule P0 D ≤ OrderBoundedAtSubmodule P0 (D + Finsupp.single P0 1) := by
  refine Submodule.span_le.2 fun f hf => Submodule.subset_span ?_
  intro s hs
  have h0 := Voc_unif_ne_zero P0 hs
  refine (hf s hs).trans ?_
  rw [Finsupp.add_apply, Finsupp.single_eq_same]
  exact zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 h0) hs.1.le (by omega)

theorem exists_hasOrderBoundAt_sub_smul_zpow (P0 : HPlace k F) (D : HDiv k F) (hd : P0.deg = 1) {t : F}
    (ht : IsUnif P0 t) {f : F} (hf : HasOrderBoundAt P0 (D + Finsupp.single P0 1) f) :
    ∃ c : k, HasOrderBoundAt P0 D (f - c • t ^ (-(D P0 + 1))) := by
  have ht0 : P0.1.valuation t ≠ 0 := Voc_unif_ne_zero P0 ht
  have htF : t ≠ 0 := fun h => ht0 (by simp [h])
  rw [hasOrderBoundAt_iff_valuation_le ht, Finsupp.add_apply, Finsupp.single_eq_same] at hf
  have hx : P0.1.valuation (f * t ^ (D P0 + 1)) ≤ 1 := by
    rw [map_mul, map_zpow₀]
    calc _ ≤ P0.1.valuation t ^ (-(D P0 + 1)) * P0.1.valuation t ^ (D P0 + 1) :=
          mul_le_mul' hf le_rfl
      _ = 1 := by rw [← zpow_add₀ ht0]; simp
  obtain ⟨c, hc⟩ := exists_valuation_sub_const_le_of_deg_one P0 hd ht hx
  refine ⟨c, (hasOrderBoundAt_iff_valuation_le ht _).2 ?_⟩
  have e : f - c • t ^ (-(D P0 + 1)) =
      (f * t ^ (D P0 + 1) - algebraMap k F c) * t ^ (-(D P0 + 1)) := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ htF, add_neg_cancel, zpow_zero, mul_one, Algebra.smul_def]
  rw [e, map_mul, map_zpow₀]
  calc _ ≤ P0.1.valuation t * P0.1.valuation t ^ (-(D P0 + 1)) := mul_le_mul' hc le_rfl
    _ = P0.1.valuation t ^ (-(D P0)) := by rw [← zpow_one_add₀ ht0]; congr 1; ring

end

end K
end PadicSections

namespace PadicSections
namespace K

open B

theorem sumSpace_one_point_step_of_mem (hM : MemOrderBoundedSubmodules.{u}) : OrderBoundedSumAddPlace.{u} := by
  intro hB k F _ _ _ _ hF P0 D
  obtain ⟨⟨g, hg⟩, hU, -, -, -, hdeg, -⟩ := hB k F hF
  obtain ⟨t, ht⟩ := hU P0
  have ht0 : P0.1.valuation t ≠ 0 := Voc_unif_ne_zero P0 ht
  have htp : 0 < P0.1.valuation t := pos_iff_ne_zero.2 ht0
  set E : HDiv k F := D + Finsupp.single P0 1 with hE
  have hEP : E P0 = D P0 + 1 := by rw [hE, Finsupp.add_apply, Finsupp.single_eq_same]
  set u : F := t ^ (-(D P0 + 1)) with hu
  have hvu : P0.1.valuation u = P0.1.valuation t ^ (-(D P0 + 1)) := by rw [hu, map_zpow₀]
  have hlt : P0.1.valuation t ^ (-(D P0)) < P0.1.valuation t ^ (-(D P0 + 1)) :=
    zpow_lt_zpow_right_of_lt_one₀ htp ht.1 (by omega)
  obtain ⟨hAD, hOD, hLD⟩ := hM k F P0 D
  obtain ⟨hAE, hOE, hLE⟩ := hM k F P0 E
  have hA : OrderBoundedAwaySubmodule P0 E = OrderBoundedAwaySubmodule P0 D := by
    ext f; rw [hAE, hAD]; exact hasOrderBoundAwayFrom_add_single_iff P0 D f
  have hO1 : OrderBoundedAtSubmodule P0 D ≤ OrderBoundedAtSubmodule P0 E := orderBoundedAtSubmodule_le_add_single P0 D
  have huE : u ∈ OrderBoundedAtSubmodule P0 E := (hOE u).2 ((hasOrderBoundAt_iff_valuation_le ht u).2 (by rw [hvu, hEP]))
  have hO2 : OrderBoundedAtSubmodule P0 E ≤ OrderBoundedAtSubmodule P0 D ⊔ Submodule.span k {u} := by
    intro f hf
    obtain ⟨c, hc⟩ := exists_hasOrderBoundAt_sub_smul_zpow P0 D (hdeg P0) ht ((hOE f).1 hf)
    have hf' : f = (f - c • u) + c • u := by abel
    rw [hf']
    exact Submodule.add_mem_sup ((hOD _).2 hc)
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u))
  have hTle : OrderBoundedSumSubmodule P0 D ≤ OrderBoundedSumSubmodule P0 E := sup_le_sup hA.ge hO1
  have hLle : LSp D ≤ LSp E := by rw [hLD, hLE]; exact inf_le_inf hA.ge hO1
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  have : FiniteDimensional k (LSp E) := (hg.1 E).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, haE, haD⟩ : ∃ a ∈ LSp E, a ∉ LSp D := by
      by_contra hc; push Not at hc
      have := Submodule.finrank_mono (show LSp E ≤ LSp D from hc); omega
    rw [hLE] at haE
    have haA : a ∈ OrderBoundedAwaySubmodule P0 D := hA ▸ haE.1
    have haO : a ∉ OrderBoundedAtSubmodule P0 D := fun h' => haD (hLD ▸ ⟨haA, h'⟩)
    obtain ⟨c, hc⟩ := exists_hasOrderBoundAt_sub_smul_zpow P0 D (hdeg P0) ht ((hOE a).1 haE.2)
    have hc0 : c ≠ 0 := by
      rintro rfl; apply haO; rw [hOD]; simpa using hc
    have huT : u ∈ OrderBoundedAwaySubmodule P0 D ⊔ OrderBoundedAtSubmodule P0 D := by
      have hu' : u = c⁻¹ • a - c⁻¹ • (a - c • u) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul]; abel
      rw [hu']
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left haA))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right ((hOD _).2 hc)))
    unfold OrderBoundedSumSubmodule
    refine le_antisymm (sup_le ?_ ?_) hTle
    · rw [hA]; exact le_sup_left
    · exact hO2.trans (sup_le le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 huT))
  · have hnot : u ∉ OrderBoundedSumSubmodule P0 D := by
      intro hu'
      obtain ⟨a, ha, o, ho, hao⟩ := Submodule.mem_sup.1 hu'
      have hvo : P0.1.valuation o < P0.1.valuation u := by
        rw [hvu]; exact lt_of_le_of_lt (((hOD o).1 ho) t ht) hlt
      have hva : P0.1.valuation a = P0.1.valuation u := by
        have ha' : a = u + -o := by rw [← hao]; abel
        rw [ha']; apply Valuation.map_add_eq_of_lt_left; rwa [Valuation.map_neg]
      have haE : a ∈ LSp E := by
        rw [hLE]; refine ⟨hA ▸ ha, (hOE a).2 ((hasOrderBoundAt_iff_valuation_le ht a).2 ?_)⟩
        rw [hva, hvu, hEP]
      have heq : LSp D = LSp E := Submodule.eq_of_le_of_finrank_eq hLle h.symm
      rw [← heq, hLD] at haE
      have hh := ((hOD a).1 haE.2) t ht
      rw [hva, hvu] at hh
      exact absurd hh (not_le.2 hlt)
    refine ⟨u, hnot, ?_⟩
    unfold OrderBoundedSumSubmodule
    refine le_antisymm (sup_le ?_ ?_) (sup_le hTle ?_)
    · rw [hA]; exact le_sup_left.trans le_sup_left
    · exact hO2.trans (sup_le_sup_right le_sup_right _)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_right huE)

end K
end PadicSections

namespace PadicSections
namespace K

theorem sumSpace_one_point_step : OrderBoundedSumAddPlace.{u} := sumSpace_one_point_step_of_mem memOrderBoundedSubmodules_holds

end K
end PadicSections
