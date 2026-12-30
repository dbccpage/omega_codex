import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Constants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem ne_zero_of_isDivOf {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨-, hU, -, -, hInf, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨V⟩ := @Infinite.nonempty _ hInf
  obtain ⟨t, ht⟩ := hU V
  have h0 := hf V t ht
  rw [map_zero] at h0
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h0.symm

theorem exists_kummerCover_data_one_side (hY : KummerRootDivisor₂) (hZ : MobiusDivisorImageDegree) {k F k' F' : Type} [Field k] [Field F]
    [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (p l : ℕ) (h : F) (A B : HDiv k F)
    (m j : ℕ) (hAB : IsPrimeDegreePair l A B m) (hh : IsDivOf k F h (A - B)) (C : KummerCover k F (l ^ j) h)
    (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (β : HPlace k F ≃ HPlace k' F')
    (hdiv : IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N'))
    (g : ℤ) (hR : HasRiemannRochGenus k C.E g) (hR' : HasRiemannRochGenus k' C'.E g) (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E)
    (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E) (hn₁ : ∃ a : ℕ, n₁ = l ^ a) (hpn : p < n₁)
    (hF : CoreField p k C.E) (hF' : CoreField p k' C'.E) (hT : TIn p l n₁ β₁ mp₁)
    (hkF : IsFunField k F) (hn : ((l ^ j : ℕ) : k) ≠ 0) :
    ∃ (C : KummerCover k F (l ^ j) h) (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (g : ℤ),
      IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N') ∧
      HasRiemannRochGenus k C.E g ∧ HasRiemannRochGenus k' C'.E g ∧
      ∃ (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E) (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E),
        (∃ a : ℕ, n₁ = l ^ a) ∧ p < n₁ ∧ CoreField p k C.E ∧ CoreField p k' C'.E ∧
        TIn p l n₁ β₁ mp₁ ∧
        ∃ (y : C.E) (Z B₀ : HDiv k C.E), IsDivOf k C.E y (Z - B₀) ∧ 0 ≤ Z ∧
          (∀ V, Z V = 0 ∨ B₀ V = 0) ∧ (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧ B₀ ≠ 0 ∧
          ∀ c c' : k, c ≠ c' → ∀ D : HDiv k C.E,
            IsDivOf k C.E ((y - algebraMap k C.E c) / (y - algebraMap k C.E c')) D →
            divisorEquivOfPlaceEquiv β₁ D ∈ Prin k' C'.E → ∃ z : C'.E, FunctionFieldElementDegree k' C'.E z = m := by
  haveI : IsAlgClosed k := hF.1
  haveI : IsAlgClosed k' := hF'.1
  obtain ⟨Z, B₀, hy, hZ0, hZB, hB₀, hB₀0, hdeg⟩ := hY k F hkF l j m h A B hAB hh hn C
  have hB₀p : 0 ≤ B₀ := by
    intro V
    rcases hB₀ V with e | e <;> simp [e]
  have hm : 1 ≤ m := hAB.2.2.2.2.2.1.one_lt.le
  exact ⟨C, f', N', C', g, hdiv, hR, hR', n₁, β₁, mp₁, hn₁, hpn, hF, hF', hT, C.y, Z, B₀, hy, hZ0,
    hZB, hB₀, hB₀0, fun c c' hcc D hD hP =>
      hZ k C.E k' C'.E hF.2.2.2 hF'.2.2.2 β₁ C.y Z B₀ m hy hZ0 hZB hB₀p hdeg hm c c' hcc D hD hP⟩

end G
end PadicSections

end
