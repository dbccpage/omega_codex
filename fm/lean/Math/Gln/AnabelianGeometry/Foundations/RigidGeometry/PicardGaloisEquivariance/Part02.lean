import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DensityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassTwist
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem Gk_of_le_of_Gk {l : ℕ} [Fact l.Prime] {k1 k2 : FinitePadicSubfield l} (hle : k1.1 ≤ k2.1) (h : Au l) (hh : IsIsometryFixingField k2 h) : IsIsometryFixingField k1 h :=
  ⟨hh.1, fun c hc => hh.2 c (hle hc)⟩

theorem exists_finiteExtension_le_le {l : ℕ} [Fact l.Prime] (k1 k2 : FinitePadicSubfield l) : ∃ k3 : FinitePadicSubfield l, k1.1 ≤ k3.1 ∧ k2.1 ≤ k3.1 := by
  have := k1.2
  have := k2.2
  exact ⟨⟨k1.1 ⊔ k2.1, inferInstance⟩, le_sup_left, le_sup_right⟩

theorem exists_finiteExtension_mem_of_isAlgebraic {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (c : ℂ_[l]) (hc : IsAlgebraic ℚ_[l] c) :
    ∃ k3 : FinitePadicSubfield l, k.1 ≤ k3.1 ∧ c ∈ k3.1 := by
  have := k.2
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {c}) :=
    IntermediateField.adjoin.finiteDimensional hc.isIntegral
  exact ⟨⟨k.1 ⊔ IntermediateField.adjoin ℚ_[l] {c}, inferInstance⟩, le_sup_left,
    (le_sup_right : IntermediateField.adjoin ℚ_[l] {c} ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ_[l] c)⟩

theorem picClassFixedByOpenSubgroup_holds : PicClassFixedByOpenSubgroup := by
  intro l r _ k Ω κ F _ _ _ _ b M τ D K _ C X x hx
  have hc := X.cls.2
  have hx' : x ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (X.Q j z) (X.Q j 0)} := hc ▸ hx
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨j, z, hz, rfl⟩ := hy
    obtain ⟨k3, hk3, hc3⟩ := exists_finiteExtension_mem_of_isAlgebraic k (b.j z) ((b.ok.2.2.2 (b.j z)).1 ⟨z, rfl⟩)
    refine ⟨k3, fun h hh => ⟨Gk_of_le_of_Gk hk3 h hh, ?_⟩⟩
    have hGh := Gk_of_le_of_Gk hk3 h hh
    obtain ⟨z', h1, h2⟩ := X.pl.1.1.cst h hGh z
    have hzz : z' = z := b.j.injective (by rw [h2]; exact hh.2 _ hc3)
    rw [hzz] at h1 h2
    rw [pic_push_df, push_discPlace_eq X h hGh j z z hz h1 h2,
      push_discPlace_eq X h hGh j 0 0 (by simp) (by simp) (by simp)]
  | zero => exact ⟨k, fun h hh => ⟨hh, map_zero _⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨k1, hk1⟩ := hx
    obtain ⟨k2, hk2⟩ := hy
    obtain ⟨k3, h13, h23⟩ := exists_finiteExtension_le_le k1 k2
    refine ⟨k3, fun h hh => ⟨(hk1 h (Gk_of_le_of_Gk h13 h hh)).1, ?_⟩⟩
    rw [map_add, (hk1 h (Gk_of_le_of_Gk h13 h hh)).2, (hk2 h (Gk_of_le_of_Gk h23 h hh)).2]
  | neg x _ hx =>
    obtain ⟨k1, hk1⟩ := hx
    exact ⟨k1, fun h hh => ⟨(hk1 h hh).1, by rw [map_neg, (hk1 h hh).2]⟩⟩
end PadicSections.G.LocalCurveModels
