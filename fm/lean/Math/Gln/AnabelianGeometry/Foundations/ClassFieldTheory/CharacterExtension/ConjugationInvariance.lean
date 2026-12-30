import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isFrobeniusOverPlace_conj (x : B.HPlace ka K) (F g : HE.GK K) (hF : IsFrobeniusOverPlace x F) :
    IsFrobeniusOverPlace x (g * F * g⁻¹) := by
  obtain ⟨w, hb, hw⟩ := hF
  refine ⟨HE.act g w, by rw [below_act₅]; exact hb, ?_⟩
  have hact : HE.act g⁻¹ (HE.act g w) = w := by
    ext b
    show g⁻¹ ((g⁻¹)⁻¹ b) ∈ w ↔ b ∈ w
    simp
  have := frobAt_conj_of_frobAt_act g⁻¹ F (HE.act g w) (by rw [hact]; exact hw)
  simpa using this

theorem subgroup_character_conj_invariant {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    {A : Type} [CommGroup A] (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* A) (H : Subgroup (HE.GK K)) (hHo : IsOpen (H : Set (HE.GK K)))
    (et1 : H →* A) (hko : IsOpen ((et1.ker : Subgroup H) : Set H))
    (hfr : ∀ x : B.HPlace ka K, x ∉ M → ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ H),
      et1 ⟨F ^ r, hr⟩ = ch (piE pi (Finsupp.single x 1)) ^ r)
    (g h : HE.GK K) (hh : h ∈ H) (hg : g * h * g⁻¹ ∈ H) :
    et1 ⟨g * h * g⁻¹, hg⟩ = et1 ⟨h, hh⟩ := by
  set N0 : Subgroup (HE.GK K) := et1.ker.map H.subtype with hN0
  have hN0o : IsOpen (N0 : Set (HE.GK K)) := by
    have : (N0 : Set (HE.GK K)) = Subtype.val '' ((et1.ker : Subgroup H) : Set H) := by
      ext y; simp [hN0]
    rw [this]; exact hHo.isOpenMap_subtype_val _ hko
  set N : Subgroup (HE.GK K) := N0 ⊓ N0.comap (MulAut.conj g).toMonoidHom with hN
  have hNo : IsOpen (N : Set (HE.GK K)) := by
    rw [hN, Subgroup.coe_inf]
    refine hN0o.inter ?_
    have hc : Continuous fun y : HE.GK K => g * y * g⁻¹ := by fun_prop
    exact hN0o.preimage hc
  obtain ⟨x, hx, F, hF, hhF⟩ := cFDenL_holds p hp ka K hK N hNo h M
  rw [hN, Subgroup.mem_inf, Subgroup.mem_comap] at hhF
  obtain ⟨hn1, hn2⟩ := hhF
  rw [hN0, Subgroup.mem_map] at hn1 hn2
  obtain ⟨n1, hn1k, hn1e⟩ := hn1
  obtain ⟨n2, hn2k, hn2e⟩ := hn2
  have hFH : F ∈ H := by
    have : F = h * (h⁻¹ * F) := by group
    rw [this]; exact H.mul_mem hh (by rw [← hn1e]; exact n1.2)
  have hF1 := hfr x hx F hF 1 (by rw [pow_one]; exact hFH)
  have hgF : g * F * g⁻¹ ∈ H := by
    have : g * F * g⁻¹ = (g * h * g⁻¹) * ((MulAut.conj g).toMonoidHom (h⁻¹ * F)) := by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group
    rw [this]; exact H.mul_mem hg (by rw [← hn2e]; exact n2.2)
  have hF2 := hfr x hx _ (isFrobeniusOverPlace_conj x F g hF) 1 (by rw [pow_one]; exact hgF)
  have e1 : et1 ⟨h, hh⟩ = et1 ⟨F, hFH⟩ := by
    have : (⟨F, hFH⟩ : H) = ⟨h, hh⟩ * n1 := Subtype.ext (by
      show F = h * (n1 : HE.GK K)
      rw [show (n1 : HE.GK K) = H.subtype n1 from rfl, hn1e]; group)
    rw [this, map_mul, hn1k, mul_one]
  have e2 : et1 ⟨g * h * g⁻¹, hg⟩ = et1 ⟨g * F * g⁻¹, hgF⟩ := by
    have : (⟨g * F * g⁻¹, hgF⟩ : H) = ⟨g * h * g⁻¹, hg⟩ * n2 := Subtype.ext (by
      show g * F * g⁻¹ = g * h * g⁻¹ * (n2 : HE.GK K)
      rw [show (n2 : HE.GK K) = H.subtype n2 from rfl, hn2e]
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group)
    rw [this, map_mul, hn2k, mul_one]
  rw [e1, e2]
  simp only [pow_one] at hF1 hF2
  rw [hF1, hF2]

end FunctionFieldLFunctionRoots
end G
end PadicSections
