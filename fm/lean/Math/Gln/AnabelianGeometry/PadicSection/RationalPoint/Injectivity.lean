import Gln.AnabelianGeometry.PadicSection.RationalPoint.Mochizuki
import Gln.AnabelianGeometry.PadicSection.RationalPoint.MochizukiGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂ Curve MochizukiProPIsomorphism
open scoped Pointwise

namespace MochizukiProPIsomorphism
variable {p : ℕ} [Fact p.Prime] {X : Curve p}

theorem map_eq_one_of_inertial {E : Type} [Group E] {j : X.Galois →* E}
    {C : Set (ValuationSubring X.Ω)} (hj : j.ker = proKernel X C) {w : ValuationSubring X.Ω}
    (hw : IsPlace X.k w) (hC : w ∉ C) {σ : X.Galois} (h : Inertial w σ) : j σ = 1 :=
  hj.ge ⟨⟨σ, ((inertial_iff hw).1 h).2⟩, subset_proPKernel _ ⟨w, hC, hw, h⟩, rfl⟩

theorem restrictConstants_of_proj_eq {B : Constants X} (G : FundamentalGroup B) {s t : X.Galois}
    (h : G.proj s = G.proj t) (c : X.constants) : (X.restrictConstants t c : X.Ω) = s c := by
  obtain ⟨b, hb⟩ := (B.isAlgebraic_iff c).1 (mem_algebraicClosure_iff.1 c.2)
  rw [coe_restrictConstants, ← hb, ← B.ι_res, ← B.ι_res, ← G.π_proj, ← G.π_proj, h]

theorem exists_galois_of_induces (hp : p ≠ 2) {B : Constants X} (G : FundamentalGroup B)
    {θ : X.Ω →ₐ[X.k] X.Ω} (h : Induces .refl G.proj G.proj θ) : ∃ γ : X.Galois, ∀ x, γ x = θ x := by
  have := essFiniteType_of_isCurve X.isCurve
  obtain ⟨θ₀, -, huniq⟩ := exists_induces hp .refl Set.finite_empty G.continuous G.surjective
    (by simpa using G.ker) (exists_proj_mul_ne G) G.continuous G.surjective 0
    (fun w _ hw _ => map_eq_one_of_inertial G.ker hw (Set.notMem_empty w))
    fun _ _ => restrictConstants_of_proj_eq G
  have hid := huniq (.id _ _)
    ⟨fun _ => rfl, fun a => ⟨a, rfl⟩, fun _ _ h => congrArg _ (AlgEquiv.ext h)⟩
  let γ : X.Ω →ₐ[X.F] X.Ω := { θ.toRingHom with commutes' a := (huniq θ h a).trans (hid a).symm }
  exact ⟨.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ), fun _ => rfl⟩

end MochizukiProPIsomorphism

theorem injectivityStep : InjectivityStep := by
  intro p _ X B G C w w' hp hw hw' hrat hD
  have := essFiniteType_of_isCurve X.isCurve
  obtain ⟨Θ, hc, hr, hk, hf, -⟩ := C.fibre w hw hrat
  obtain ⟨Θ', hc', hr', hk', hf', σ, hσ, hne⟩ := C.fibre w' hw' fun γ => by
    obtain ⟨τ, hτ, rfl⟩ := hrat γ
    obtain ⟨τ', hτ', h⟩ := hD.le ⟨τ, hτ, rfl⟩
    exact ⟨τ', hτ', by rw [← G.π_proj, h, G.π_proj]⟩
  have hrange : Θ'.range = Θ.range := by rw [hr, hr', hD]
  let φ := Θ'.codRestrict Θ.range fun s => hrange.le ⟨s, rfl⟩
  have hproj (s t : X.Galois) (h : φ s = Θ.rangeRestrict t) : G.proj s = G.proj t := by
    rw [← hf', ← hf]
    exact congrArg (fun e : Θ.range => C.U.f e) h
  obtain ⟨a, ha⟩ := exists_algebraMap_notMem (L := X.F) hw'
  obtain ⟨s, hs, t, ht, hst⟩ := exists_proj_mul_ne G
  obtain ⟨θ, hθ, -⟩ := exists_induces hp .refl (φ := φ) (j := Θ.rangeRestrict)
    (Set.finite_singleton w) (hc.subtype_mk _) Θ.rangeRestrict_surjective (by simpa using hk)
    ⟨s, hs, t, ht, fun h => hst (by rw [← hf, ← hf]; exact congrArg (fun e : Θ.range => C.U.f e) h)⟩
    (hc'.subtype_mk _) (fun e => (hrange.ge e.2).imp fun _ => Subtype.ext) a
    (fun v _ hv hav h => Subtype.ext (map_eq_one_of_inertial hk' hv
      (fun hm => ha ((hm _ (IntermediateField.algebraMap_mem _ a)).1 hav)) h))
    fun s t h => restrictConstants_of_proj_eq G (hproj s t h)
  obtain ⟨γ, hγ⟩ := exists_galois_of_induces hp G
    ⟨hθ.constants, hθ.range, fun s t h => (hproj s t (hθ.eq s t h).symm).symm⟩
  have hconj : Θ (γ⁻¹ * σ * γ) = Θ' σ :=
    congrArg Subtype.val (hθ.eq σ (γ⁻¹ * σ * γ) fun x => by simp [← hγ])
  by_contra h
  exact hne (by simp [← hconj, map_eq_one_of_inertial hk hw' h hσ])

end MainClauses.AnabelianReciprocity.PadicSection.Point
