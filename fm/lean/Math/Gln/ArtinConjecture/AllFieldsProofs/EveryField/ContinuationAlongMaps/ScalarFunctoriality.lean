import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ConstantTerm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF ArtinAllFields.EF.Companions₂

theorem isScal_comp {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Loc.Curve p} {K : PField p}
    [FiniteDimensional ℚ_[p] K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ]
    [Algebra (Loc.Z2 p) Λ] {M : Loc.Model 𝔈 K} {w : Fin N → ℤ} {b : ℤ} {l : 𝒯.E.𝔸 Λ} {A A' : FiniteBanachAlgebra C}
    (r : A.A →ₐ[C.C] A'.A) {ι : Λ →+* A.A} {c : Vec.Pt K → A.A} (pt : An.IsPt p ι) (anti : StrictAnti w) (hwb : ∀ i, 1 ≤ w i + b)
    (h : An.IsScal C.C M 𝒯.S t b ι l c (An.ref Λ w)) :
    An.IsScal C.C M 𝒯.S t b (r.toRingHom.comp ι) l (r ∘ c) (An.ref Λ w) := by
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have : IsUltrametricDist C.C := .of_normedAlgebra ℚ_[p]
  have rc : Continuous r := by
    let _ : NontriviallyNormedField C.C :=
      ⟨let ⟨a, h⟩ := NormedField.exists_one_lt_norm ℚ_[p]; ⟨algebraMap _ C.C a, by rwa [norm_algebraMap']⟩⟩
    exact LinearMap.continuous_of_finiteDimensional (r.toLinearMap : A.A →ₗ[C.C] A'.A)
  have rsmul (z : ℂ_[p]) (a : A.A) : r (z • a) = z • r a := by
    rw [← algebraMap_smul C.C z a, map_smul, algebraMap_smul]
  let L : A.A →L[ℂ_[p]] A'.A := ⟨⟨⟨r, map_add r⟩, rsmul⟩, rc⟩
  have hι' : IsPoint (r.toRingHom.comp ι) := by
    obtain ⟨M₀, ρ, ρ0, ρ1, k⟩ := pt.point
    obtain ⟨B, B0, hB⟩ := L.bound
    exact ⟨B * M₀, ρ, ρ0, ρ1, fun n a ha => (hB (ι a)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k n a ha) B0.le)⟩
  obtain ⟨n, o⟩ := h.isOver
  obtain ⟨h₀, c₀, u₀⟩ := An.ContinuationRules.exists_under_doms_ref M t anti hwb
  have dom : ∃ h c, An.Under (An.doms N K t h) c fun x =>
      (Loc.algHom (fun _ => b) x.det : ℂ_[p])⁻¹ • ι (An.ref Λ w x) :=
    ⟨h₀, _, (congrArg _ (funext fun g => by
      simp only [map_smul, Function.comp_apply, An.ContinuationRules.reference_eq_algebraMap (Λ := Λ), pt.z2]; rfl)).mp
      (u₀.map (algebraMapCLM ℂ_[p] A.A))⟩
  have alg : ∀ᶠ y in An.farOn C.C 𝔈 𝒯.S t b, Loc.IsAlg y.1.χ :=
    (𝒯.S.of_far (P := fun x => Loc.IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)).filter_mono
      inf_le_left
  refine ⟨h.unit, h.isOver, ?_⟩
  filter_upwards [h.value, An.MeasureScalarRules.of_near ((𝒯.E.eventually_conv pt.point n).and (𝒯.E.eventually_conv hι' n)), alg,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with y a k al pos
  refine ⟨a.1.map r, fun α => ?_⟩
  have e₁ : r (𝒯.E.val ι (l * Op.mu M t 𝒯.S Λ (algebraMap Λ _ ∘ An.ref Λ w) α) y.2) =
      𝒯.E.val (r.toRingHom.comp ι) (l * Op.mu M t 𝒯.S Λ (algebraMap Λ _ ∘ An.ref Λ w) α) y.2 := by
    obtain ⟨x, hx⟩ := o α
    refine ((k.1.hasSum hx).map r rc).unique ((k.2.hasSum hx).congr_fun fun i => (map_smul r _ _).trans (congrArg _ ?_))
    exact pt.point.map_ev (p := p) r rc _ _
  obtain ⟨_, _, u⟩ := An.MeasureScalarRules.under_twist (f := ι ∘ An.ref Λ w)
    ((Function.support_comp_subset (map_zero _) _).trans An.ContinuationRules.support_reference_subset) dom al pos.2
  rw [Function.comp_apply, ← e₁, ← map_mul, ← a.2]
  exact .trans (congrArg (An.tt M t · _) (funext fun x => (rsmul _ _).symm)) (An.tt_map M u L _)

end ArtinAllFieldsProofs.OverconvergentValueMap
