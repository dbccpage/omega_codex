import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ConductorRepartitions

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem sum_addChar_conductorRepartition {R : Type} [Field R] [Finite ka] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka R) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (D : B.HDiv ka K)
    (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    ∑ a ∈ riemannRochFinset (D + fD f), ψ (om (a • conductorRepartition pi K0 D f u)) =
      if ∃ F : K, conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - fD f)
      then ((riemannRochFinset (D + fD f)).card : R) else 0 := by
  have h1 := sum_addChar_linearForm_submodule ψ hψ (riemannRochFinset (D + fD f)) (B.LSp (D + fD f))
    (mem_riemannRochFinset (hfd _)) (differentialLinearForm om (conductorRepartition pi K0 D f u))
  rw [show (∑ a ∈ riemannRochFinset (D + fD f), ψ (om (a • conductorRepartition pi K0 D f u))) =
      ∑ a ∈ riemannRochFinset (D + fD f), ψ (differentialLinearForm om (conductorRepartition pi K0 D f u) a) from rfl, h1]
  have hd := hW.2.2.2.2.2.2.1 (K0 - D - fD f) _ (conductorRepartition_mem_repartitions hpi K0 D f u)
  have he : K0 - (K0 - D - fD f) = D + fD f := by abel
  rw [he] at hd
  by_cases hc : ∃ F : K, conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - fD f)
  · rw [if_pos hc, if_pos (show ∀ a ∈ B.LSp (D + fD f), differentialLinearForm om (conductorRepartition pi K0 D f u) a = 0 from hd.1 hc)]
  · rw [if_neg hc, if_neg (show ¬ ∀ a ∈ B.LSp (D + fD f), differentialLinearForm om (conductorRepartition pi K0 D f u) a = 0 from
      fun h => hc (hd.2 h))]

theorem card_close_to_conductorRepartition [Finite ka] (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D))
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 D : B.HDiv ka K)
    (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    ((riemannRochFinset (K0 - D)).filter fun b =>
        conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD f)).card =
      if ∃ F : K, conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - fD f)
      then (riemannRochFinset (K0 - D - fD f)).card else 0 := by
  split_ifs with h
  · obtain ⟨F, hF⟩ := h
    have hFL : F ∈ B.LSp (K0 - D) :=
      (mem_riemannRochSpace_iff_inL₄ _ _).2 ((conductorRepartition_sub_principal_mem_iff hpi K0 D f u F).1 hF).1
    have hmono : K0 - D - fD f ≤ K0 - D := by
      intro V; simp only [Finsupp.coe_sub, Pi.sub_apply, indicatorDivisor_apply]; split_ifs <;> omega
    symm
    refine Finset.card_bij (fun c _ => c + F) (fun c hc => ?_) (fun c _ c' _ h => by simpa using h)
      (fun b hb => ⟨b - F, ?_, by ring⟩)
    · rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at hc
      rw [Finset.mem_filter, mem_riemannRochFinset (hfd _)]
      refine ⟨(B.LSp (K0 - D)).add_mem ((mem_riemannRochSpace_iff_inL₄ _ _).2 (inL_mono₃ hmono hc)) hFL, ?_⟩
      have : conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka (c + F) =
          (conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F) - PadicSections.K.PrincipalRepartition ka c := by
        funext V; simp only [PadicSections.K.PrincipalRepartition, Pi.sub_apply]; ring
      rw [this]
      exact sub_mem hF hc
    · rw [Finset.mem_filter] at hb
      rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄]
      have : PadicSections.K.PrincipalRepartition ka (b - F) =
          (conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F) - (conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b) := by
        funext V; simp only [PadicSections.K.PrincipalRepartition, Pi.sub_apply]; ring
      have h2 : PadicSections.K.PrincipalRepartition ka (b - F) ∈ PadicSections.K.RrA (K0 - D - fD f) := by
        rw [this]; exact sub_mem hF hb.2
      exact h2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    exact h ⟨b, hb⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
