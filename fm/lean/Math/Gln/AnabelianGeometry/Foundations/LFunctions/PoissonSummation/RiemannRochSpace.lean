import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.Repartitions

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem sum_riemannRochFinset_poissonRepartition_eq_ite {R : Type} [Field R] [Finite ka] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka R) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (D f : B.HDiv ka K) (u : divisorQuotientRing f) :
    ∑ a ∈ riemannRochFinset (D + f), ψ (om (a • poissonRepartition pi K0 D f u)) =
      if ∃ F : K, poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - f)
      then ((riemannRochFinset (D + f)).card : R) else 0 := by
  have h1 := sum_addChar_linearForm_submodule ψ hψ (riemannRochFinset (D + f)) (B.LSp (D + f))
    (mem_riemannRochFinset (hfd _)) (differentialLinearForm om (poissonRepartition pi K0 D f u))
  rw [show (∑ a ∈ riemannRochFinset (D + f), ψ (om (a • poissonRepartition pi K0 D f u))) =
      ∑ a ∈ riemannRochFinset (D + f), ψ (differentialLinearForm om (poissonRepartition pi K0 D f u) a) from rfl, h1]
  have hd := hW.2.2.2.2.2.2.1 (K0 - D - f) _ (poissonRepartition_mem_repartitions hpi K0 D f u)
  have he : K0 - (K0 - D - f) = D + f := by abel
  rw [he] at hd
  by_cases hc : ∃ F : K, poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - f)
  · rw [if_pos hc, if_pos (show ∀ a ∈ B.LSp (D + f), differentialLinearForm om (poissonRepartition pi K0 D f u) a = 0 from hd.1 hc)]
  · rw [if_neg hc, if_neg (show ¬ ∀ a ∈ B.LSp (D + f), differentialLinearForm om (poissonRepartition pi K0 D f u) a = 0 from
      fun h => hc (hd.2 h))]

theorem card_poissonRepartition_sub_principal_mem_eq_ite [Finite ka] (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D))
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} (hf : 0 ≤ f)
    (K0 D : B.HDiv ka K) (u : divisorQuotientRing f) :
    ((riemannRochFinset (K0 - D)).filter fun b =>
        poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - f)).card =
      if ∃ F : K, poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - f)
      then (riemannRochFinset (K0 - D - f)).card else 0 := by
  split_ifs with h
  · obtain ⟨F, hF⟩ := h
    have hFL : F ∈ B.LSp (K0 - D) :=
      (mem_riemannRochSpace_iff_inL₄ _ _).2 ((poissonRepartition_sub_principal_mem_iff hpi hf K0 D u F).1 hF).1
    have hmono : K0 - D - f ≤ K0 - D := by
      intro V; have := hf V; simp only [Finsupp.sub_apply, Finsupp.zero_apply] at *; omega
    symm
    refine Finset.card_bij (fun c _ => c + F) (fun c hc => ?_) (fun c _ c' _ h => by simpa using h)
      (fun b hb => ⟨b - F, ?_, by ring⟩)
    · rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at hc
      rw [Finset.mem_filter, mem_riemannRochFinset (hfd _)]
      refine ⟨(B.LSp (K0 - D)).add_mem ((mem_riemannRochSpace_iff_inL₄ _ _).2 (inL_mono₃ hmono hc)) hFL, ?_⟩
      have : poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka (c + F) =
          (poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F) - PadicSections.K.PrincipalRepartition ka c := by
        funext V; simp only [PadicSections.K.PrincipalRepartition, Pi.sub_apply]; ring
      rw [this]
      exact sub_mem hF hc
    · rw [Finset.mem_filter] at hb
      rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄]
      have : PadicSections.K.PrincipalRepartition ka (b - F) =
          (poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F) - (poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b) := by
        funext V; simp only [PadicSections.K.PrincipalRepartition, Pi.sub_apply]; ring
      have h2 : PadicSections.K.PrincipalRepartition ka (b - F) ∈ PadicSections.K.RrA (K0 - D - f) := by
        rw [this]; exact sub_mem hF hb.2
      exact h2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    exact h ⟨b, hb⟩

theorem poisson_summation_riemannRochFinset {R : Type} [Field R] [Finite ka]
    (hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V)) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka R) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (D : B.HDiv ka K) {f : B.HDiv ka K}
    (hf : 0 ≤ f) (c : (divisorQuotientRing f)ˣ → R) :
    ((riemannRochFinset (K0 - D - f)).card : R) * ∑ a ∈ riemannRochFinset (D + f), ∑ᶠ u : (divisorQuotientRing f)ˣ,
        c u * ψ (om (a • poissonRepartition pi K0 D f u)) =
      ((riemannRochFinset (D + f)).card : R) * ∑ b ∈ riemannRochFinset (K0 - D), ∑ᶠ u : (divisorQuotientRing f)ˣ,
        (if poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - f) then c u else 0) := by
  have hR := finite_divisorQuotientRing f (fun V => ⟨_, hpi V⟩) hres
  have : Finite (divisorQuotientRing f)ˣ := Finite.of_injective _ Units.val_injective
  letI : Fintype (divisorQuotientRing f)ˣ := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm, Finset.sum_comm (s := riemannRochFinset (K0 - D))]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, sum_riemannRochFinset_poissonRepartition_eq_ite hW hfd ψ hψ hpi D f u]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_poissonRepartition_sub_principal_mem_eq_ite hfd hpi hf K0 D u]
  split_ifs <;> push_cast <;> ring

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
