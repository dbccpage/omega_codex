import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem GrdNineBLin_holds : EvaluationLinearAlgebraBound := by
  intro κ M Pt _ _ _ _ ev cl hcl hsurj n v hv hconst
  have hn : n ≤ Module.finrank κ M := by
    simpa using hv.fintype_card_le_finrank
  by_cases hPt : Nonempty Pt
  swap
  · have hz : ∀ K ∈ cl, K = ∅ := fun K _ => Finset.eq_empty_of_forall_notMem
      (fun P _ => hPt ⟨P⟩)
    have hs : ∑ K ∈ cl, ((K.card : ℤ) - 1) ≤ 0 := by
      apply Finset.sum_nonpos
      intro K hK; rw [hz K hK]; simp
    have : (n : ℤ) ≤ Module.finrank κ M := by exact_mod_cast hn
    linarith
  obtain ⟨d0⟩ := hPt
  let base : Finset Pt → Pt := fun K => if h : K.Nonempty then h.choose else d0
  have hbase : ∀ K : Finset Pt, K.Nonempty → base K ∈ K := fun K h => by
    simp only [base, dif_pos h]; exact h.choose_spec
  let SS : Finset (Σ _ : Finset Pt, Pt) := cl.sigma (fun K => K.erase (base K))
  let Ψ : M →ₗ[κ] (SS → κ) := LinearMap.pi (fun x => ev x.1.2 - ev (base x.1.1))
  have hdisj : ∀ K ∈ cl, ∀ K' ∈ cl, ∀ P, P ∈ K → P ∈ K' → K = K' := by
    intro K hK K' hK' P hP hP'
    by_contra hne
    exact Finset.disjoint_left.1 (hcl hK hK' hne) hP hP'
  have hΨs : Function.Surjective Ψ := by
    intro a
    let a' : Pt → κ := fun P =>
      if h : ∃ K ∈ cl, P ∈ K.erase (base K) then a ⟨⟨h.choose, P⟩, by
        simp only [SS, Finset.mem_sigma]; exact ⟨h.choose_spec.1, h.choose_spec.2⟩⟩ else 0
    obtain ⟨w, hw⟩ := hsurj a'
    refine ⟨w, funext fun x => ?_⟩
    obtain ⟨⟨K, P⟩, hx⟩ := x
    have hx' := Finset.mem_sigma.1 hx
    have hKc : K ∈ cl := hx'.1
    have hPK : P ∈ K := Finset.mem_of_mem_erase hx'.2
    have hbK : base K ∈ K := hbase K ⟨P, hPK⟩
    show ev P w - ev (base K) w = a ⟨⟨K, P⟩, hx⟩
    rw [hw K hKc P hPK, hw K hKc _ hbK]
    have h1 : ∃ K' ∈ cl, P ∈ K'.erase (base K') := ⟨K, hKc, hx'.2⟩
    have h2 : ¬ ∃ K' ∈ cl, base K ∈ K'.erase (base K') := by
      rintro ⟨K', hK', hb'⟩
      have e := hdisj K hKc K' hK' _ hbK (Finset.mem_of_mem_erase hb')
      subst e
      exact (Finset.mem_erase.1 hb').1 rfl
    simp only [a', dif_pos h1, dif_neg h2, sub_zero]
    have e := hdisj _ h1.choose_spec.1 K hKc P
      (Finset.mem_of_mem_erase h1.choose_spec.2) hPK
    congr 2
    exact Sigma.ext e (heq_of_eq rfl)
  have hker : ∀ j, v j ∈ LinearMap.ker Ψ := fun j => by
    rw [LinearMap.mem_ker]; funext x
    obtain ⟨⟨K, P⟩, hx⟩ := x
    have hx' := Finset.mem_sigma.1 hx
    have hPK : P ∈ K := Finset.mem_of_mem_erase hx'.2
    show ev P (v j) - ev (base K) (v j) = 0
    rw [hconst j K hx'.1 P hPK (base K) (hbase K ⟨P, hPK⟩), sub_self]
  have hspan : Submodule.span κ (Set.range v) ≤ LinearMap.ker Ψ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hker j)
  have h1 : n ≤ Module.finrank κ (LinearMap.ker Ψ) := by
    have := Submodule.finrank_mono hspan
    rwa [finrank_span_eq_card hv, Fintype.card_fin] at this
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hΨs, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h2
  have h3 : ∑ K ∈ cl, ((K.card : ℤ) - 1) ≤ SS.card := by
    simp only [SS]
    rw [Finset.card_sigma]; push_cast
    apply Finset.sum_le_sum; intro K _
    have := Finset.pred_card_le_card_erase (s := K) (a := base K)
    omega
  omega
