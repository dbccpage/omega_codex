import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.InertiaCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.UltrafilterConverges
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ActionOnConstants
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FixesConstants

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR Filter Topology

theorem decomposition_le_closure_frobenius_inertia : DecompositionLeFrobeniusInertia := by
  intro p ka K _ _ _ _ _ hp _hK u d F hu hdeg hFr g hg
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hd1 : 1 ≤ d := hFr.1
  have hkeep : ∀ a, g a ∈ u ↔ a ∈ u := by
    intro a
    have h1 : g a ∈ HE.act g u ↔ a ∈ u := by
      show g.symm (g a) ∈ u ↔ a ∈ u
      rw [g.symm_apply_apply]
    rwa [hg] at h1
  have hfix : ∀ x : HE.Cl K, x ^ (p ^ d) = x → g x = x := by
    intro x hx
    have hxk : x ∈ kF (K := K) p := Subfield.subset_closure ⟨d, hd1, hx⟩
    exact decomposition_fixes_finite_constants p K u d hp hu hdeg g hg ⟨x, hxk⟩
      (Subtype.ext (by simp only [SubmonoidClass.coe_pow]; exact hx))
  have hFc : ∀ c ∈ HE.kSet (K := K) p, F c = c ^ (p ^ d) := fun c hc =>
    frobenius_apply_constants hFr ⟨c, Subfield.subset_closure hc⟩
  have hFi : ∀ i : ℕ, ∀ c ∈ HE.kSet (K := K) p, (F ^ i) c = c ^ ((p ^ d) ^ i) := by
    intro i
    induction i with
    | zero => intro c _; simp
    | succ i ih =>
      intro c hc
      rw [pow_succ', AlgEquiv.mul_apply, ih c hc,
        hFc _ ((ConstantSubfieldAlgClosed.kSub (F := K) p).pow_mem hc _), ← pow_mul, ← pow_succ]
  have hFk : ∀ i : ℕ, ∀ a, (F ^ i) a ∈ u ↔ a ∈ u := by
    intro i
    induction i with
    | zero => intro a; simp
    | succ i ih => intro a; rw [pow_succ', AlgEquiv.mul_apply, hFr.2.1, ih]
  have hI : ∀ n : ℕ, ∃ i : ℕ, ∀ c : HE.Cl K, c ^ (p ^ (d * (n + 1).factorial)) = c →
      g c = c ^ ((p ^ d) ^ i) := fun n =>
    exists_acts_as_frobenius_pow_on_roots p hd1 g hfix (Nat.factorial_pos _)
  choose ii hii using hI
  let sq : ℕ → HE.GK K := fun n => F ^ (ii n)
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  obtain ⟨h₀, hT⟩ := absoluteGalois_ultrafilter_tendsto U sq
  set S := Subgroup.closure (insert F {i | HE.InertAt i u})
  have hh₀ : h₀ ∈ S.topologicalClosure := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
    apply mem_closure_of_tendsto hT
    exact Filter.Eventually.of_forall
      (fun n => S.pow_mem (Subgroup.subset_closure (Set.mem_insert F _)) _)
  have hk₀ : ∀ a, h₀ a ∈ u ↔ a ∈ u := by
    intro a
    obtain ⟨n, hn⟩ := (eventually_apply_eq_of_krull_tendsto hT a).exists
    rw [← hn]; exact hFk _ a
  have hc₀ : ∀ c ∈ HE.kSet (K := K) p, h₀ c = g c := by
    intro c hc
    obtain ⟨k, hk, hck⟩ := hc
    have hU : ∀ᶠ n in (U : Filter ℕ), k ≤ n := Ultrafilter.of_le _ (Filter.eventually_ge_atTop k)
    obtain ⟨n, hn1, hn2⟩ := ((eventually_apply_eq_of_krull_tendsto hT c).and hU).exists
    rw [← hn1]
    show (F ^ ii n) c = g c
    have hdiv : k ∣ d * (n + 1).factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) d
    obtain ⟨j, hj⟩ := hdiv
    have hcN : c ^ (p ^ (d * (n + 1).factorial)) = c := by
      rw [hj]; exact ConstantSubfieldAlgClosed.iter p hck j
    rw [hii n c hcN, hFi _ c ⟨k, hk, hck⟩]
  have hin : HE.InertAt (h₀⁻¹ * g) u := by
    apply inertAt_of_fixes_constants u hdeg
    · intro a
      show h₀.symm (g a) ∈ u ↔ a ∈ u
      rw [← hk₀ (h₀.symm (g a)), h₀.apply_symm_apply, hkeep a]
    · intro c hc
      show h₀.symm (g c) = c
      rw [← hc₀ c hc, h₀.symm_apply_apply]
  have hg' : h₀⁻¹ * g ∈ S := Subgroup.subset_closure (Set.mem_insert_of_mem _ hin)
  have hgeq : g = h₀ * (h₀⁻¹ * g) := by group
  rw [← Subgroup.topologicalClosure_coe, SetLike.mem_coe, hgeq]
  exact S.topologicalClosure.mul_mem hh₀ (S.le_topologicalClosure hg')

end FamCut
end G
end PadicSections
