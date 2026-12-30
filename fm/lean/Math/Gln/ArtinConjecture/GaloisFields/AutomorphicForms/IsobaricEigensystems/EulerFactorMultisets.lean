import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.VectorForm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.l1b

def E (a b : Multiset ℂ) (x : ℂ) : ℂ := (a.map fun z => (b.map fun y => 1 - z * y * x).prod).prod

theorem eul_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α β x = E (AutomorphicRepresentationsGL.ms α) (AutomorphicRepresentationsGL.ms β) x := by
  simp only [RankinSelbergTheory.eul, E, AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp_def]
  rfl

theorem E_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (b : Multiset ℂ) (x : ℂ) :
    E (∑ i ∈ s, a i) b x = ∏ i ∈ s, E (a i) b x := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp [E]

theorem E_map (a b : Multiset ℂ) (c x : ℂ) : E (a.map (· * c)) b x = E a b (c * x) := by
  simp only [E, Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  ring

theorem core {ι : Type} [Fintype ι] {Lf : ℂ → ℂ} (L p F : ι → ℂ → ℂ) (x : ι → ℝ) (i₀ : ι)
    (hmin : ∀ j, x i₀ ≤ x j) (hLf : Differentiable ℂ Lf) (hp : ∀ j, Differentiable ℂ (p j))
    (hF : ∀ j, Differentiable ℂ (F j)) (h0 : ∀ j, ∀ s : ℂ, 1 ≤ s.re → F j s ≠ 0)
    (hrel : ∀ j, ∀ s : ℂ, 1 < s.re → F j s = p j s * L j s) (hp0 : p i₀ 1 = 0) (R : ℝ)
    (hR : ∀ s : ℂ, R < s.re → (∀ j, 1 < (s + x j).re) ∧ Lf s = ∏ j, L j (s + x j)) : False := by
  let A : ℂ → ℂ := fun s => Lf s * ∏ j, p j (s + x j)
  let C : ℂ → ℂ := fun s => ∏ j, F j (s + x j)
  have hA : Differentiable ℂ A := by
    intro s
    exact (hLf s).mul (DifferentiableAt.fun_finset_prod fun j _ =>
      ((hp j) _).comp s (differentiableAt_id.add_const _))
  have hC : Differentiable ℂ C := by
    intro s
    exact DifferentiableAt.fun_finset_prod fun j _ => ((hF j) _).comp s (differentiableAt_id.add_const _)
  have ev : A =ᶠ[𝓝 ((R + 1 : ℝ) : ℂ)] C := by
    have ho : IsOpen {s : ℂ | R < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine eventuallyEq_of_mem (ho.mem_nhds (by simp)) fun s hs => ?_
    obtain ⟨h1, h2⟩ := hR s hs
    simp only [A, C, h2, fun j => hrel j _ (h1 j), Finset.prod_mul_distrib]
    ring
  have eAC : A = C := AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => hA.analyticAt s)
    (fun s _ => hC.analyticAt s) ev
  have := congrFun eAC ((1 - x i₀ : ℝ) : ℂ)
  have z : A ((1 - x i₀ : ℝ) : ℂ) = 0 := by
    simp only [A]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa using hp0), mul_zero]
  rw [z] at this
  refine Finset.prod_ne_zero_iff.2 (fun j _ => h0 j _ ?_) this.symm
  simp
  linarith [hmin j]

end ArtinGaloisProofs.l1b
