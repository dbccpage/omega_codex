import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.IntegralElements
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.UnitNonvanishing
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem tendsto_polar_coeff_zero (y : K) : Tendsto (fun p : PolarIndex r => po (L.co y) p) cofinite (nhds 0) := by
  have ht := ((L.rg (L.co y)).1 ⟨y, rfl⟩).2
  have hn : Tendsto (fun n : ℕ => -((n : ℤ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  rw [← Filter.coprod_cofinite]
  refine Tendsto.sup ?_ ?_
  · rw [Filter.cofinite_eq_bot, Filter.comap_bot]; exact tendsto_bot
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ j, ∀ᶠ n : ℕ in atTop, dist (L.co y j (-((n : ℤ) + 1))) 0 < ε := fun j =>
      (Metric.tendsto_nhds.1 ((ht j).comp hn)) ε hε
    have h2 : ∀ᶠ n : ℕ in cofinite, ∀ j, dist (L.co y j (-((n : ℤ) + 1))) 0 < ε := by
      rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_all.2 h1
    filter_upwards [h2.comap Prod.snd] with p hp
    exact hp p.1

def LaurentCoeffAddHom₃ (j : Fin (r + 1)) (n : ℤ) : K →+ ℂ_[l] := (Pi.evalAddMonoidHom (fun _ => ℂ_[l]) n).comp
    ((Pi.evalAddMonoidHom (fun _ => ℤ → ℂ_[l]) j).comp L.co)

theorem laurentCoeffAddHom_apply (j : Fin (r + 1)) (n : ℤ) (x : K) : LaurentCoeffAddHom₃ L j n x = L.co x j n := rfl

theorem continuous_ev₂ (j : Fin (r + 1)) (n : ℤ) : Continuous (LaurentCoeffAddHom₃ L j n) :=
  AddMonoidHomClass.continuous_of_bound (LaurentCoeffAddHom₃ L j n) 1 fun x => by
    rw [one_mul, laurentCoeffAddHom_apply]; exact norm_co_le_norm₂ L x j n
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem norm_coeff_ex_fn_le_one (p : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) : ‖C.co (X.ex (X.fn p)) j n‖ ≤ 1 := by
  rw [X.xp.2.1 p]; exact (D.ec p).2.2.2 j n

theorem norm_ex_fn_le_one (p : PolarIndex r) : ‖X.ex (X.fn p)‖ ≤ 1 :=
  (C.nr _ 1 zero_le_one).2 fun j n => norm_coeff_ex_fn_le_one X p j n

theorem ex_fn_mem_A (p : PolarIndex r) : X.ex (X.fn p) ∈ C.A := by
  rw [(C.ft _).1]
  intro j n
  rw [X.xp.2.1 p, X.pl.2.1]
  have h00 : (D.a p 0 0 : ℂ_[l]) = 0 := by rw [(D.ec p).2.1]; rfl
  by_cases hp : p ∈ D.Γ
  · have h0 : D.a p = 0 := (D.ec p).1 hp
    simp [h0, po]
  · have hf : (fun p' : PolarIndex r => po (fun j n => (D.a p j n : ℂ_[l])) p' * ((IntegerSubring₃ k).subtype (D.a p' j n))) =
        fun p' => if p' = p then (D.a p j n : ℂ_[l]) else 0 := by
      funext p'
      by_cases hp' : p' ∈ D.Γ
      · have h0 : D.a p' = 0 := (D.ec p').1 hp'
        have hne : p' ≠ p := fun h => hp (h ▸ hp')
        simp [h0, hne]
      · have h1 := (D.ec p).2.2.1 p' hp' hp
        have h2 : po (fun j n => (D.a p j n : ℂ_[l])) p' = ((po (D.a p) p' : IntegerSubring₃ k) : ℂ_[l]) := rfl
        rw [h2, h1]
        split_ifs with h
        · subst h; simp
        · simp
    rw [hf]
    beta_reduce
    split_ifs with hn0
    · rw [h00, sub_zero]; exact hasSum_ite_eq p _
    · rw [sub_zero]; exact hasSum_ite_eq p _

theorem eq_const_add_tsum_polar {y : K} (hy : y ∈ C.A) :
    Summable (fun p : PolarIndex r => C.c (po (C.co y) p) * X.ex (X.fn p)) ∧
    y = C.c (C.co y 0 0) + ∑' p, C.c (po (C.co y) p) * X.ex (X.fn p) := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have hb : ∀ p, ‖C.c (po (C.co y) p) * X.ex (X.fn p)‖ ≤ ‖po (C.co y) p‖ := fun p =>
    (norm_mul_le _ _).trans (by
      have := norm_laurent_const_le₃ C.toLr (po (C.co y) p)
      have := norm_ex_fn_le_one X p
      nlinarith [norm_nonneg (C.c (po (C.co y) p)), norm_nonneg (X.ex (X.fn p))])
  have hs : Summable (fun p : PolarIndex r => C.c (po (C.co y) p) * X.ex (X.fn p)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm hb (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_polar_coeff_zero C.toLr y)))
  refine ⟨hs, eq_of_laurent_co_eq C.toLr ?_⟩
  funext j n
  have hA := ((C.ft y).1.1 hy) j n
  rw [X.pl.2.1] at hA
  have hS := hs.hasSum.map _ (continuous_ev₂ C.toLr j n)
  have hS' : HasSum (fun p => po (C.co y) p * (IntegerSubring₃ k).subtype (D.a p j n))
      (LaurentCoeffAddHom₃ C.toLr j n (∑' p, C.c (po (C.co y) p) * X.ex (X.fn p))) := by
    convert hS using 1
    funext p
    simp only [Function.comp_def, laurentCoeffAddHom_apply]
    rw [co_const_mul C.toLr, X.xp.2.1 p]
    rfl
  have heq := hA.unique hS'
  rw [laurentCoeffAddHom_apply] at heq
  rw [map_add, Pi.add_apply, Pi.add_apply, ← heq, C.cs]
  ring
end
end PadicSections.G.LocalCurveModels
