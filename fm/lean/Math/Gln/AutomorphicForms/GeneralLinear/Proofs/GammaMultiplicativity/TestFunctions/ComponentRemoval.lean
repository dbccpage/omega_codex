import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.LocalEmbeddingContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ComponentRemoval
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalEmbeddingContinuity (jFin_cont)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

noncomputable def st (v : Pl k) (g : G k n) : G k n := g * finitePlaceEmbedding v (gv v g)⁻¹

theorem st_inf (C : AdelicGLComponentProperties k n) (v : Pl k) (g : G k n) : glInfiniteComponent (st v g) = glInfiniteComponent g := by
  rw [st, map_mul, (C.jF v _).1, mul_one]
theorem st_v (C : AdelicGLComponentProperties k n) (v : Pl k) (g : G k n) : gv v (st v g) = 1 := by
  rw [st, map_mul, (C.jF v _).2.1, mul_inv_cancel]
theorem st_u (C : AdelicGLComponentProperties k n) (v : Pl k) (g : G k n) {u : Pl k} (h : u ≠ v) : gv u (st v g) = gv u g := by
  rw [st, map_mul, (C.jF v _).2.2 u h, mul_one]
theorem st_cont (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) : Continuous (st (n := n) v) :=
  continuous_id.mul ((jFin_cont B v).comp (C.cont.2.2 v).inv)

theorem st_mul (C : AdelicGLComponentProperties k n) (v : Pl k) (g h : G k n) : st v (g * h) = st v g * st v h := by
  refine C.ext _ _ ?_ fun u => ?_
  · simp only [map_mul, st_inf C]
  · by_cases hu : u = v
    · subst hu; simp only [map_mul, st_v C, mul_one]
    · simp only [map_mul, st_u C v _ hu]

theorem st_uni (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) {y : G k n} (hy : Uni y) : Uni (st v y) := by
  intro a b hab
  have e1 : ∀ z : G k n, pinf (z.val a b) = (glInfiniteComponent z).val a b := fun z => rfl
  have e2 : ∀ u (z : G k n), pv u (z.val a b) = (gv u z).val a b := fun u z => rfl
  refine B.ext _ _ ?_ fun u => ?_
  · rw [e1, st_inf C, ← e1, hy a b hab]
  · by_cases hu : u = v
    · subst hu
      rw [e2, st_v C]
      by_cases h : a = b <;> simp [h]
    · rw [e2, st_u C v _ hu, ← e2, hy a b hab]

theorem st_sup (hm : St_mat) (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (y : G k n) :
    sup 0 (st v y) = sup 0 y - ev v (pv v (sup 0 y)) := by
  have e1 : ∀ z : G k n, pinf (sup 0 z) = sup 0 (glInfiniteComponent z) := fun z => ((((hm (Ad k) n).map _ pinf).2.2.2 z).2.1 0).symm
  have e2 : ∀ u (z : G k n), pv u (sup 0 z) = sup 0 (gv u z) := fun u z => ((((hm (Ad k) n).map _ (pv u)).2.2.2 z).2.1 0).symm
  refine B.ext _ _ ?_ fun u => ?_
  · rw [map_sub, (B.ev v _).1, sub_zero, e1, st_inf C, e1]
  · by_cases hu : u = v
    · subst hu
      rw [map_sub, (B.ev u _).2.1, sub_self, e2, st_v C]
      unfold sup
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · have : a ≠ b := fun e => by subst e; omega
        simp [this]
      · rfl
    · rw [map_sub, (B.ev v _).2.2 u hu, sub_zero, e2, st_u C v _ hu, e2]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientSlowlyIncreasing → ComplementaryFactorProperties := by
  intro hb hc hm hC hM k _ _ _ v n r c Φ w κ hΦ hI hF hw
  have B := hb k
  have C := hc k n
  obtain ⟨cW, -, tW, -⟩ := hC k n c Φ n hΦ.1 hI 0 (Nat.zero_le _)
  have key : ∀ g, κ g = co c 0 Φ (st v g) / w 1 := fun g => by
    rw [hF.1, st_v C, mul_div_cancel_left₀ _ hw, st, hF.2]
  refine ⟨?_, fun g g' h1 h2 => ?_, fun y g hy => ?_, fun M hL y g h1 h2 => ?_⟩
  · rw [show κ = fun g => co c 0 Φ (st v g) / w 1 from funext key]
    exact (cW.comp (st_cont B C v)).div_const _
  · rw [key, key]
    congr 2
    refine C.ext _ _ ?_ fun u => ?_
    · rw [st_inf C, st_inf C, h1]
    · by_cases hu : u = v
      · subst hu; rw [st_v C, st_v C]
      · rw [st_u C v _ hu, st_u C v _ hu, h2 u hu]
  · rw [key, key, st_mul C, tW _ _ (((hm (Ad k) n).z0 _).2.2.1.1 (st_uni B C v hy)), st_sup hm B C, mul_div_assoc]
  · have hN : Near Set.univ 0 M (st v y) := by
      refine ⟨?_, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
      · rw [st_inf C, h1]; simp
      · by_cases hu : u = v
        · subst hu
          rw [st_v C]
          exact ⟨one_mem _, fun a b => by simp⟩
        · rw [st_u C v _ hu]; exact h2 u hu
    rw [key, key, st_mul C, ((hM k n r c Φ 0 hΦ).2 M hL) _ _ hN]

end GeneralLinearForms.Proofs₂.ComponentRemoval
