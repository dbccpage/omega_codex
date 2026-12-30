import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem gvU (hm : ReductionTheory.St_mat) (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) :=
  ((hm (Ad k) (m + 1)).map _ (pv u)).2.1 m m.le_succ h

theorem giU (hm : ReductionTheory.St_mat) (h : G k m) : glInfiniteComponent (uh h) = up m.le_succ (glInfiniteComponent h) :=
  ((hm (Ad k) (m + 1)).map _ pinf).2.1 m m.le_succ h

theorem comm (hc : AdelicAnalysis.St_cmp) (a b : G k n) (h0 : glInfiniteComponent a = 1 ∨ glInfiniteComponent b = 1) (h : ∀ u, gv u a = 1 ∨ gv u b = 1) :
    a * b = b * a := by
  apply (hc k n).ext
  · rw [map_mul, map_mul]
    rcases h0 with e | e <;> simp [e]
  · intro u
    rw [map_mul, map_mul]
    rcases h u with e | e <;> simp [e]

theorem localComponent_det (u : Pl k) (g : G k n) : pv u (GeneralLinearGroup.det g).val = (gv u g).val.det :=
  RingHom.map_det (pv u) g.val

theorem infinitePart_det (g : G k n) : pinf (GeneralLinearGroup.det g).val = (glInfiniteComponent g).val.det :=
  RingHom.map_det pinf g.val

theorem logDet_mul_eq_add (hl : AdelicAnalysis.AllIdeleLogNormProperties) (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  simp only [lnd, map_mul, (hl k).mul]

theorem logDet_finiteEmbedding (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (v : Pl k) (z : GL (Fin n) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v z) = Real.log ‖z.val.det‖ := by
  have h := (hl k).fin (GeneralLinearGroup.det (finitePlaceEmbedding v z)) {v} (by rw [infinitePart_det, ((hc k n).jF v z).1]; simp)
    (fun u hu => by
      rw [localComponent_det, ((hc k n).jF v z).2.2 u (by simpa using hu)]; simp)
  rw [lnd, h, Finset.sum_singleton, localComponent_det, ((hc k n).jF v z).2.1]

theorem commute_blockEmbed_finEmbed_of_localComponent_eq_one (hc : AdelicAnalysis.St_cmp) (hm : ReductionTheory.St_mat) (v : Pl k) (w : GL (Fin m) (v.adicCompletion k)) (a : G k (m + 1))
    (ha : gv v a = 1) : a * uh (finitePlaceEmbedding v w) = uh (finitePlaceEmbedding v w) * a := by
  apply comm hc
  · right
    rw [giU hm, ((hc k m).jF v w).1, map_one]
  · intro u
    by_cases e : u = v
    · subst e
      exact Or.inl ha
    · right
      rw [gvU hm, ((hc k m).jF v w).2.2 u e, map_one]

theorem jFU (hc : AdelicAnalysis.St_cmp) (hm : ReductionTheory.St_mat) (v : Pl k) (w : GL (Fin m) (v.adicCompletion k)) :
    finitePlaceEmbedding v (up m.le_succ w) = uh (finitePlaceEmbedding v w) := by
  apply (hc k (m + 1)).ext
  · rw [giU hm, ((hc k m).jF v w).1, ((hc k _).jF v _).1, map_one]
  · intro u
    by_cases e : u = v
    · subst e
      rw [gvU hm, ((hc k m).jF u w).2.1, ((hc k _).jF u _).2.1]
    · rw [gvU hm, ((hc k m).jF v w).2.2 u e, ((hc k _).jF v _).2.2 u e, map_one]

theorem scalar_mul_comm₃ {R : Type} [CommRing R] (d : Rˣ) (g : GL (Fin m) R) : blockScalarDiagonal m d * g = g * blockScalarDiagonal m d := by
  have e : (blockScalarDiagonal m d : GL (Fin m) R).val = (d : R) • 1 := by
    show diagonal _ = _
    ext a b
    simp [diagonal_apply, one_apply, a.2]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, e]
  simp

theorem mem_integralGroup_of_embed_mem (hc : AdelicAnalysis.St_cmp) (hm : ReductionTheory.St_mat) (v : Pl k) (c : GL (Fin m) (v.adicCompletion k))
    (h : up m.le_succ c ∈ KO v (m + 1)) : c ∈ KO v m := by
  rw [(hc k _).ko] at h
  rw [(hc k _).ko]
  intro a b
  have h1 := h a.castSucc b.castSucc
  have e1 := ((hm (v.adicCompletion k) (m + 1)).up m m.le_succ c).2.2.2.2 a.castSucc b.castSucc
  have e2 := ((hm (v.adicCompletion k) (m + 1)).up m m.le_succ c⁻¹).2.2.2.2 a.castSucc b.castSucc
  have e3 : (up m.le_succ c).inv = (up m.le_succ c⁻¹).val := by rw [map_inv]; rfl
  rw [e3, e1, e2] at h1
  simpa using h1

end GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence
