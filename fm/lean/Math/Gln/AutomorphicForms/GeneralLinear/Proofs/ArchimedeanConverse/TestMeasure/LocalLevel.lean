import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.OuterAutomorphism
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement (invTranspose_mul₁₁ longWeylElement_mul_self invTranspose_blockEmbed map_longElement map_invTranspose₄)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def TT (h : G k m) : G k (m + 1) := wl (m + 1) * transposeInverse₃ (uh h)

theorem TT_mul (a b : G k m) : TT (a * b) = TT a * uh (transposeInverse₃ b) := by
  unfold TT
  rw [map_mul, invTranspose_mul₁₁, mul_assoc]
  congr 2
  exact invTranspose_blockEmbed _ _

theorem gv_TT_eq_wl_mul_tinv (hm : St_mat) (v : Pl k) (h : G k m) : gv v (TT h) = wl (m + 1) * transposeInverse₃ (up m.le_succ (gv v h)) := by
  unfold TT
  rw [map_mul]
  have e1 : gv v (wl (m + 1) : G k (m + 1)) = wl (m + 1) := map_longElement (pv v)
  have e2 : gv v (transposeInverse₃ (uh h)) = transposeInverse₃ (gv v (uh h)) := map_invTranspose₄ (pv v) _
  have e3 : gv v (uh h) = up m.le_succ (gv v h) := ((hm (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ h
  rw [e1, e2, e3]

theorem ginf_TT_eq_wl_mul_tinv (hm : St_mat) (h : G k m) : glInfiniteComponent (TT h) = wl (m + 1) * transposeInverse₃ (up m.le_succ (glInfiniteComponent h)) := by
  unfold TT
  rw [map_mul]
  have e1 : glInfiniteComponent (wl (m + 1) : G k (m + 1)) = wl (m + 1) := map_longElement (pinf (k := k))
  have e2 : glInfiniteComponent (transposeInverse₃ (uh h)) = transposeInverse₃ (glInfiniteComponent (uh h)) := map_invTranspose₄ (pinf (k := k)) _
  have e3 : glInfiniteComponent (uh h) = up m.le_succ (glInfiniteComponent h) := ((hm (Ad k) (m + 1)).map _ (pinf (k := k))).2.1 m m.le_succ h
  rw [e1, e2, e3]

theorem TT_j (hm : St_mat) (hc : AdelicGLComponentProperties k m) (hc' : AdelicGLComponentProperties k (m + 1)) (u : Pl k) (a : GL (Fin m) (u.adicCompletion k)) (h : G k m) :
    TT (finitePlaceEmbedding u a * h) = finitePlaceEmbedding u (rho a) * TT h := by
  refine hc'.ext _ _ ?_ fun v => ?_
  · rw [map_mul, ginf_TT_eq_wl_mul_tinv hm, ginf_TT_eq_wl_mul_tinv hm, map_mul, (hc.jF u a).1, (hc'.jF u _).1, one_mul, one_mul]
  · rw [map_mul, gv_TT_eq_wl_mul_tinv hm, gv_TT_eq_wl_mul_tinv hm, map_mul]
    by_cases hv : v = u
    · subst hv
      rw [(hc.jF v a).2.1, (hc'.jF v _).2.1, map_mul, invTranspose_mul₁₁]
      unfold rho
      calc wl (m + 1) * (transposeInverse₃ (up m.le_succ a) * transposeInverse₃ (up m.le_succ (gv v h)))
          = wl (m + 1) * transposeInverse₃ (up m.le_succ a) * 1 * transposeInverse₃ (up m.le_succ (gv v h)) := by group
        _ = _ := by rw [← longWeylElement_mul_self (n := m + 1)]; group
    · rw [(hc.jF u a).2.2 v hv, (hc'.jF u _).2.2 v hv, one_mul, one_mul]

theorem comm (hc : AdelicGLComponentProperties k n) (u : Pl k) (x : GL (Fin n) (u.adicCompletion k)) (q : G k n) (hq : gv u q = 1) : finitePlaceEmbedding u x * q = q * finitePlaceEmbedding u x := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, (hc.jF u x).1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hv : v = u
    · subst hv; rw [hq, one_mul, mul_one]
    · rw [(hc.jF u x).2.2 v hv, one_mul, mul_one]

theorem on_j (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) (x : GL (Fin n) (u.adicCompletion k)) : IsTrivialOffPlaces S (finitePlaceEmbedding u x : G k n) :=
  ⟨(hc.jF u x).1, fun v hv => (hc.jF u x).2.2 v fun e => hv (by subst e; simpa using hu)⟩

theorem near_j (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) (M : (Ad k)ˣ) (x : GL (Fin n) (u.adicCompletion k)) (hx : x ∈ KO u n)
    (h : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M.val‖) : Near S 0 M (finitePlaceEmbedding u x : G k n) := by
  refine ⟨by rw [(hc.jF u x).1, Units.val_one, sub_self, norm_zero], (on_j hc hu x).2, fun v => ?_⟩
  by_cases hv : v = u
  · subst hv; rw [(hc.jF v x).2.1]; exact ⟨hx, h⟩
  · rw [(hc.jF u x).2.2 v hv]; exact ⟨one_mem _, fun a b => by simp⟩

theorem W1 (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hm : St_mat) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {Λ : G k n → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (q : G k n)
    (y g : GL (Fin n) (u.adicCompletion k)) (hy : Uni y) : Λ (finitePlaceEmbedding u (y * g) * q) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * Λ (finitePlaceEmbedding u g * q) := by
  rw [map_mul, mul_assoc, hT _ _ (((hm (Ad k) n).z0 _).2.1.1 (GeneralLinearForms.Proofs₂.WhittakerBasePoint.uni_jFin hb hc u y hy)) (on_j hc hu y),
    GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization.sup_jFin hb hc (hm (Ad k) n)]

theorem W2 (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M : (Ad k)ˣ} {Λ : G k n → ℂ} (hL : Lev S M Λ) (q : G k n) (hq : gv u q = 1)
    (g x : GL (Fin n) (u.adicCompletion k)) (hx : x ∈ KO u n) (h : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M.val‖) : Λ (finitePlaceEmbedding u (g * x) * q) = Λ (finitePlaceEmbedding u g * q) := by
  rw [map_mul, mul_assoc, comm hc u x q hq, ← mul_assoc]
  exact hL _ _ (near_j hc hu M x hx h)

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
