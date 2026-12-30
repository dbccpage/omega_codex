import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerGrowthNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem rel_ne {A B : G k n → ℂ} {p : ℕ} {h : p ≤ n} (R : Rel p h A B) {g : G k n} (hg : A g ≠ 0) :
    ∃ a : GL (Fin p) k, B (rat (up h a) * g) ≠ 0 := by
  by_contra hc
  push Not at hc
  have := R g (by simp only [hc, norm_zero]; exact summable_zero)
  simp only [hc] at this
  exact hg (this.unique hasSum_zero)

theorem near_j (C : AdelicGLComponentProperties k n) (u : Pl k) (M' : (Ad k)ˣ) {x : GL (Fin n) (u.adicCompletion k)} (h1 : x ∈ KO u n)
    (h2 : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M'.val‖) : Near {u} 0 M' (finitePlaceEmbedding u x : G k n) := by
  refine ⟨by rw [(C.jF u x).1]; simp, fun w hw => (C.jF u x).2.2 w (by simpa using hw), fun w => ?_⟩
  by_cases hw : w = u
  · subst hw; rw [(C.jF w x).2.1]; exact ⟨h1, h2⟩
  · rw [(C.jF u x).2.2 w hw]; exact ⟨one_mem _, fun a b => by simp⟩

theorem chain [AdeleTopologyProperties k] (K : AdelicBasicFacts) {J : ℕ} {c : k} (c0 : c ≠ 0) (φ : AdelicBoundedContinuous k (J + 1)) (cu : IsCuspidalFunction₂ ⇑φ) {y : G k (J + 1)} (hy : φ y ≠ 0) (d : ℕ) (hd : d ≤ J) :
    ∃ γ : GL (Fin J) k, co c (J - d) ⇑φ (rat (up J.le_succ γ) * y) ≠ 0 := by
  induction d with
  | zero => exact ⟨1, by rw [(K.co1 k (J + 1) c).top _ _ (by omega)]; simpa using hy⟩
  | succ d ih =>
    obtain ⟨γ, hγ⟩ := ih (by omega)
    obtain ⟨a, ha⟩ := rel_ne ((K.co4 k (J + 1) c φ c0 cu).1 (J - d) (by omega) (by omega)) hγ
    refine ⟨up (by omega : J - d ≤ J) a * γ, ?_⟩
    rw [map_mul, map_mul, ((K.mat k (J + 1)).reductionTheoryField1.2 _ _ _ _).1, mul_assoc, (by omega : J - (d + 1) = J - d - 1)]
    exact ha

theorem main : AdelicBasicFactsHold → St_gNz := by
  intro K k _ _ _ u J c ϖ M' ψ c0 hϖ hcf hK
  have C := K.cmp k (J + 1)
  have A := K.co1 k (J + 1) c
  have Mu := K.mat (u.adicCompletion k) (J + 1)
  have Mu' := K.mat (u.adicCompletion k) J
  obtain ⟨φb, hb⟩ : ∃ φb : AdelicBoundedContinuous k (J + 1), ⇑φb = ψ := by
    obtain ⟨B, hB⟩ := hcf.bdd
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup ψ hcf.cont B hB, rfl⟩
  have cu : IsCuspidalFunction₂ ψ := (K.cusp k (J + 1) _).1 hcf
  have iv : IsInvariantRationalUnipotentFromRow (J + 1) ψ := fun γ g _ => hcf.inv γ g
  obtain ⟨g, hg⟩ : ∃ g, ψ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hcf.ne (funext h)
  obtain ⟨γ, hγ⟩ := ((K.weakApproximation₄ k (J + 1) {u} M').2.2 g).1
  obtain ⟨g', hg'⟩ : ∃ g', g' = rat γ * g := ⟨_, rfl⟩
  rw [← hg'] at hγ
  have n1 : ψ g' ≠ 0 := by rw [hg']; exact (hcf.inv γ g).symm ▸ hg
  obtain ⟨y0, hy0⟩ : ∃ y, y = g' * (finitePlaceEmbedding u (gv u g'))⁻¹ := ⟨_, rfl⟩
  have y0v : gv u y0 = 1 := by rw [hy0, map_mul, map_inv, (C.jF u _).2.1, mul_inv_cancel]
  have n2 : ψ y0 ≠ 0 := by
    have hu := hγ u (Finset.mem_singleton_self u)
    rw [← hK.2 _ y0 (near_j C u M' hu.1 hu.2), hy0, inv_mul_cancel_right]; exact n1
  obtain ⟨δ, hδ⟩ := chain K c0 φb (hb ▸ cu) (by rw [hb]; exact n2) J le_rfl
  rw [Nat.sub_self, hb] at hδ
  obtain ⟨x, hx⟩ : ∃ x, x = gv u (rat δ : G k J) := ⟨_, rfl⟩
  have gx : gv u (rat (up J.le_succ δ) * y0) = up J.le_succ x := by
    rw [map_mul, y0v, mul_one, hx]
    show GeneralLinearGroup.map _ (GeneralLinearGroup.map _ (up _ δ)) = up _ (GeneralLinearGroup.map _ (GeneralLinearGroup.map _ δ))
    rw [((K.mat k (J + 1)).map _ _).2.1, ((K.mat (Ad k) (J + 1)).map _ _).2.1]
  obtain ⟨y, hy⟩ : ∃ y, y = rat (up J.le_succ δ) * y0 * (finitePlaceEmbedding u (up J.le_succ x))⁻¹ := ⟨_, rfl⟩
  have yv : gv u y = 1 := by rw [hy, map_mul, map_inv, (C.jF u _).2.1, gx, mul_inv_cancel]
  have ge : rat (up J.le_succ δ) * y0 = y * finitePlaceEmbedding u (up J.le_succ x) := by rw [hy, inv_mul_cancel_right]
  obtain ⟨l, ⟨ν, κ, hν, hκ, hd⟩, -⟩ := K.iwasawaStatement k u J ϖ hϖ x
  refine ⟨y, l, yv, mul_ne_zero (fun e => hδ ?_) (zpow_ne_zero _ ?_)⟩
  · have uν : Uni (up J.le_succ ν) := (Mu.z0 _).2.1.2 ((Mu.up J J.le_succ ν).2.2.1 0 ((Mu'.z0 _).2.1.1 hν))
    obtain ⟨u1, -⟩ := GeneralLinearForms.Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (K.bas k) u uν
    rw [ge, hd, map_mul, map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← A.rt]
    have : (fun z => ψ (z * finitePlaceEmbedding u (up J.le_succ κ))) = ψ := funext fun z =>
      hK.1 _ (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.upperLeftEmbedding_mem_maximalCompact K.cmp K.mat u hκ) (((Mu.up J J.le_succ κ).2.1 J le_rfl).2 (Mu'.z0 κ).2.2.2.2.1) z
    rw [this, GeneralLinearForms.Proofs₂.LocalZetaIntegral.comm_v C yv, mul_assoc]
    have h2 := (K.co2 k (J + 1) c φb (hb ▸ iv) 0).2.1 _ (y * finitePlaceEmbedding u (up J.le_succ (dg fun j => ϖ ^ l j))) (((K.mat (Ad k) (J + 1)).z0 _).2.2.1.1 u1)
    rw [hb] at h2
    rw [h2, e, mul_zero]
  · have := (K.q1 k).1 u
    have : 0 < √(q u) := Real.sqrt_pos.2 (by linarith)
    exact_mod_cast this.ne'

end GeneralLinearForms.Proofs₂.WhittakerGrowthNonvanishing
