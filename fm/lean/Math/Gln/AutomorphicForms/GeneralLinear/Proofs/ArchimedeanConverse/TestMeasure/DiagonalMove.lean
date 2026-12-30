import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.UnipotentCommutator
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin adelicBlockEmbed_localEmbed)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

lemma zs_localEmbed (hb : St_bas) (hc : St_cmp) (v : Pl k) (p : ℕ) {u : GL (Fin n) (v.adicCompletion k)} (hu : IsUnipotentTrivialColumns₂ p u) :
    IsUnipotentTrivialColumns₂ p (finitePlaceEmbedding v u : G k n) := by
  refine ⟨uni_jFin hb hc v hu.1, fun a b hbp hab => ?_⟩
  refine (hb k).ext _ _ ?_ fun w => ?_
  · have : pinf ((finitePlaceEmbedding v u : G k n).val a b) = (glInfiniteComponent (finitePlaceEmbedding v u : G k n)).val a b := rfl
    rw [this, ((hc k n).jF v u).1]; simp [hab]
  · have : pv w ((finitePlaceEmbedding v u : G k n).val a b) = (gv w (finitePlaceEmbedding v u : G k n)).val a b := rfl
    rw [this]
    by_cases hw : w = v
    · subst hw
      rw [((hc k n).jF w u).2.1, hu.2 a b hbp hab]; simp
    · rw [((hc k n).jF v u).2.2 w hw]; simp [hab]

lemma conj_jFin (hc : St_cmp) (v : Pl k) (g : G k n) (a : GL (Fin n) (v.adicCompletion k)) :
    g * finitePlaceEmbedding v a = finitePlaceEmbedding v (gv v g * a * (gv v g)⁻¹) * g := by
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, ((hc k n).jF v _).1, ((hc k n).jF v _).1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw
      rw [((hc k n).jF w _).2.1, ((hc k n).jF w _).2.1]; group
    · rw [((hc k n).jF v _).2.2 w hw, ((hc k n).jF v _).2.2 w hw, one_mul, mul_one]

open scoped Matrix.Norms.Operator in
lemma near_j (hc : St_cmp) (u : Pl k) (M : (Ad k)ˣ) (x : GL (Fin n) (u.adicCompletion k)) (hx : x ∈ KO u n)
    (he : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M.val‖) : Near Set.univ 0 M (finitePlaceEmbedding u x : G k n) := by
  refine ⟨by rw [((hc k n).jF u x).1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  by_cases hv : v = u
  · subst hv; rw [((hc k n).jF v x).2.1]; exact ⟨hx, he⟩
  · rw [((hc k n).jF u x).2.2 v hv]
    exact ⟨one_mem _, fun a b => by simp⟩

section
variable {R : Type} [CommRing R]

lemma blockEmbed_partialScalar (M : MatApi R n) (h : m ≤ n) (p : ℕ) (hp : p ≤ m) (s : Rˣ) : up h (blockScalarDiagonal p s : GL (Fin m) R) = blockScalarDiagonal p s := by
  apply Units.ext
  ext a b
  rw [(M.up m h _).2.2.2.2 a b]
  show _ = (diagonal fun a : Fin n => if a.val < p then s.val else 1) a b
  by_cases e : a.val < m ∧ b.val < m
  · rw [dif_pos e]
    show (diagonal fun a : Fin m => if a.val < p then s.val else 1) _ _ = _
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, diagonal_apply_ne]
      intro e'; exact hab (Fin.ext (Fin.mk.inj_iff.mp e'))
  · rw [dif_neg e]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, diagonal_apply_eq, if_neg]
      intro h1; exact e ⟨by omega, by omega⟩
    · rw [if_neg hab, diagonal_apply_ne _ hab]

lemma diagonal_mul_partialScalar_comm (M : MatApi R m) (p : ℕ) (s : Rˣ) (τ : Fin m → Rˣ) : dg τ * blockScalarDiagonal p s = blockScalarDiagonal p s * dg τ := by
  rw [M.dg.2.2.1 p s, ← M.dg.1, ← M.dg.1, mul_comm]
end

lemma move (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hiwa : LocalIwasawaDecomposition₃) (u : Pl k) (p : ℕ) (hp : p ≤ m) (s : (u.adicCompletion k)ˣ)
    (g : G k (m + 1)) (hg : IsUnipotentFromRow m (gv u g)) :
    ∃ k₀ ∈ KO u m, ∃ V : G k (m + 1), IsUnipotentTrivialColumns₂ p V ∧ sup p V = 0 ∧
      g * uh (finitePlaceEmbedding u (k₀⁻¹ * blockScalarDiagonal p s * k₀)) = V * (finitePlaceEmbedding u (blockScalarDiagonal p s) * g) := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif u
  have M := hm (u.adicCompletion k) (m + 1)
  have M' := hm (u.adicCompletion k) m
  obtain ⟨y, a, hy, hga⟩ := (M.qz m m.le_succ _).1 hg
  obtain ⟨l, ⟨y₁, k₀, hy₁, hk₀, ha⟩, -⟩ := hiwa k u m ϖ hϖ a
  set τ : Fin m → (u.adicCompletion k)ˣ := fun j => ϖ ^ l j with hτ
  set U := y * up m.le_succ y₁ with hU
  have hUu : Uni U := by
    have h1 : IsUnipotentTrivialColumns₂ 0 (up m.le_succ y₁) := (M.up m m.le_succ y₁).2.2.1 0 ((M'.z0 y₁).2.1.1 hy₁)
    have h2 : IsUnipotentTrivialColumns₂ 0 y := (M.z0 y).2.1.1 hy.1
    exact (M.z0 _).2.1.2 ((M.zs 0).2.1 _ _ h2 h1)
  obtain ⟨hV1, hV2⟩ := commutator_unipotent_dia_mem_and_sup_eq_zero M p (hp.trans m.le_succ) U hUu s
  refine ⟨k₀, hk₀, finitePlaceEmbedding u (U * blockScalarDiagonal p s * U⁻¹ * (blockScalarDiagonal p s)⁻¹), zs_localEmbed hb hc u p hV1, ?_, ?_⟩
  · rw [sup_jFin hb hc hm, hV2]; exact Prod.ext rfl (RestrictedProduct.single_zero ..)
  · rw [adelicBlockEmbed_localEmbed hc, conj_jFin hc, ← mul_assoc, ← map_mul]
    congr 2
    have e1 : up m.le_succ (k₀⁻¹ * blockScalarDiagonal p s * k₀) = (up m.le_succ k₀)⁻¹ * blockScalarDiagonal p s * up m.le_succ k₀ := by
      rw [map_mul, map_mul, map_inv, blockEmbed_partialScalar M m.le_succ p hp s]
    have e2 : up m.le_succ (dg τ) * blockScalarDiagonal p s = blockScalarDiagonal p s * up m.le_succ (dg τ) := by
      rw [← blockEmbed_partialScalar M m.le_succ p hp s, ← map_mul, ← map_mul, diagonal_mul_partialScalar_comm M']
    have e3 : gv u g = U * up m.le_succ (dg τ) * up m.le_succ k₀ := by
      rw [hga, ha, map_mul, map_mul, hU]; simp only [mul_assoc]
    rw [e1, e3]
    have : U * up m.le_succ (dg τ) * up m.le_succ k₀ * ((up m.le_succ k₀)⁻¹ * blockScalarDiagonal p s * up m.le_succ k₀) *
        (U * up m.le_succ (dg τ) * up m.le_succ k₀)⁻¹ = U * (up m.le_succ (dg τ) * blockScalarDiagonal p s) * (up m.le_succ (dg τ))⁻¹ * U⁻¹ := by group
    rw [this, e2]; group

end GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
