import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ConstantTerms.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.CentralElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m p : ℕ}

theorem localToGlobal_integral_aux (hm : St_mat) (hc : St_cmp) (κ : GL (Fin m) (v.adicCompletion k)) (hκ : κ ∈ KO v m) : up m.le_succ κ ∈ KO v (m + 1) := by
  have h1 := ((hc k m).ko v κ).1 hκ
  have key : ∀ (y : GL (Fin m) (v.adicCompletion k)), (∀ a b, ‖y.val a b‖ ≤ 1) → ∀ a b, ‖(up m.le_succ y).val a b‖ ≤ 1 := by
    intro y hy a b
    rw [((hm _ (m + 1)).up m m.le_succ y).2.2.2.2 a b]
    split_ifs
    · exact hy _ _
    · simp
    · simp
  refine ((hc k (m + 1)).ko v _).2 fun a b => ⟨key κ (fun a b => (h1 a b).1) a b, ?_⟩
  have : (up m.le_succ κ).inv = (up m.le_succ κ⁻¹).val := by rw [map_inv]; rfl
  rw [this]
  exact key κ⁻¹ (fun a b => (h1 a b).2) a b

theorem loc (hm : St_mat) (hc : St_cmp) (hp : p ≤ m) (ϖ : (v.adicCompletion k)ˣ) (P : ℂ[X]) (Θu : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ)
    (hU : ∀ (x : Blk (m + 1) p → v.adicCompletion k) g, Θu (uni x * g) = Θu g) (hK : ∀ κ ∈ KO v (m + 1), ∀ g, Θu (g * κ) = Θu g)
    (hP : ∀ g, P.sum (fun j c => c * Θu ((blockScalarDiagonal p ϖ : GL (Fin (m + 1)) _) ^ j * g)) = 0) (b : Fin m → v.adicCompletion k) :
    (∀ (x : Blk m p → v.adicCompletion k) g, Θu (col m b * up m.le_succ (uni x * g)) = Θu (col m b * up m.le_succ g)) ∧
    IsRightSpherical v (fun h => Θu (col m b * up m.le_succ h)) ∧
    ∀ g, P.sum (fun j c => c * Θu (col m b * up m.le_succ ((blockScalarDiagonal p ϖ : GL (Fin m) _) ^ j * g))) = 0 := by
  refine ⟨fun x g => ?_, fun κ hκ g => ?_, fun g => ?_⟩
  · obtain ⟨x', hx'⟩ := step (hm _ (m + 1)) hp (uni x) (Fx_uni₂ x) b
    obtain ⟨x'', hx''⟩ := up_uni (hm _ (m + 1)) x
    rw [map_mul, ← mul_assoc, hx', hx'', mul_assoc, mul_assoc, hU, hU]
  · show Θu (col m b * up m.le_succ (g * κ)) = _
    rw [map_mul, ← mul_assoc, hK _ (localToGlobal_integral_aux hm hc κ hκ)]
  · rw [← hP (col m b * up m.le_succ g)]
    congr 1
    funext j c
    obtain ⟨x', hx'⟩ := step (hm _ (m + 1)) hp ((blockScalarDiagonal p ϖ : GL (Fin m) _) ^ j) (fixesCoordinatesFrom_pow _ (Fx_dia₂ ϖ) j) b
    rw [map_mul, ← mul_assoc, hx', map_pow, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.upperLeftEmbedding_partialScalar hm hp, mul_assoc, mul_assoc, hU]

theorem glob [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hl : AllBlockMatrixIdentities) (hm : St_mat) (hc : St_cmp) (u : Pl k) (p l : ℕ) (ϖ : (u.adicCompletion k)ˣ) (a : Multiset ℂ) (P : ℂ[X])
    (hP : ∀ Θ : G k (p + l + 1) → ℂ, (∀ (x : Blk (p + l + 1) p → Ad k) g, Θ (uni x * g) = Θ g) → Sat u Θ a → ∀ g : G k (p + l + 1),
      P.sum (fun j c => c * Θ ((finitePlaceEmbedding u (blockScalarDiagonal p ϖ) : G k (p + l + 1)) ^ j * g)) = 0)
    (Φ : G k (p + l + 1) → ℂ) (hΦ : Continuous Φ) (hq : IsInvariantRationalUnipotentFromRow (p + l + 1) Φ) (hs : Sat u Φ a) (g : G k (p + l + 1)) (hg : IsUnipotentFromRow (p + l) (gv u g)) :
    ∃ (θ : GL (Fin (p + l)) (u.adicCompletion k) → ℂ) (h₀ : GL (Fin (p + l)) (u.adicCompletion k)),
      (∀ (x : Blk (p + l) p → u.adicCompletion k) g, θ (uni x * g) = θ g) ∧ IsRightSpherical u θ ∧ (∀ g, P.sum (fun j c => c * θ ((blockScalarDiagonal p ϖ : GL (Fin (p + l)) _) ^ j * g)) = 0) ∧
      ∀ y, ct p Φ (g * up (p + l).le_succ (finitePlaceEmbedding u y)) = θ (h₀ * y) := by
  obtain ⟨b, h₀, hbh⟩ := exists_mirabolic_decomposition (hm _ (p + l + 1)) _ hg
  have hpp : ∀ (x : Blk (p + l + 1) p → Ad k) g, ct p Φ (uni x * g) = ct p Φ g := (GeneralLinearForms.GodementJacquet.ConstantTermProperties.pp (i := p) (l := l + 1) hb hl hΦ hq).1
  have hju : ∀ x : Blk (p + l + 1) p → u.adicCompletion k, ∃ Y : Blk (p + l + 1) p → Ad k, finitePlaceEmbedding u (uni x) = uni Y := GeneralLinearForms.GodementJacquet.CentralPolynomialRelation.j_uni (u := u) (i := p) (l := l + 1) hl
  have hsat : Sat u (ct p Φ) a := GeneralLinearForms.GodementJacquet.ConstantTermProperties.sat hb hΦ u a hs
  have hg1 : gv u (g * (finitePlaceEmbedding u (gv u g))⁻¹) = 1 := by
    rw [map_mul, map_inv, ((hc k _).jF u _).2.1, mul_inv_cancel]
  have hcm := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc hg1
  have L := loc (v := u) (m := p + l) (p := p) hm hc (Nat.le_add_right _ _) ϖ P (fun x => ct p Φ (g * (finitePlaceEmbedding u (gv u g))⁻¹ * finitePlaceEmbedding u x)) ?_ ?_ ?_ b
  · refine ⟨_, h₀, L.1, L.2.1, L.2.2, fun y => ?_⟩
    show _ = ct p Φ (g * (finitePlaceEmbedding u (gv u g))⁻¹ * finitePlaceEmbedding u (col (p + l) b * up (p + l).le_succ (h₀ * y)))
    have e : up (p + l).le_succ (finitePlaceEmbedding u y : G k (p + l)) = finitePlaceEmbedding u (up (p + l).le_succ y) := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed hc u y
    rw [e, map_mul (up _), ← mul_assoc, ← hbh, map_mul, ← mul_assoc, inv_mul_cancel_right]
  · intro x y
    obtain ⟨Y, hY⟩ := hju x
    show ct p Φ (_ * finitePlaceEmbedding u (uni x * y)) = _
    rw [map_mul, ← mul_assoc, hcm, mul_assoc, hY, hpp]
  · intro κ hκ y
    show ct p Φ (_ * finitePlaceEmbedding u (y * κ)) = _
    rw [map_mul, ← mul_assoc, hsat.2.1 κ hκ]
  · intro y
    rw [← hP (ct p Φ) hpp hsat (g * (finitePlaceEmbedding u (gv u g))⁻¹ * finitePlaceEmbedding u y)]
    congr 1
    funext j c
    rw [map_mul, ← mul_assoc, hcm, map_pow, mul_assoc]

end GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
