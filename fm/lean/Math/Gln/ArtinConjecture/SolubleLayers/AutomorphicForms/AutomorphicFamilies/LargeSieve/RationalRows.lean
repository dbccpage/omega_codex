import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.AdelicCover
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem count_le {E : Set (Fin r → RamanujanSelberg.Ad k)} (hE : IsCompact E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T l (t : RamanujanSelberg.G k r) (u : AdelicUpperUnipotent k r), IsTor T l t → (∀ v i, 0 ≤ l v i) →
    ∃ S : Finset (Fin r → k), S.card ≤ C * ∏ v ∈ T, RamanujanSelberg.q v ^ (∑ b, l v b) ∧
      ∀ x : Fin r → k, Matrix.vecMul (algebraMap k (RamanujanSelberg.Ad k) ∘ x) (u.1 * t).val ∈ E → x ∈ S := by
  obtain ⟨C, h⟩ := AdelicCoverCount.count hE
  refine ⟨C, C.cast_nonneg, fun T l t u tor pos => ?_⟩
  lift l to RamanujanSelberg.Pl k → Fin r → ℕ using pos
  have m : u.1 ∈ ArtinGaloisProofs.a12_unimod.Uset k r := by rw [← ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact u.2
  have e (i j) : (u.1 * t).val i j = u.1.val i j * t.val j j := by
    rw [Units.val_mul, Matrix.mul_apply]; exact Fintype.sum_eq_single j fun a n => by rw [tor.diag n, mul_zero]
  obtain ⟨S, le, mem⟩ := h T l (u.1 * t).val (fun i v n => Nat.cast_eq_zero.1 (congrFun (tor.off v n) i))
    (fun i => by rw [e, m.2, one_mul]; exact tor.arch i) (fun i v => by rw [e, m.2, one_mul]; exact tor.val v i)
    fun i j h => by rw [e, m.1 h, zero_mul]
  exact ⟨S, by unfold RamanujanSelberg.q; beta_reduce; exact_mod_cast le, mem⟩

end ArtinSoluble.X.Fr.LargeSieve₂
