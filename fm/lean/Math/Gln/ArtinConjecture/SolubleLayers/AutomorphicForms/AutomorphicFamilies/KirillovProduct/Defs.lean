import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
noncomputable section
namespace ArtinSoluble.X.Kir
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : AdelicSymplecticBasics.Pl K}

def ip (W W' : GG (n + 1) v → ℂ) : ℂ := AutomorphicRepresentationsGL.intN fun h : GG n v => W (emb n.le_succ h) * conj (W' (emb n.le_succ h))

structure Ok (M : Set (GG (n + 1) v → ℂ)) : Prop where
  add : ∀ W ∈ M, ∀ W' ∈ M, ∀ X ∈ M, W + W' ∈ M → ip (W + W') X = ip W X + ip W' X
  inv : ∀ W ∈ M, ∀ W' ∈ M, ∀ g, ip (fun a => W (a * g)) (fun a => W' (a * g)) = ip W W'
  zero : ∀ W ∈ M, ip W W = 0 → W = 0

theorem Ok.shift {M M' : Set (GG (n + 1) v → ℂ)} (o : Ok M) (d : Fin (n + 1) → (AdelicSymplecticBasics.Fv K v)ˣ) (h : ∀ W ∈ M', ∀ r, (fun g => W (dg d * g * r)) ∈ M) : Ok M' := by
  have m {W} (k : W ∈ M') : (fun g => W (dg d * g)) ∈ M := by simpa only [mul_one] using h W k 1
  obtain ⟨d', r, e⟩ : ∃ d' r, ∀ g : GG n v, dg d * (emb n.le_succ g * r) = emb n.le_succ (dg d' * g) := by
    refine ⟨fun i => d i.castSucc, (dg fun i => if i.1 < n then 1 else d i)⁻¹, fun g => ?_⟩
    rw [← mul_assoc, mul_inv_eq_iff_eq_mul]
    refine Units.ext (Matrix.ext fun i j => ?_)
    simp only [Units.val_mul, diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal, emb_val, upperLeftEmbedMatrix_apply]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne']
  obtain ⟨c, hc, c0⟩ : ∃ c : ℂ, (∀ f : GG n v → ℂ, AutomorphicRepresentationsGL.intN (fun h => f (dg d' * h)) = c * AutomorphicRepresentationsGL.intN f) ∧ c ≠ 0 :=
    ⟨_, LocalLanglandsCorrespondence.psi.intN_dg_mul d', Complex.ofReal_ne_zero.2 (pow_pos (LocalLanglandsCorrespondence.psi.δnh_pos _) 2).ne'⟩
  have k {W W'} (a : W ∈ M') (b : W' ∈ M') (x) : ip (fun g => W (dg d * g)) (fun g => W' (dg d * g)) = c * ip (fun g => W (g * x)) fun g => W' (g * x) := by
    rw [← o.inv _ (m a) _ (m b) (r * x), ip, ip, ← hc]; simp only [← e, mul_assoc]
  have k1 {W W'} (a : W ∈ M') (b : W' ∈ M') := k a b 1
  simp only [mul_one] at k1
  refine ⟨fun W a W' b X x s => mul_left_cancel₀ c0 ?_, fun W a W' b g => mul_left_cancel₀ c0 ((k a b g).symm.trans (k1 a b)), fun W a z => funext fun g => ?_⟩
  · rw [mul_add, ← k1 a x, ← k1 b x, ← k1 s x]; exact o.add _ (m a) _ (m b) _ (m x) (m s)
  · simpa using congrFun (o.zero _ (m a) (by rw [k1 a a, z, mul_zero])) ((dg d)⁻¹ * g)

theorem Ok.char {ρ : AutomorphicComparison.Rp (GG (n + 1) v)} {ψ ψ' : AddChar (AdelicSymplecticBasics.Fv K v) Circle} (o : Ok (AutomorphicRepresentationsGL.Wh ρ ψ)) (c : Continuous ψ) (ne : ψ ≠ 1) (c' : Continuous ψ') (ne' : ψ' ≠ 1) : Ok (AutomorphicRepresentationsGL.Wh ρ ψ') := by
  obtain ⟨a, rfl⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.exists_shift c' ne' c ne
  exact o.shift _ fun W h r => LocalLanglandsCorrespondence.psi.whittaker_mulShift (RankinSelbergTheory.rightTranslate_mem_whittakerModel h r) a

end ArtinSoluble.X.Kir
