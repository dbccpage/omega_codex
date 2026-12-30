import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularInductiveStepThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma jt0 (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) : jt t z b' (dgT 0) = t := by
  simp [jt, dgT]

lemma jtS (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) (i : Fin r) : jt t z b' (dgT i.succ) = b' (dgT i) := by
  simp [jt, dgT]

lemma uk0 (k : 𝕜ˣ → ℂ) : uk k (0 : 𝕜) = 0 := by simp [uk]

lemma pt (hch : ModulusCharacterKernelRules) (hv1 : St_v1) (h : r + 1 < n) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ)
    (a : Fin (r + 1) → 𝕜ˣ) (g : GL (Fin n) 𝕜) (t : 𝕜) (y : Fin (n - 2 - r) → 𝕜) (b' : Tri r → 𝕜)
    (Y' : Fin r → Fin (n - r - 1) → 𝕜) :
    R4 W k a g (jt t (zc h t Y') b', yy h y Y') * (md t ^ r : ℝ) =
      wg (k 0) (eps 𝕜 n * a 0) (-((n : ℝ) - 1) / 2 + r - 1) t *
        R4 W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r t y * g) (b', Y') := by
  by_cases ht : t = 0
  · subst ht
    simp only [R4, wg, Fin.prod_univ_succ, jt0, uk0]
    simp
  by_cases hb : ∀ i, b' (dgT i) ≠ 0
  · obtain ⟨-, -, h3, -, -⟩ := hv1 𝕜 n r h t (zc h t Y') b' y Y' ht hb
    have hpos : 0 < md t := (hch 𝕜).2.1 t ht
    have hp : md t ^ (-((n : ℝ) - 1) / 2 + r - 1) = md t ^ (-((n : ℝ) - 1) / 2 - 1) * md t ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; ring
    simp only [R4, wg, Fin.prod_univ_succ, jt0, jtS]
    rw [← h3, hp]
    push_cast
    simp only [mul_assoc]
    ring
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have e1 : ∏ i : Fin r, uk (fun t => k i.succ (eps 𝕜 n * a i.succ * t)) (b' (dgT i)) * (md (b' (dgT i)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, uk0, zero_mul])
    simp only [R4, wg, Fin.prod_univ_succ, jt0, jtS, e1]
    simp

theorem main : ModulusCharacterKernelRules → St_v1 → St_v3 → St_v4 → RankStepSecondIteratedIntegral := by
  intro hch hv1 hv3 hv4 𝕜 _ _ _ μ hμ n r h c W k hW hk a g
  have := hμ
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (n - r - 1) => μ) := inferInstance
  have : SigmaFinite (muM μ r (n - r - 1)) := by unfold muM; infer_instance
  obtain ⟨hi, he⟩ := hv4 𝕜 μ hμ n r h (R4 W k a g) (hv3 𝕜 μ hμ n (r + 1) h c W k hW hk a g).2
  rw [← he, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact (pt hch hv1 h W k a g p.1 p.2 q.1 q.2).symm

end GeneralLinearForms.Proofs₂.TriangularInductiveStepThird
