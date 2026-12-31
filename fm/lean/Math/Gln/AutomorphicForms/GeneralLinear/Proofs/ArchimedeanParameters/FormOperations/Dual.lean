import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.DualVector
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerTransposeInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LongWeylElement

theorem transpose_inv_embedding {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (ι : R →ₙ+* R') (g : GL (Fin n) R) : transposeInverse₃ (emb ι g) = emb ι (transposeInverse₃ g) := by
  apply Units.ext
  show ((emb ι g).inv)ᵀ = (1 + ((g.inv)ᵀ - 1).map ι : Matrix (Fin n) (Fin n) R')
  have e : (emb ι g).inv = (emb ι g⁻¹).val := by rw [map_inv]; rfl
  rw [e]
  show ((1 + (g.inv - 1).map ι : Matrix (Fin n) (Fin n) R'))ᵀ = _
  rw [transpose_add, transpose_one, ← transpose_map, transpose_sub, transpose_one]

theorem transpose_inv_scalar {R : Type} [CommRing R] {n : ℕ} (z : Rˣ) : transposeInverse₃ (blockScalarDiagonal n z : GL (Fin n) R) = blockScalarDiagonal n z⁻¹ := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : Rˣ) : R) else 1)ᵀ = diagonal fun a : Fin n => if a.val < n then ((z⁻¹ : Rˣ) : R) else 1
  rw [diagonal_transpose]

theorem main : InverseTransposeVectorSmooth → DualWhittakerFunctionGrowth → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.St_iota → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → GammaMultiplicativity.DualSatakeParametersInverse → ArchimedeanConverse.LevelOfDualFunction → GammaMultiplicativity.WhittakerOfDualFunction → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → AdelicAnalysis.St_cmp → DualFactoredVectorExists := by
  intro hsmD hwtD hunim hiota hcusp hch hmir hzl hdco hwl hcmp k _ _ _ 𝕜 _ ι _ A n c v κ W h
  have hct : Continuous (transposeInverse₃ : G k n → G k n) := (hunim k n).2.1
  let v' : AdelicBoundedContinuous k n := v.compContinuous ⟨transposeInverse₃, hct⟩
  have hv' : ∀ g, v' g = v (transposeInverse₃ g) := fun g => rfl
  have hfun : (v' : G k n → ℂ) = (v : G k n → ℂ) ∘ transposeInverse₃ := rfl
  obtain ⟨_, _, _, _, _, hmapA⟩ := hwl (Ad k) n
  obtain ⟨_, _, _, _, _, hmapE⟩ := hwl (EE k) n
  refine ⟨v', fun y => κ (wl n * transposeInverse₃ y * (jE (wl n))⁻¹), h.pos, ?_, ?_, ?_, hsmD k n v v' hv' h.sm, ?_, fun i => ?_⟩
  · rw [hfun]
    refine (hcusp k n _).2 (h.cusp.cont.comp hct) (hiota k n v h.cusp.cont ((hcusp k n v).1 h.cusp)) (fun z => ?_) ?_ ?_
    · obtain ⟨e, he⟩ := h.cusp.cen z⁻¹
      exact ⟨e, fun g => by show v (transposeInverse₃ (blockScalarDiagonal n z * g)) = e * v (transposeInverse₃ g); rw [invTranspose_mul₁₁, transpose_inv_scalar, he]⟩
    · obtain ⟨C, hC⟩ := h.cusp.bdd
      exact ⟨C, fun g => hC _⟩
    · intro h0
      apply h.cusp.ne
      funext g
      have := congrFun h0 (transposeInverse₃ g)
      simpa [Function.comp, invTranspose_invTranspose₉] using this
  · refine h.eig.mono fun u ⟨a, ha⟩ => ⟨a.map (·⁻¹), ?_⟩
    rw [hfun]
    refine hmir k n u v a ha fun h0 => ?_
    obtain ⟨η, _, _, hat⟩ := (hch k).1 ⟨n, h.pos, v, h.cusp⟩
    have := (hat u a ha).2
    rw [Multiset.prod_eq_zero h0, norm_zero] at this
    exact zero_ne_one this
  · obtain ⟨M, h1, h2⟩ := h.lev
    exact ⟨M, h1, hzl k n M v h2⟩
  · obtain ⟨⟨y₀, hy₀, hκ⟩, hco⟩ := h.fct
    have gw : glInfiniteComponent (wl n : G k n) = wl n := (hmapA (EE k) pinf).1
    have gt : ∀ y : G k n, glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := (hmapA (EE k) pinf).2
    have gj : ∀ x : GL (Fin n) (EE k), glInfiniteComponent (jE x : G k n) = x := fun x => ((hcmp k n).jE x).1
    have t1 : transposeInverse₃ (1 : GL (Fin n) (EE k)) = 1 := by apply Units.ext; show ((1 : GL (Fin n) (EE k)).inv)ᵀ = 1; simp
    refine ⟨⟨transposeInverse₃ ((wl n)⁻¹ * y₀ * jE (wl n)), ?_, ?_⟩, fun y x hy => ?_⟩
    · rw [gt, map_mul, map_mul, map_inv, gw, hy₀, gj, mul_one, inv_mul_cancel, t1]
    · show κ (wl n * transposeInverse₃ (transposeInverse₃ ((wl n)⁻¹ * y₀ * jE (wl n))) * (jE (wl n))⁻¹) ≠ 0
      rw [invTranspose_invTranspose₉]
      have : wl n * ((wl n)⁻¹ * y₀ * jE (wl n)) * (jE (wl n))⁻¹ = y₀ := by group
      rw [this]; exact hκ
    · have hq : IsInvariantRationalUnipotentFromRow n (v : G k n → ℂ) := fun γ g _ => h.cusp.inv γ g
      have d := (hdco k n (-(c : k)) v h.cusp.cont hq (y * jE x)).1
      rw [neg_neg] at d
      rw [Int.cast_neg, hfun, d]
      have e1 : wl n * transposeInverse₃ (y * jE x) = (wl n * transposeInverse₃ y * (jE (wl n))⁻¹) * jE (wl n * transposeInverse₃ x) := by
        rw [invTranspose_mul₁₁, map_mul]
        have : transposeInverse₃ (jE x : G k n) = jE (transposeInverse₃ x) := transpose_inv_embedding _ x
        rw [this]; group
      have e2 : glInfiniteComponent (wl n * transposeInverse₃ y * (jE (wl n))⁻¹ : G k n) = 1 := by
        rw [map_mul, map_mul, map_inv, gw, gt, hy, gj, t1, mul_one, mul_inv_cancel]
      rw [e1, hco _ _ e2]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have m1 := hmapE 𝕜 ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom)
      show W i (A.gI i (wl n * transposeInverse₃ x)) = W i (wl n * transposeInverse₃ (A.gI i x))
      rw [map_mul, show A.gI i (wl n) = wl n from m1.1, show A.gI i (transposeInverse₃ x) = transposeInverse₃ (A.gI i x) from m1.2 x]
  · rw [Int.cast_neg]
    exact hwtD 𝕜 n _ _ (h.wt i)

end GeneralLinearForms.Proofs₂.WhittakerTransposeInverse
