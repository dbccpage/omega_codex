import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnequalRankTestFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem placesOver_self_unequalRankLemmas {k : Type} [Field k] [NumberField k] (S : Set (Pl k)) : placesOver₉ k S = S := by
  ext w
  have key : ∀ u : Pl k, u.asIdeal = w.asIdeal → (u ∈ S ↔ w ∈ S) := fun u hu => by rw [HeightOneSpectrum.ext hu]
  change _ ∈ S ↔ _
  refine key _ ?_
  ext x
  exact Iff.rfl

variable {k : Type} [Field k] [NumberField k]

theorem ideleEmbedding_apply_of_id (X : Ext k k) (hι : X.ι = RingHom.id _) (x : (Ad k)ˣ) : X.ιu x = x := by
  apply Units.ext
  simp [Ext.ιu, hι]

theorem j_id {m n : ℕ} (X : Ext k k) (hι : X.ι = RingHom.id _) (h : m ≤ n) (g : G k m) : X.j h g = up h g := by
  simp only [Ext.j, MonoidHom.comp_apply, hι]
  congr 1

theorem m_lt (hB : AdeleComponentProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} {r : ℕ}
    (hf : ∀ v ∈ S, ‖pv v M.val‖ < ‖(r : v.adicCompletion k)‖ ^ 2) : ∀ v ∈ S, ‖pv v M.val‖ < 1 := by
  intro v hv
  have h1 : ‖(r : v.adicCompletion k)‖ ≤ 1 := (hB.nrm v (r : v.adicCompletion k)).1.2 (natCast_mem _ r)
  exact lt_of_lt_of_le (hf v hv) (pow_le_one₀ (norm_nonneg _) h1)

theorem tau_inf {n : ℕ} (hM : MatApi (Ad k) n) (m : ℕ) (t' : Fin n → (Ad k)ˣ) (hp : ∀ i, pinf (t' i).val = 1) :
    glInfiniteComponent (tau m t') = 1 := by
  change GeneralLinearGroup.map pinf (dg _) = 1
  rw [(hM.map (EE k) pinf).2.2.1]
  have hf : ∀ i : Fin n, Units.map pinf.toMonoidHom ((if i.val < m then 1 else t' i : (Ad k)ˣ)) = 1 := by
    intro i; apply Units.ext; split_ifs <;> simp [hp]
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  simp only [dg, Units.val_one, hf, diagonal_one]

variable [AdeleTopologyProperties k] {n : ℕ}

theorem cuspidal_rightTranslate (hR : RightTranslationProperties k n) (y : G k n) (ψ : AdelicBoundedContinuous k n) (hψ : IsCuspidalFunction₂ ψ) : IsCuspidalFunction₂ (RightTranslationOperator₂ y ψ) := by
  have e : ⇑(RightTranslationOperator₂ y ψ) = fun g => ψ (g * y) := funext fun g => hR.app y g ψ
  refine ⟨fun γ g hγ => ?_, fun i hi hin g => ?_⟩
  · rw [e]; simp only [mul_assoc]; exact hψ.1 γ (g * y) hγ
  · rw [e]; simp only [mul_assoc]; exact hψ.2 i hi hin (g * y)

theorem in_mono {η : (Ad k)ˣ →* ℂ} {S S' : Set (Pl k)} (hS : S ⊆ S') {A : Sys k} {φ : G k n → ℂ}
    (h : In η S A φ) : In η S' A φ :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v (fun h' => hv (hS h'))⟩

theorem coefficient_rightTranslate_upperBlock_eq_testFamily {m : ℕ} (X : Dat k k) (hι : X.ι = RingHom.id _) (h : m < n) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n)
    (v : (Fin m → EE k) → AdelicBoundedContinuous k n) (w₀ : AdelicBoundedContinuous k n) (t' : Fin n → (Ad k)ˣ)
    (hCo : CoefficientOperatorProperties k n X.c) (hR : RightTranslationProperties k n) (hC : AdelicGLComponentProperties k m) (hM : MatApi (Ad k) m) (hE : ExtensionEmbeddingProperties X.toExt h.le)
    (hfm : ∀ p (w w' : AdelicBoundedContinuous k n) (z z' : G k n) (r : ℂ), (∀ y, glInfiniteComponent y = 1 → co X.c p w (z * y) = r * co X.c p w' (z' * y)) →
      ∀ y, glInfiniteComponent y = 1 → co X.c p (T w) (z * y) = r * co X.c p (T w') (z' * y))
    (htop : ∀ p < m, ∀ (g : GL (Fin m) (EE k)) y, glInfiniteComponent y = 1 →
      co X.c p w₀ (X.j h.le (jE g) * y) = co X.c p (v (lastRow₄ g)) (X.j h.le (jE g) * y))
    (hτ : glInfiniteComponent (tau m t') = 1) (p : ℕ) (hp : p < m) (g : G k m) :
    co X.c p (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g) = cutoffFirstFactor X h.le T v (tau m t') (fun _ => True) p g := by
  have e1 : ⇑(RightTranslationOperator₂ (tau m t') (T w₀)) = fun x => (T w₀) (x * tau m t') := funext fun x => hR.app _ x _
  rw [e1, hCo.rt]
  unfold cutoffFirstFactor
  rw [if_pos trivial, j_id X.toExt hι h.le g]
  have hg : up h.le g = X.j h.le (jE (glInfiniteComponent g)) * X.j h.le ((jE (glInfiniteComponent g))⁻¹ * g) := by
    rw [← map_mul, mul_inv_cancel_left, j_id X.toExt hι]
  have hy : glInfiniteComponent (X.j h.le ((jE (glInfiniteComponent g))⁻¹ * g) * tau m t') = 1 := by
    rw [map_mul, hτ, mul_one, hE.inf, map_mul, map_inv, (hC.jE _).1, inv_mul_cancel, map_one, map_one]
  have hl : lastRow₄ (glInfiniteComponent g) = pinf ∘ lastRow₄ g := ((hM.map (EE k) pinf).2.2.2 g).1
  rw [hg, mul_assoc, ← hl]
  have := hfm p w₀ (v (lastRow₄ (glInfiniteComponent g))) (X.j h.le (jE (glInfiniteComponent g))) (X.j h.le (jE (glInfiniteComponent g))) 1
    (fun y hy' => by rw [one_mul]; exact htop p hp _ y hy') _ hy
  rw [one_mul] at this
  exact this
