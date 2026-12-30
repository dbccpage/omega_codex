import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace CuspFormWellDefinedness
variable {F : Type} [Field F] [NumberField F]
theorem comm1 {A : Type} [CommRing A] (a b : GL (Fin 1) A) : a * b = b * a := by
  apply Units.ext; ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [Matrix.mul_apply, mul_comm]
theorem det_uni {A : Type} [CommRing A] {n i : ℕ} (x : Blk n i → A) :
    GeneralLinearGroup.det (uni x : GL (Fin n) A) = 1 := by
  apply Units.ext
  show (1 + blk x : Matrix (Fin n) (Fin n) A).det = 1
  have h : (1 + blk x : Matrix (Fin n) (Fin n) A).BlockTriangular id := by
    intro a b hab
    have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    have : ¬ (a.val < i ∧ i ≤ b.val) := fun ⟨h1, h2⟩ => by
      have : b.val < a.val := hab
      omega
    simp [blk, this, Matrix.one_apply_ne hne]
  rw [Matrix.det_of_upperTriangular h]
  refine Finset.prod_eq_one fun a _ => ?_
  have : ¬ (a.val < i ∧ i ≤ a.val) := fun ⟨h1, h2⟩ => by omega
  simp [blk, this]
theorem det_blockScalarDiagonal_rankOne {A : Type} [CommRing A] (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext
  show (diagonal fun a : Fin 1 => if a.val < 1 then (z : A) else 1).det = z
  simp
theorem hecke1 (v : Pl F) (t : GL (Fin 1) (v.adicCompletion F)) (φ : G F 1 → ℂ)
    (h : ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F 1) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have ho : MulAction.orbit (KO v 1) (t : _ ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * t : GL (Fin 1) _) : _ ⧸ KO v 1) = t
      rw [comm1, QuotientGroup.eq]
      simpa using k.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  unfold hecke
  rw [ho, finsum_mem_singleton]
  have e : t⁻¹ * (t : _ ⧸ KO v 1).out ∈ KO v 1 := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have := h _ e (g * finitePlaceEmbedding v t)
  rw [← this, map_mul, map_inv]
  · congr 1
    simp [mul_assoc]
end CuspFormWellDefinedness
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace CuspFormWellDefinedness
variable {F : Type} [Field F] [NumberField F]
theorem blockScalarDiagonal_mul_rankOne {A : Type} [CommRing A] (a b : Aˣ) : (blockScalarDiagonal 1 (a * b) : GL (Fin 1) A) = blockScalarDiagonal 1 a * blockScalarDiagonal 1 b := by
  apply Units.ext
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; ext a
  simp
theorem blockScalarDiagonal_zero_rankOne {A : Type} [CommRing A] (a : Aˣ) : (blockScalarDiagonal 0 a : GL (Fin 1) A) = 1 := by
  apply Units.ext
  show diagonal _ = 1
  rw [← diagonal_one]
  congr 1
theorem blockScalarDiagonal_mem_integralGeneralLinearAt_rankOne (v : Pl F) (x : (v.adicCompletion F)ˣ) (m1 : (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F)
    (m2 : ((x⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F) :
    (blockScalarDiagonal 1 x : GL (Fin 1) _) ∈ KO v 1 := by
  let U : (v.adicCompletionIntegers F)ˣ :=
    ⟨⟨(x : v.adicCompletion F), m1⟩, ⟨((x⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), m2⟩,
      Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  refine ⟨blockScalarDiagonal 1 U, ?_⟩
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [blockScalarDiagonal, U, GeneralLinearGroup.map]
theorem exists_integral_blockScalarDiagonal_uniformizer_eq_mul (v : Pl F) {ϖ ϖ' : (v.adicCompletion F)ˣ} (h : Unif v ϖ) (h' : Unif v ϖ') :
    ∃ k ∈ KO v 1, (blockScalarDiagonal 1 ϖ' : GL (Fin 1) _) = blockScalarDiagonal 1 ϖ * k := by
  have e : ϖ' = ϖ * (ϖ⁻¹ * ϖ') := by simp
  refine ⟨blockScalarDiagonal 1 (ϖ⁻¹ * ϖ'), ?_, by rw [← blockScalarDiagonal_mul_rankOne, ← e]⟩
  have hv : Valued.v ((ϖ⁻¹ * ϖ' : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    have a : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := h
    have b : Valued.v (ϖ' : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := h'
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, a, b]
    exact inv_mul_cancel₀ WithZero.exp_ne_zero
  have hv' : Valued.v (((ϖ⁻¹ * ϖ')⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  exact blockScalarDiagonal_mem_integralGeneralLinearAt_rankOne v _ hv.le hv'.le
end CuspFormWellDefinedness
open CuspFormWellDefinedness in
theorem rankOneCuspFormHeckeCharacter_holds : RankOneCuspFormHeckeCharacter := fun F _ _ χ hc hF => by
  have hφ : ∀ {n : ℕ} (a b : G F n), ((χ (GeneralLinearGroup.det (a * b)) : Circle) : ℂ) =
      (χ (GeneralLinearGroup.det a) : ℂ) * (χ (GeneralLinearGroup.det b) : ℂ) := fun a b => by
    rw [map_mul, map_mul, Circle.coe_mul]
  refine ⟨⟨?_, fun γ g => ?_, fun z => ⟨(χ z : ℂ), fun g => ?_⟩, ⟨1, fun g => by beta_reduce; rw [Circle.norm_coe]⟩, fun i h0 h1 => by omega, ?_⟩,
    fun v ϖ hϖ hK => ⟨by simp, fun k hk g => ?_, fun ϖ' hϖ' i hi g => ?_⟩, fun n hn h => ?_⟩
  · have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact hcoe.comp (hc.comp AutomorphicRepresentationsGL.det_cont)
  · beta_reduce
    rw [hφ, GeneralLinearGroup.map_det]
    have := hF (GeneralLinearGroup.det γ)
    simp only [RingHom.toMonoidHom_eq_coe] at this
    simp [this]
  · beta_reduce
    rw [hφ, det_blockScalarDiagonal_rankOne]
  · intro h0
    have := congrFun h0 1
    simp at this
  · beta_reduce
    rw [hφ, hK k hk, Circle.coe_one, mul_one]
  · rw [hecke1 v _ _ (fun k hk g => by beta_reduce; rw [hφ, hK k hk, Circle.coe_one, mul_one]) g]
    beta_reduce
    interval_cases i
    · simp [blockScalarDiagonal_zero_rankOne, Multiset.esymm]
    · obtain ⟨k, hk, e⟩ := exists_integral_blockScalarDiagonal_uniformizer_eq_mul v hϖ hϖ'
      rw [e, (finitePlaceEmbedding v).map_mul, hφ, hφ, hK k hk, Circle.coe_one, mul_one]
      simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]
  · obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := sanDom F n 1
    obtain ⟨hp, ht, -⟩ := h2 μ μ D D hD hD
    have h1 := h.cusp 1 one_pos hn μ D hD 1
    simp only [mul_one, det_uni, map_one, Circle.coe_one, setIntegral_const, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (ENNReal.toReal_ne_zero.2 ⟨hp.ne', ht.ne⟩)
    · exact one_ne_zero h1
end RamanujanSelberg
end
end
