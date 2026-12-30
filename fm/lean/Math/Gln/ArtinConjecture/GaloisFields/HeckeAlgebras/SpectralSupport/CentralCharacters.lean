import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.TranslatesL2
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslatesRemainSquareIntegrable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integral_rightTranslate_eq (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hinv : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (y : RamanujanSelberg.G k r) :
    ∫ g in Z.D, f (g * y) ∂Z.μ = ∫ g in Z.D, f g ∂Z.μ := by
  have := Z.h
  have : Z.μ.IsMulRightInvariant := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  set s : Set (RamanujanSelberg.G k r) := (fun g => g * y⁻¹) ⁻¹' Z.D with hsdef
  have hmp : MeasurePreserving (· * y) Z.μ Z.μ := measurePreserving_mul_right Z.μ y
  have hemb : MeasurableEmbedding (· * y : RamanujanSelberg.G k r → RamanujanSelberg.G k r) := (Homeomorph.mulRight y).measurableEmbedding
  have h1 := hmp.setIntegral_preimage_emb hemb f s
  have hpre : (· * y) ⁻¹' s = Z.D := by
    ext g; simp [s]
  rw [hpre] at h1
  rw [h1]
  have hs : IsFundamentalDomain (RationalGeneralLinear k r) s Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ y⁻¹).quasiMeasurePreserving Function.bijective_id
      (fun g x => by show g.1 * x * y⁻¹ = g.1 * (x * y⁻¹); exact mul_assoc _ _ _)
  have : Countable (RationalGeneralLinear k r) := by
    have : Countable (GL (Fin r) k) := Function.Injective.countable
      (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
      fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
    exact (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
  exact hs.setIntegral_eq Z.fd (fun a g => hinv a g)

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem multiset_prod_finset_sum₂ {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) : (∑ i ∈ s, m i).prod = ∏ i ∈ s, (m i).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]

theorem scalarMatrix_mul_comm {A : Type} [CommRing A] (n : ℕ) (u : Aˣ) (g : GL (Fin n) A) :
    RamanujanSelberg.blockScalarDiagonal n u * g = g * RamanujanSelberg.blockScalarDiagonal n u := by
  have e : ((RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun _ => (u : A) := by
    simp [RamanujanSelberg.blockScalarDiagonal]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, e]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem exists_norm_le_of_mem_span {n : ℕ} (φ : RamanujanSelberg.G k n → ℂ) (ψ : RamanujanSelberg.G k n → ℂ) (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) : ∃ C, ∀ g, ‖ψ g‖ ≤ C := by
  induction hψ using Submodule.span_induction with
  | mem x hx => exact hx.2.1.bdd
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C1, h1⟩ := hx
    obtain ⟨C2, h2⟩ := hy
    exact ⟨C1 + C2, fun g => (norm_add_le _ _).trans (add_le_add (h1 g) (h2 g))⟩
  | smul a x _ hx =>
    obtain ⟨C, h⟩ := hx
    exact ⟨‖a‖ * C, fun g => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)⟩

theorem unit_of_bdd {c : ℂ} (hc : c ≠ 0) {B : ℝ} (h1 : ∀ m : ℕ, ‖c‖ ^ m ≤ B) (h2 : ∀ m : ℕ, ‖c⁻¹‖ ^ m ≤ B) :
    ‖c‖ = 1 := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have a : ‖c‖ ≤ 1 := by
    by_contra h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (not_le.mp h)
    exact absurd (h1 m) (not_le.mpr hm)
  have b : 1 ≤ ‖c‖ := by
    by_contra h
    have h' : 1 < ‖c⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hpos).2 (not_le.mp h)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B h'
    exact absurd (h2 m) (not_le.mpr hm)
  exact le_antisymm a b

theorem sat_unit {n : ℕ} (v : RamanujanSelberg.Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) (ψ : RamanujanSelberg.G k n → ℂ)
    (hb : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (hne : ψ ≠ 0) (b : Multiset ℂ) (hs : RamanujanSelberg.Sat v ψ b) : ‖b.prod‖ = 1 := by
  obtain ⟨hcard, hK, hH⟩ := hs
  set y := RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ) with hydef
  have hy : ∀ g, ψ (g * y) = b.prod * ψ g := by
    intro g
    have := hH ϖ hϖ n le_rfl g
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (scalarMatrix_mul_comm n ϖ) ψ hK g] at this
    rw [this, Nat.sub_self, mul_zero, pow_zero, one_mul, ← hcard, esymm_card]
  obtain ⟨g1, hg1⟩ : ∃ g, ψ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hc : b.prod ≠ 0 := by
    intro h0
    apply hg1
    have := hy (g1 * y⁻¹)
    rw [inv_mul_cancel_right, h0, zero_mul] at this
    exact this
  have hpow : ∀ m : ℕ, ψ (g1 * y ^ m) = b.prod ^ m * ψ g1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, hy, ih, pow_succ]; ring
  have hpowi : ∀ m : ℕ, ψ (g1 * y⁻¹ ^ m) = (b.prod)⁻¹ ^ m * ψ g1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : ψ (g1 * y⁻¹ ^ m * y⁻¹) = (b.prod)⁻¹ * ψ (g1 * y⁻¹ ^ m) := by
        have := hy (g1 * y⁻¹ ^ m * y⁻¹)
        rw [inv_mul_cancel_right] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [pow_succ, ← mul_assoc, e, ih, pow_succ]; ring
  obtain ⟨C, hC⟩ := hb
  have hn : 0 < ‖ψ g1‖ := norm_pos_iff.2 hg1
  refine unit_of_bdd hc (B := C / ‖ψ g1‖) (fun m => ?_) (fun m => ?_)
  · rw [le_div_iff₀ hn, ← norm_pow, ← norm_mul, ← hpow]; exact hC _
  · rw [le_div_iff₀ hn, ← norm_pow, ← norm_mul, ← hpowi]; exact hC _

end ArtinGaloisProofs.TranslatesRemainSquareIntegrable
