import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.InertialCommutatorStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Reduction
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.ResidueTorsion
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime]

theorem norm_prime_padicComplex₂ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← h, PadicComplex.norm_extends', Padic.norm_p]

theorem Gk_inv₂ {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.iso_inv h.1, fun c hc => by
    have e := h.2 c hc
    calc σ⁻¹ c = σ⁻¹ (σ c) := by rw [e]
      _ = c := σ.symm_apply_apply c⟩

theorem inv_apply_mem_iff {k : FinitePadicSubfield l} {σ : Au l} (h : ∀ c, σ c ∈ k.1 ↔ c ∈ k.1) : ∀ c, σ⁻¹ c ∈ k.1 ↔ c ∈ k.1 := by
  intro c
  have e := h (σ⁻¹ c)
  rw [show σ (σ⁻¹ c) = c from σ.apply_symm_apply c] at e
  exact e.symm

theorem mul_apply_mem_iff {k : FinitePadicSubfield l} {σ σ' : Au l} (h : ∀ c, σ c ∈ k.1 ↔ c ∈ k.1) (h' : ∀ c, σ' c ∈ k.1 ↔ c ∈ k.1) :
    ∀ c, (σ * σ') c ∈ k.1 ↔ c ∈ k.1 := fun c => (h (σ' c)).trans (h' c)

theorem commutator_inertial {k₀ : FinitePadicSubfield l} {σ σ' : Au l} (hσ : IsIsometryFixingField k₀ σ) (hσ' : IsIsometryFixingField k₀ σ') : IsInertiaElement₄ k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) :=
  ⟨Gk_mul₂ (Gk_mul₂ (Gk_mul₂ hσ hσ') (Gk_inv₂ hσ)) (Gk_inv₂ hσ'),
    fun c hc => PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.part2 PadicSections.G.ArtinSchreierPicard.ResidueTorsion.rs σ σ' hσ.1 hσ'.1 c hc⟩

theorem Wm_commutator_zero {k₀ k : FinitePadicSubfield l} (hNl : FieldPairCondition k₀ k) {σ σ' : Au l} (hσ : IsIsometryFixingField k₀ σ) (hσ' : IsIsometryFixingField k₀ σ') :
    IsInverseFrobeniusPowerLift k (σ * σ' * σ⁻¹ * σ'⁻¹) 0 := by
  have h1 := hNl.2 σ hσ
  have h2 := hNl.2 σ' hσ'
  refine ⟨(commutator_inertial hσ hσ').1.1, mul_apply_mem_iff (mul_apply_mem_iff (mul_apply_mem_iff h1 h2) (inv_apply_mem_iff h1)) (inv_apply_mem_iff h2), fun c hc => ?_⟩
  simpa using (commutator_inertial hσ hσ').2 c hc

theorem nearHom_isometry_pow (τ' : Au l) (hτ : ∀ z, ‖τ' z‖ = ‖z‖) (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hlρ : ‖(l : ℂ_[l])‖ ≤ ρ) :
    IsApproximateHom (fun c => τ' c ^ l ^ m) ρ := by
  have hP := isApproximateHom_pow_prime_pow₂ (T := ℂ_[l]) (m := m) (Fact.out : l.Prime) hρ0 hlρ
  refine ⟨by simp [hρ0], fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · have := (hP.2 (τ' x) (τ' y) (by rw [hτ]; exact hx) (by rw [hτ]; exact hy)).1
    rwa [hτ] at this
  · have := (hP.2 (τ' x) (τ' y) (by rw [hτ]; exact hx) (by rw [hτ]; exact hy)).2.1
    simpa [map_add] using this
  · simp [map_mul, mul_pow, hρ0]

theorem nearHom_of_isometry (τ' : Au l) (hτ : ∀ z, ‖τ' z‖ = ‖z‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) : IsApproximateHom (⇑τ') ρ := by
  refine ⟨by simp [hρ0], fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · rw [hτ]; exact le_max_left _ _
  · simp [map_add, hρ0]
  · simp [map_mul, hρ0]
end A

section B
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem mq_comp (T : PicardTorsionBasis l Ω F) (f f' : Pic Ω F →+ Pic Ω F) : mq T (f.comp f') = mq T f * mq T f' := by
  apply LinearMap.ext; intro v
  have hb : ∀ w, T.b (mq T (f.comp f') w) = T.b ((mq T f * mq T f') w) := by
    intro w
    rw [← map_torsion_basis_eq_matrix_apply PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds T (f.comp f') w, AddMonoidHom.comp_apply, map_torsion_basis_eq_matrix_apply PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds T f' w,
      map_torsion_basis_eq_matrix_apply PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds T f, Module.End.mul_apply]
  have h0 : (mq T (f.comp f') - mq T f * mq T f') v = 0 := by
    refine eq_zero_of_torsion_points_eq_zero T _ fun n => ?_
    rw [← map_smul, LinearMap.sub_apply, map_sub, hb, sub_self]
  rw [LinearMap.sub_apply] at h0
  exact sub_eq_zero.1 h0

theorem g0_mul₂ (T : PicardTorsionBasis l Ω F) (j : Ω →+* ℂ_[l]) (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac j k₀ τ)
    (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (g0 : Option (Au l) → Module.End ℚ_[l] V0)
    (hg0 : ∀ v, ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) (x y : Au l) (hx : IsIsometryFixingField k₀ x) (hy : IsIsometryFixingField k₀ y) :
    g0 (some (x * y)) = g0 (some x) * g0 (some y) := by
  have hp : Pic.push (τ (x * y)) = (Pic.push (τ x)).comp (Pic.push (τ y)) :=
    (((PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds l Ω F T).2.2.2 (τ x) (τ y) (τ (x * y))).2 (hA.mul x y hx hy)).1
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [Module.End.mul_apply, hg0 _ _ (Gk_mul₂ hx hy), hg0 _ x hx, hg0 v y hy, hp, mq_comp, Module.End.mul_apply]
end B

section C
variable {l : ℕ} [Fact l.Prime]

theorem Gk_commutator_mul_commutator_inv {k₀ k : FinitePadicSubfield l} (hNl : FieldPairCondition k₀ k) {σ σ' h h' : Au l} (hσ : IsIsometryFixingField k₀ σ) (hσ' : IsIsometryFixingField k₀ σ') (hh : IsIsometryFixingField k h)
    (hh' : IsIsometryFixingField k h') : IsIsometryFixingField k ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) := by
  have hh0 := Gk_of_le hNl.1 hh
  have hh0' := Gk_of_le hNl.1 hh'
  have hα := Gk_mul₂ hσ hh0
  have hβ := Gk_mul₂ hσ' hh0'
  have hγ0 := (commutator_inertial hσ hσ').1
  have hall := Gk_mul₂ (Gk_mul₂ (Gk_mul₂ (Gk_mul₂ hα hβ) (Gk_inv₂ hα)) (Gk_inv₂ hβ)) (Gk_inv₂ hγ0)
  refine ⟨hall.1, fun c hc => ?_⟩
  have hkm : ∀ x, IsIsometryFixingField k₀ x → ∀ c ∈ k.1, x c ∈ k.1 := fun x hx c hc => (hNl.2 x hx c).2 hc
  have hγ : ∀ c ∈ k.1, ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹) c = (σ * σ' * σ⁻¹ * σ'⁻¹) c := by
    intro c hc
    have e1 : (σ' * h')⁻¹ c = σ'⁻¹ c := by
      rw [_root_.mul_inv_rev]; show h'⁻¹ (σ'⁻¹ c) = σ'⁻¹ c
      exact (Gk_inv₂ hh').2 _ (hkm _ (Gk_inv₂ hσ') c hc)
    have hc1 : σ'⁻¹ c ∈ k.1 := hkm _ (Gk_inv₂ hσ') c hc
    have e2 : (σ * h)⁻¹ (σ'⁻¹ c) = σ⁻¹ (σ'⁻¹ c) := by
      rw [_root_.mul_inv_rev]; show h⁻¹ (σ⁻¹ (σ'⁻¹ c)) = σ⁻¹ (σ'⁻¹ c)
      exact (Gk_inv₂ hh).2 _ (hkm _ (Gk_inv₂ hσ) _ hc1)
    have hc2 : σ⁻¹ (σ'⁻¹ c) ∈ k.1 := hkm _ (Gk_inv₂ hσ) _ hc1
    have e3 : (σ' * h') (σ⁻¹ (σ'⁻¹ c)) = σ' (σ⁻¹ (σ'⁻¹ c)) := by
      show σ' (h' (σ⁻¹ (σ'⁻¹ c))) = σ' (σ⁻¹ (σ'⁻¹ c)); rw [hh'.2 _ hc2]
    have hc3 : σ' (σ⁻¹ (σ'⁻¹ c)) ∈ k.1 := hkm _ hσ' _ hc2
    have e4 : (σ * h) (σ' (σ⁻¹ (σ'⁻¹ c))) = σ (σ' (σ⁻¹ (σ'⁻¹ c))) := by
      show σ (h (σ' (σ⁻¹ (σ'⁻¹ c)))) = σ (σ' (σ⁻¹ (σ'⁻¹ c))); rw [hh.2 _ hc3]
    show (σ * h) ((σ' * h') ((σ * h)⁻¹ ((σ' * h')⁻¹ c))) = σ (σ' (σ⁻¹ (σ'⁻¹ c)))
    rw [e1, e2, e3, e4]
  have hc0 : (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹ c ∈ k.1 := hkm _ (Gk_inv₂ hγ0) c hc
  show ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹) ((σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹ c) = c
  rw [hγ _ hc0]
  exact (σ * σ' * σ⁻¹ * σ'⁻¹).apply_symm_apply c

theorem norm_mul_apply_pow_sub_lt_one {k : FinitePadicSubfield l} {α β : Au l} {m₂ m₃ : ℕ} (hα : IsInverseFrobeniusPowerLift k α m₂) (hβ : IsInverseFrobeniusPowerLift k β m₃) :
    ∀ c, ‖c‖ ≤ 1 → ‖(α * β) c ^ l ^ (m₂ + m₃) - c‖ < 1 := by
  intro c hc
  have hy : ‖β c‖ ≤ 1 := by rw [hβ.1 c]; exact hc
  have h1 := hα.2.2 (β c) hy
  have hay : ‖α (β c) ^ l ^ m₂‖ ≤ 1 := by rw [norm_pow, hα.1]; exact pow_le_one₀ (norm_nonneg _) hy
  have h2 := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw hay hy h1 (l ^ m₃)
  have h3 := hβ.2.2 c hc
  have e : (α * β) c ^ l ^ (m₂ + m₃) - c = ((α (β c) ^ l ^ m₂) ^ l ^ m₃ - β c ^ l ^ m₃) + (β c ^ l ^ m₃ - c) := by
    show α (β c) ^ l ^ (m₂ + m₃) - c = _
    rw [pow_add, pow_mul]; ring
  rw [e]; exact PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add h2 h3

theorem Ob_mem_and_norm_le_one {k : FinitePadicSubfield l} (c : IntegerSubring₃ k) : c.1 ∈ k.1 ∧ ‖c.1‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := c
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨k.1.zero_mem, by simp⟩
  | one => exact ⟨k.1.one_mem, by simp⟩
  | add x y _ _ hx hy => exact ⟨k.1.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨k.1.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy => exact ⟨k.1.mul_mem hx.1 hy.1, by rw [norm_mul]; exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩
end C

end PadicSections.G.LocalCurveModels
