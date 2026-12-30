import Gln.AnabelianGeometry.TeichmullerForms.Prym.Isogenies
import Gln.AnabelianGeometry.TeichmullerForms.Prym.AbelMaps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.TorsionClasses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.TateMatrix
open Rigidity RiemannSurface Matrix ComplexConjugate
open Siegel (upperHalfSpace pairing moebius denom)
open AbcNumberFields.Torelli (Surf Curve)
open Finsupp (linearCombination single)
open scoped InnerProductSpace

theorem sum_sub_mem {X A : Type} [Nonempty X] [AddCommGroup A] {L : AddSubgroup A} {φ ψ : X → A}
    (h : ∀ v w, φ w - φ v - (ψ w - ψ v) ∈ L) {D : X →₀ ℤ} (hD : D.degree = 0) :
    linearCombination ℤ φ D - linearCombination ℤ ψ D ∈ L := by
  obtain ⟨n, P, Q, rfl⟩ := TorsionClasses.exists_eq_sum_sub hD
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun i _ => by simpa using h (P i) (Q i)

theorem sum_comp {X A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B] (β : A →ₗ[ℂ] B)
    (φ : X → A) (D : X →₀ ℤ) : linearCombination ℤ (fun v => β (φ v)) D = β (linearCombination ℤ φ D) :=
  (Finsupp.apply_linearCombination ℤ β.toAddMonoidHom.toIntLinearMap φ D).symm

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {g : ℕ}
  {L : AddSubgroup (EuclideanSpace ℂ (Fin g))} {m : (surface F).Map L}

theorem exists_divisor (hm : IsJacobian m) (w : EuclideanSpace ℂ (Fin g)) :
    ∃ D : Divisor ℂ F, D.degree = 0 ∧ linearCombination ℤ m.curve.x D - w ∈ L := by
  have := hm.principal.1
  have hb : (surface F).IsBasis fun j => m.curve.form (EuclideanSpace.single j 1) := by
    refine ⟨fun j => m.curve.form_hol _, fun i j => (hm.minimal _ _).trans ?_, fun a ha => ?_⟩
    · simp [EuclideanSpace.inner_single_left]
    · obtain ⟨w, rfl⟩ := hm.exists_form a ha
      refine ⟨fun j => conj (w j), funext fun v => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Curve.form, EuclideanSpace.inner_single_left]
      simp [PiLp.inner_apply, mul_comm]
  have A := AbcNumberFields.Torelli.Abel.done
  obtain ⟨n, P, Q, I, hI, rfl⟩ := A.onto A.localPrim A.joinLaws _ _ _ w hb
  refine ⟨∑ i, (single (Q i) 1 - single (P i) 1), by simp, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  obtain ⟨y, hy, hy'⟩ := exists_integral_of_joins m (hI i)
  simpa [Surf.vecOf, hy, EuclideanSpace.inner_single_left] using hy'

theorem exists_torsion_divisor (hm : IsJacobian m) {l : EuclideanSpace ℂ (Fin g)} (hl : l ∈ L) {n : ℕ}
    (hn : n ≠ 0) : ∃ D : Divisor ℂ F, D.degree = 0 ∧ n • D ∈ principalDivisors ℂ F ∧
      linearCombination ℤ m.curve.x D - (n : ℂ)⁻¹ • l ∈ L := by
  obtain ⟨D, hD, h⟩ := exists_divisor hm ((n : ℂ)⁻¹ • l)
  obtain ⟨L', m', hm'⟩ := TorsionClasses.exists_isJacobian F
  have := hm'.principal.1
  obtain ⟨β, hβ, -, hβ'⟩ := hm.albanese m'
  have h₀ : (n • D).degree = 0 := by rw [map_nsmul, hD, smul_zero]
  refine ⟨D, hD, (hm'.abel _ h₀).2 ?_, h⟩
  have h₁ := sum_sub_mem (L := L') (φ := m'.curve.x) (ψ := fun v => β (m.curve.x v))
    (fun v w => by simpa only [map_sub] using hβ' v w) h₀
  have h₂ := add_mem (nsmul_mem h n) hl
  rw [smul_sub, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ n (_ • l), smul_inv_smul₀ (mod_cast hn), sub_add_cancel] at h₂
  have h₃ := add_mem h₁ (hβ _ h₂)
  rwa [sum_comp, sub_add_cancel] at h₃

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : Matrix ι ι ℂ} {c : ℕ} {x x' : F} {u u' : ι → F}
  {φ φ' : Place ℂ F → ι → ℂ}

theorem exists_factorisation (hm : IsJacobian m) (h : IsNormalised c x u τ) (hφ : IsAbelMap x u τ φ) :
    ∃ e : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin g), IsPolarised c τ e ∧ (∀ y, e (periodVector τ y) ∈ L) ∧
      (∀ i, m.curve.form (e (imPart τ i)) = form x (u i)) ∧
      ∀ (D : Divisor ℂ F) w, D.degree = 0 → linearCombination ℤ m.curve.x D - w ∈ L →
        (linearCombination ℤ φ D : Torus τ) = polarAdjoint τ e w := by
  obtain ⟨e, he, hL, hu⟩ := (hm.isNormalised_iff h.transcendental h.holomorphic).1 h
  refine ⟨e, he, hL, hu, fun D w hD hw => QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
  have hβ := (forall_polarAdjoint_mem_iff h.mem hm.principal).2 hL
  have := add_mem (sum_sub_mem (hφ.sub_mem (isAbelMap_comp m _ hβ fun v i => congrFun (hu i) v) h.mem) hD) (hβ _ hw)
  rwa [sum_comp, map_sub, sub_add_sub_cancel] at this

theorem eq_moebius {γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hγ : IsUnit (denom γ τ).det) (M : (ι → ℂ) →ₗ[ℂ] ι → ℂ)
    (h : ∀ y, M (periodVector τ y) = periodVector τ' (γ *ᵥ y)) : τ' = moebius γ τ := by
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective M
  have h₁ : M = (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ - τ' * (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j
    simpa [periodVector, mulVec, dotProduct, Pi.single_apply, mul_apply, toBlocks₁₁, toBlocks₂₁] using
      congrFun (h (Pi.single (.inl j) 1)) i
  have h₂ : -(M * τ) = (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - τ' * (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j
    simpa [periodVector, mulVec, dotProduct, Pi.single_apply, mul_apply, toBlocks₁₂, toBlocks₂₂] using
      congrFun (h (Pi.single (.inr j) 1)) i
  rw [moebius, ← eq_sub_iff_add_eq.1 h₁, ← eq_sub_iff_add_eq.1 h₂]
  refine (mul_nonsing_inv_cancel_right _ τ' hγ).symm.trans (congrArg (· * _) ?_)
  rw [denom]
  noncomm_ring

variable {p : ℕ} [Fact p.Prime] {Φ : Torus τ ≃+ Torus τ'} {w : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ_[p]}

theorem mulVec_eq (hw : HasTateMatrix Φ w) (hτ' : τ' ∈ upperHalfSpace ι) {y y' : ι ⊕ ι → ℤ}
    (h : ∀ r : ℕ, Φ (((p : ℂ) ^ r)⁻¹ • periodVector τ y : ι → ℂ) = (((p : ℂ) ^ r)⁻¹ • periodVector τ' y' : ι → ℂ))
    (i : ι ⊕ ι) : (w *ᵥ fun j => (y j : ℤ_[p])) i = y' i := by
  refine PadicInt.ext_of_toZModPow.1 fun r => ?_
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ ι → ℤ, ∀ i, (p : ℤ_[p]) ^ r ∣ (w *ᵥ fun j => (y j : ℤ_[p])) i - z i :=
    ⟨fun i => ((w *ᵥ fun j => (y j : ℤ_[p])) i).appr r, fun i => by
      simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec r _)⟩
  obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.1 ((hw r y z hz).symm.trans (h r))
  rw [← smul_sub, ← map_sub, eq_inv_smul_iff₀ (NeZero.ne _), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ← map_nsmul] at hd
  rw [← sub_add_sub_cancel _ (z i : ℤ_[p])]
  exact dvd_add (hz i) ⟨d i, by
    simpa using congrArg (fun y => (y i : ℤ_[p])) (periodVector_injective hτ' hd).symm⟩

variable {G : Type} [Group G] {Λ : Subgroup G} [MulSemiringAction G F] [SMulCommClass G ℂ F]

theorem exists_eq_of_form_eq (hm : IsJacobian m) (h : IsPrymBasis Λ c x u τ) (h' : IsPrymBasis Λ c x' u' τ')
    {e e' : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin g)} (hu : ∀ i, m.curve.form (e (imPart τ i)) = form x (u i))
    (hu' : ∀ i, m.curve.form (e' (imPart τ' i)) = form x' (u' i)) (z : ι → ℂ) : e z ∈ LinearMap.range e' := by
  obtain ⟨b, rfl⟩ := (vecMul_surjective_iff_isUnit (A := imPart τ)).2
    (h.mem.2.isUnit.map Complex.ofRealHom.mapMatrix) z
  simp only [vecMul_eq_sum, map_sum, map_smul]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 <| h'.span_eq.ge <|
    (h.mul_derivative h'.transcendental h'.invariant).span_eq.le (Submodule.subset_span ⟨i, rfl⟩)
  have hs : form x' (∑ j, a j • u' j) = ∑ j, a j • form x' (u' j) := by
    have : formMap x' (∑ j, a j • ⟨u' j, h'.holomorphic j⟩) = ∑ j, a j • form x' (u' j) := by
      simp only [map_sum, map_smul]; rfl
    refine Eq.trans (congrArg (form x') ?_) this
    simp
  refine ⟨∑ j, conj (a j) • imPart τ' j, hm.form_injective ?_⟩
  rw [ha, form_mul_derivative h'.transcendental] at hs
  rw [hu, hs]
  ext v
  simp [← hu', Curve.form, mul_comm]

theorem exists_symplectic {k : ℕ} (h : IsPrymBasis Λ (p ^ k) x u τ) (h' : IsPrymBasis Λ (p ^ k) x' u' τ')
    (hφ : IsAbelMap x u τ φ) (hφ' : IsAbelMap x' u' τ' φ') (hw : HasTateMatrix Φ w)
    (H : ∀ (r : ℕ) (D : Divisor ℂ F), p ^ r • D ∈ principalDivisors ℂ F →
      Φ (linearCombination ℤ φ D) = linearCombination ℤ φ' D) :
    ∃ γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, (∀ y z, pairing (γ *ᵥ y) (γ *ᵥ z) = pairing y z) ∧
      w = γ.map (↑) ∧ τ' = moebius γ τ := by
  obtain ⟨L, m, hm⟩ := exists_isJacobian (surface F)
  obtain ⟨e, he, hL, hu, hD⟩ := exists_factorisation hm h.toIsNormalised hφ
  obtain ⟨e', he', hL', hu', hD'⟩ := exists_factorisation hm h'.toIsNormalised hφ'
  have hc : ((p ^ k : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have key (y : ι ⊕ ι → ℤ) : ∃ z : ι ⊕ ι → ℤ, (∀ i, (w *ᵥ fun j => (y j : ℤ_[p])) i = z i) ∧
      e (periodVector τ y) = e' (periodVector τ' z) := by
    obtain ⟨y', hy'⟩ := (forall_polarAdjoint_mem_iff h'.mem hm.principal).2 hL' _ (hL y)
    have h₁ := mulVec_eq hw h'.mem (y := p ^ k • y) (y' := y') fun r => by
      obtain ⟨D, h₀, h₁, h₂⟩ := exists_torsion_divisor hm (hL y) (NeZero.ne (p ^ r))
      have := H r D h₁
      rwa [hD D _ h₀ h₂, hD' D _ h₀ h₂, map_smul, map_smul, he.polarAdjoint_apply, ← hy',
        Nat.cast_smul_eq_nsmul, ← map_nsmul, Nat.cast_pow] at this
    have h₂ (i) : (y' i : ℤ_[p]) = p ^ k * (w *ᵥ fun j => (y j : ℤ_[p])) i := by
      rw [← h₁, mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [mul_left_comm]
    choose z hz using fun i => (PadicInt.pow_p_dvd_int_iff k (y' i)).1 ⟨_, h₂ i⟩
    refine ⟨z, fun i => mul_left_cancel₀ (NeZero.ne ((p : ℤ_[p]) ^ k)) (by rw [← h₂, hz]; simp), ?_⟩
    obtain ⟨a, ha⟩ := exists_eq_of_form_eq hm h h' hu hu' (periodVector τ y)
    rw [← ha, he'.polarAdjoint_apply, show y' = p ^ k • z from funext fun i => by simp [hz], map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ] at hy'
    rw [← ha, smul_right_injective _ hc hy']
  choose z hz hz' using key
  obtain ⟨γ, rfl⟩ : ∃ γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, w = γ.map (↑) :=
    ⟨of fun i j => z (Pi.single j 1) i, Matrix.ext fun i j => by simp [← hz, mulVec, dotProduct, Pi.single_apply]⟩
  obtain rfl : z = (γ *ᵥ ·) := funext₂ fun y i => Int.cast_injective (α := ℤ_[p]) (by
    simp [← hz, mulVec, dotProduct])
  have hγ (y z) : pairing (γ *ᵥ y) (γ *ᵥ z) = pairing y z := by
    have := he.inner_eq (periodVector τ z) (periodVector τ y)
    rw [hz', hz', he'.inner_eq] at this
    have := congrArg Complex.im (mul_left_cancel₀ hc this)
    rwa [im_riemannForm_periodVector h.mem, im_riemannForm_periodVector h'.mem, Int.cast_inj] at this
  have h₁ : HasMultiplier 1 γ := fun y z => by simp [hγ]
  refine ⟨γ, hγ, rfl, eq_moebius (h₁.moebius_mem one_pos h.mem).1 (((p ^ k : ℕ) : ℂ)⁻¹ • polarAdjoint τ' e' ∘ₗ e)
    fun y => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.comp_apply, hz', he'.polarAdjoint_apply, inv_smul_smul₀ hc]

end MainClauses.AnabelianReciprocity.Forms.Prym.TateMatrix
