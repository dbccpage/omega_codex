import Gln.AnabelianGeometry.TeichmullerForms.Siegel.TateRepresentation
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Siegel Filter Topology

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]

namespace Monodromy
variable {n : Type} [Fintype n] [DecidableEq n] {θ : (n ⊕ n → ℚ_[p]) → F} {ψ : ℚ_[p] → F}
  {ρ ρ' : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

structure Acts (θ : (n ⊕ n → ℚ_[p]) → F) (σ : F → F) (ρ : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Prop where
  congruent : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (ρ - 1) i j
  apply : ∀ y, σ (θ y) = θ (act ρ y)

omit [Field F] in
theorem Acts.comp {σ σ' : F → F} (h : Acts θ σ ρ) (h' : Acts θ σ' ρ') : Acts θ (σ ∘ σ') (ρ * ρ') where
  congruent i j := by
    rw [show ρ * ρ' - 1 = (ρ - 1) * ρ' + (ρ' - 1) by noncomm_ring, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun l _ => (h.congruent i l).mul_right _) (h'.congruent i j)
  apply y := by
    rw [Function.comp, h'.apply, h.apply, act, act, act, Matrix.mulVec_mulVec]
    exact congrArg (fun m => θ (Matrix.mulVec m y)) (Matrix.map_mul (f := PadicInt.Coe.ringHom)).symm

theorem exists_finite_agree (k : Type) [Field k] [Algebra k F] [IsGalois k F] {T : Set F} (hT : T.Finite) :
    ∃ S : Set k, S.Finite ∧ ∀ σ : F ≃+* F, (∀ c ∈ S, σ (algebraMap k F c) = algebraMap k F c) →
      ∃ τ : F ≃ₐ[k] F, ∀ x ∈ T, τ x = σ x := by
  have := hT.to_subtype
  let E := IntermediateField.adjoin k T
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Field.powerBasisOfFiniteOfSeparable k E
  have (x : T) : ∃ q : Polynomial k, Polynomial.aeval b.gen.1 q = x := by
    obtain ⟨q, hq⟩ := b.exists_eq_aeval' ⟨x, IntermediateField.subset_adjoin k T x.2⟩
    exact ⟨q, (Polynomial.aeval_algHom_apply E.val b.gen q).trans (congrArg Subtype.val hq).symm⟩
  choose q hq using this
  let Q := insert (minpoly k b.gen.1) (Set.range q)
  refine ⟨⋃ r ∈ Q, Set.range r.coeff, ((Set.finite_range q).insert _).biUnion fun r _ => r.finite_range_coeff,
    fun σ hσ => ?_⟩
  have key (r) (hr : r ∈ Q) : Polynomial.aeval (σ b.gen.1) r = σ (Polynomial.aeval b.gen.1 r) := by
    simp only [Polynomial.aeval_eq_sum_range, map_sum, Algebra.smul_def, map_mul, map_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [hσ _ (Set.mem_biUnion hr ⟨i, rfl⟩)]
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (x := σ b.gen.1) (Algebra.IsAlgebraic.isAlgebraic (R := k) b.gen.1)
    (by rw [key _ (.inl rfl), minpoly.aeval, map_zero])
  refine ⟨τ, fun x hx => ?_⟩
  rw [← show _ = x from hq ⟨x, hx⟩, ← key _ (.inr ⟨_, rfl⟩), ← hτ, Polynomial.aeval_algHom_apply]

variable (η : F →+* ℂ) (hθ : IsThetaNull (η ∘ ψ) (η ∘ θ))
include hθ

theorem exists_finite (N : ℕ) : ∃ S : Set F, S.Finite ∧ S ⊆ Set.range θ ∪ Set.range ψ ∧
    ∀ σ : F ≃+* F, (∀ x ∈ S, σ x = x) → ∃ ρ, Acts θ σ ρ ∧ (∀ i j, (p : ℤ_[p]) ^ N ∣ (ρ - 1) i j) ∧
      ((∀ t, σ (ψ t) = ψ t) → IsSimilitude 1 ρ) := by
  obtain ⟨S, hS, h⟩ := hθ.exists_finset_similitude (N + 2)
  rw [Set.range_comp, Set.range_comp, ← Set.image_union] at hS
  refine ⟨η ⁻¹' S, S.finite_toSet.preimage η.injective.injOn, fun x hx => η.injective.mem_set_image.1 (hS hx),
    fun σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := HyperbolicCurveLGroup.Curves.exists_ringEquiv_extension η σ
  obtain ⟨ν, ρ, hρ, hN, hψ, hy⟩ := h τ fun z hz => by
    obtain ⟨x, -, rfl⟩ := hS hz
    rw [hτ, hσ x hz]
  refine ⟨ρ, ⟨fun i j => (pow_dvd_pow _ (by omega)).trans (hN i j), fun y => η.injective ((hτ _).symm.trans (hy y))⟩,
    fun i j => (pow_dvd_pow _ (by omega)).trans (hN i j), fun hfix => ?_⟩
  suffices ν = 1 from this ▸ hρ
  obtain ⟨_, _, -, ⟨μ, -, hμ⟩, -⟩ := hθ
  have small (t : ℚ_[p]) : ‖((μ : ℤ_[p]) : ℚ_[p]) * (((ν : ℤ_[p]) : ℚ_[p]) - 1) * t‖ ≤ 1 := by
    have e : (η ∘ ψ) ((ν : ℤ_[p]) * t) = (η ∘ ψ) t := by rw [← hψ, Function.comp, hτ, hfix]
    rw [hμ, hμ] at e
    rw [← stdChar_eq_one_iff, mul_assoc, sub_mul, one_mul, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, e,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  by_contra hν
  have hne : ((μ : ℤ_[p]) : ℚ_[p]) * (((ν : ℤ_[p]) : ℚ_[p]) - 1) ≠ 0 :=
    mul_ne_zero (PadicInt.coe_ne_zero.2 μ.ne_zero) (sub_ne_zero.2 fun e => hν (Units.ext (Subtype.ext e)))
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  exact ht.not_ge (mul_div_cancel₀ t hne ▸ small _)

theorem exists_monoidHom (h0 : θ ≠ 0) (k : Type) [Field k] [Algebra k F] [Algebra.IsIntegral k F]
    (h : ∀ σ : F ≃ₐ[k] F, ∃ ρ, Acts θ σ ρ) :
    ∃ ρ : (F ≃ₐ[k] F) →* Matrix (n ⊕ n) (n ⊕ n) ℤ_[p], Continuous ρ ∧
      ∀ (σ : F ≃ₐ[k] F) ρ', Acts θ σ ρ' ↔ ρ σ = ρ' := by
  choose r hr using h
  have one {σ : F → F} {ρ} (h : Acts θ σ ρ) (hσ : ∀ x, σ x = x) : ρ = 1 :=
    hθ.eq_one_of_act (c := 1) (fun e => h0 (funext fun y => by simpa using congrFun e y)) h.congruent
      fun y => by simp [← h.apply, hσ]
  have unique (σ : F ≃ₐ[k] F) {ρ} (h : Acts θ σ ρ) : r σ = ρ :=
    left_inv_eq_right_inv (one ((hr σ).comp (hr σ.symm)) (by simp)) (one ((hr σ.symm).comp h) (by simp))
  let ρ : (F ≃ₐ[k] F) →* _ := ⟨⟨r, one (hr 1) fun _ => rfl⟩, fun σ σ' => unique (σ * σ') ((hr σ).comp (hr σ'))⟩
  refine ⟨ρ, continuous_of_continuousAt_one ρ ?_, fun σ ρ' => ⟨unique σ, fun e => e ▸ hr σ⟩⟩
  rw [ContinuousAt, map_one]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨S, hS, -, h⟩ := exists_finite η hθ N
  have : ∀ᶠ σ : F ≃ₐ[k] F in 𝓝 1, ∀ x ∈ S, σ x = x :=
    hS.eventually_all.2 fun x _ => (stabilizer_isOpen_of_isIntegral (K := k) x).mem_nhds (Subgroup.one_mem _)
  filter_upwards [this] with σ hσ
  obtain ⟨ρ', h₁, h₂, -⟩ := h σ.toRingEquiv hσ
  obtain rfl := unique σ h₁
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ N).2 (Ideal.mem_span_singleton.2 (h₂ i j))).trans_lt hN

end Monodromy

theorem exists_arithmetic_monodromy [Algebra Qbar F] (A : Transfer.PeriodMap p F) :
    ∃ S : Finset F, (S : Set F) ⊆ A.X ∧ ∀ X₀ : Subfield F, (S : Set F) ⊆ X₀ → IsGalois X₀ F →
      ∃ ρ₀ : (F ≃ₐ[X₀] F) →* Matrix (Fin A.genus ⊕ Fin A.genus) (Fin A.genus ⊕ Fin A.genus) ℤ_[p],
        Continuous ρ₀ ∧ ∀ σ y, σ (A.θ y) = A.θ (Siegel.act (ρ₀ σ) y) := by
  have := A.isGalois
  have := Embeddings.countable_of_fg A.fg
  have := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  obtain ⟨η⟩ := Embeddings.nonempty_embedding F
  have hθ : IsThetaNull (η ∘ algebraMap Qbar F ∘ A.ψ) (η ∘ A.θ) := by
    have : IsThetaNull (η ∘ algebraMap Qbar F ∘ A.ψ) fun y => η (A.θ y / 1) :=
      A.isThetaFamily 1 A.one_mem (η.comp (Subalgebra.val _).toRingHom)
    simpa only [div_one, Function.comp_def] using this
  have h0 : A.θ ≠ 0 := fun e => by simpa [e] using A.subset_range A.one_mem
  obtain ⟨T, hT, -, hact⟩ := Monodromy.exists_finite η hθ 0
  obtain ⟨S, hS, h⟩ := Monodromy.exists_finite_agree A.X hT
  refine ⟨(hS.image Subtype.val).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  refine ⟨Set.image_subset_iff.2 fun x _ => x.2, fun X₀ hX₀ _ => ?_⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Monodromy.exists_monoidHom η hθ h0 X₀ fun σ => by
    obtain ⟨τ, hτ⟩ := h σ.toRingEquiv fun c hc => σ.commutes ⟨c.1, hX₀ ⟨c, hc, rfl⟩⟩
    obtain ⟨ρ, hρ, -⟩ := hact (σ.toRingEquiv.trans τ.symm.toRingEquiv) fun x hx => τ.symm_apply_eq.2 (hτ x hx).symm
    have := (Monodromy.Acts.mk (σ := τ) (A.congruent τ) (A.map_θ τ)).comp hρ
    exact ⟨_, this.congruent, fun y => (τ.apply_symm_apply _).symm.trans (this.apply y)⟩
  exact ⟨ρ, hρ, fun σ => ((hρ' σ _).2 rfl).apply⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
