import Gln.AnabelianGeometry.ReciprocityLaw.Motives.TorsionBases
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Uniformisation.ClassGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Family ProPGrothendieck.FW AnabelianReciprocityLaw.Jacobians.Action

namespace Uniformisation
open Conorm

theorem eventually_apply_eq {k : Type} [Field k] (c : k) : ∀ᶠ σ in globalGalois k, σ c = c :=
  mem_iInf_of_mem c (mem_principal_self _)

theorem eventually_lift_mem {K E : Type} [Field K] [Field E] [Algebra K E] {J : Set E}
    (hJ : IntermediateField.adjoin K J = ⊤) {U : Set (E ≃+* E)} (hU : U ∈ globalGalois E) :
    ∀ᶠ σ in globalGalois K, ∀ s : E ≃+* E, (∀ c, s (algebraMap K E c) = algebraMap K E (σ c)) →
      (∀ z ∈ J, s z = z) → s ∈ U := by
  let l : Filter ((K ≃+* K) × (E ≃+* E)) := comap Prod.fst (globalGalois K) ⊓
    𝓟 {x | (∀ c, x.2 (algebraMap K E c) = algebraMap K E (x.1 c)) ∧ ∀ z ∈ J, x.2 z = z}
  suffices Tendsto Prod.snd l (globalGalois E) from
    (eventually_comap.1 (eventually_inf_principal.1 (this.eventually_mem hU))).mono
      fun σ h s hs hz => h (σ, s) rfl ⟨hs, hz⟩
  refine tendsto_iInf.2 fun f => tendsto_principal.2 ?_
  change ∀ᶠ x in l, x.2 f = f
  have hf := hJ.ge (IntermediateField.mem_top (x := f))
  induction hf using IntermediateField.adjoin_induction with
  | mem z hz => exact mem_inf_of_right fun x hx => hx.2 z hz
  | algebraMap c =>
    exact eventually_inf_principal.2 (((eventually_apply_eq c).comap _).mono fun x hc hx => by rw [hx.1, hc])
  | add _ _ _ _ h h' => exact (h.and h').mono fun x h => by rw [map_add, h.1, h.2]
  | inv _ _ h => exact h.mono fun x h => by rw [map_inv₀, h]
  | mul _ _ _ _ h h' => exact (h.and h').mono fun x h => by rw [map_mul, h.1, h.2]

variable {L : Type} [Field L] [NumberField L] (j : AlgebraicClosure L →+* ℂ)

theorem exists_finiteIndex : ∃ G : Subgroup (ℂ ≃+* ℂ), G.FiniteIndex ∧
    ∀ σ ∈ G, ∃ τ : AnabelianReciprocityLaw.GaloisGroup L, ∀ c, σ (j c) = j (τ c) := by
  let _ : MulAction (ℂ ≃+* ℂ) (L →+* ℂ) :=
    { smul σ φ := σ.toRingHom.comp φ, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  algebraize [j, j.comp (algebraMap L _)]
  refine ⟨MulAction.stabilizer _ (algebraMap L ℂ), Subgroup.finiteIndex_iff_finite_quotient.2
    (.of_injective _ (MulAction.injective_ofQuotientStabilizer _ _)), fun σ hσ => ?_⟩
  let σ' : ℂ ≃ₐ[L] ℂ := .ofRingEquiv (f := σ) (RingHom.congr_fun (MulAction.mem_stabilizer_iff.1 hσ))
  exact ⟨σ'.restrictNormal _, fun c => (σ'.restrictNormal_commutes _ c).symm⟩

variable {p : ℕ} [Fact p.Prime]

theorem exists_periodMatrix (jacobians : JacobiansExist p) {F : Type} [Field F] [Algebra (AlgebraicClosure L) F]
    {J : Finset F} (hJ : IntermediateField.adjoin (AlgebraicClosure L) (J : Set F) = ⊤)
    (hF : Algebra.trdeg (AlgebraicClosure L) F = 1) {n : ℕ} {b : (Fin n → ℚ_[p]) →+ To (AlgebraicClosure L) F}
    (hb : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) {ρ : AnabelianReciprocityLaw.GaloisGroup L → Matrix (Fin n) (Fin n) ℚ_[p]}
    (hρ : ∀ τ : AnabelianReciprocityLaw.GaloisGroup L, ∃ s : F ≃+* F,
      (∀ c, s (algebraMap _ F c) = algebraMap _ F (τ.toRingEquiv c)) ∧ (∀ z ∈ J, s z = z) ∧
        ∀ v, Ph s.symm.toRingHom (b v) (b (ρ τ *ᵥ v))) :
    ∃ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (M : Matrix (Fin (g + g)) (Fin n) ℚ_[p]), IsPeriodMatrix Ω ∧
      IsDefinedOver ∅ Ω ∧ (∃ N : Matrix (Fin n) (Fin (g + g)) ℚ_[p], N * M = 1) ∧
      ∀ᶠ σ in globalGalois ℂ, ∀ τ : AnabelianReciprocityLaw.GaloisGroup L, (∀ c, σ (j c) = j (τ c)) →
        ∃ γ, IsTateMatrix (l := p) σ Ω Ω γ ∧ γ.map PadicInt.Coe.ringHom * M = M * ρ τ := by
  have := fn_iff.1 ⟨⟨J, hJ⟩, hF⟩
  obtain ⟨E, _, _, _, ε, h⟩ := exists_isConstantExtension F j
  obtain ⟨g, Ω, b', hΩ⟩ := jacobians E (fn_iff.2 ‹_›)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (g + g)) (Fin n) ℚ_[p], ∀ v, b' (M *ᵥ v) = conormTorsion h (b v) :=
    toLin'.surjective.exists.1 <| AnabelianReciprocityLaw.Jacobians.exists_linear_lift hΩ.ker hΩ.range ((conormTorsion h).comp b)
      fun v hv => by simp [(hb v).2 hv]
  choose s₀ hs₀ fixes acts using hρ
  refine ⟨g, Ω, M, hΩ.isPeriodMatrix, ?_, ?_, ?_⟩
  · obtain ⟨G, _, hG⟩ := exists_finiteIndex j
    exact hΩ.isDefinedOver ∅ G Set.countable_empty Subgroup.FiniteIndex.index_ne_zero fun σ hσ =>
      (hG σ hσ).elim fun τ hτ => (exists_ringEquiv h hτ (hs₀ τ)).imp fun _ => And.left
  · obtain ⟨N, hN⟩ := M.toLin'.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.2
      fun u v (e : M *ᵥ u = M *ᵥ v) => AnabelianReciprocityLaw.Motives.TorsionBases.eq_of_forall_smul hb fun c =>
        conormTorsion_injective h <| by rw [← hM, ← hM, mulVec_smul, mulVec_smul, e]
    exact ⟨N.toMatrix', toLin'.injective (by simpa using hN)⟩
  · filter_upwards [eventually_lift_mem ((adjoin_image_eq h.map_const hJ).trans h.adjoin_eq)
      hΩ.exists_isTateMatrix] with σ hσ τ hτ
    obtain ⟨s, hs, hε⟩ := exists_ringEquiv h hτ (hs₀ τ)
    obtain ⟨γ, hγ, H⟩ := hσ s hs (Set.forall_mem_image.2 fun z hz => by rw [hε, fixes τ z hz]) σ hs
    refine ⟨γ, hγ, toLin'.injective (AnabelianReciprocityLaw.Jacobians.linear_lift_unique hΩ.ker fun v => ?_)⟩
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, (pushforwardRel_symm_iff_mapTorsion hs).1 (H _), hM, hM,
      (pushforwardRel_symm_iff_mapTorsion (hs₀ τ)).1 (acts τ v), conormTorsion_mapTorsion h (hs₀ τ) hs hε]

theorem exists_subquotient {K K' V : Type} [Field K] [Field K'] [AddCommGroup V] [Module K' V] (e : K →+* K')
    {a b c : ℕ} {M : Matrix (Fin a) (Fin b) K} {N : Matrix (Fin b) (Fin a) K} {q : Matrix (Fin c) (Fin b) K}
    {i : V →ₗ[K'] Fin c → K'} (hM : N * M = 1) (hq : Function.Surjective q.mulVec) (hi : Function.Injective i) :
    ∃ (W : Submodule K' (Fin a → K')) (π : (Fin a → K') →ₗ[K'] V), W.map π = ⊤ ∧
      ∀ (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) (C : Matrix (Fin c) (Fin c) K) (R : V → V),
        A * M = M * B → q * B = C * q → (∀ v, i (R v) = C.map e *ᵥ i v) →
        ∀ x ∈ W, A.map e *ᵥ x ∈ W ∧ π (A.map e *ᵥ x) = R (π x) := by
  obtain ⟨r, hr⟩ := mulVec_surjective_iff_exists_right_inverse.1 hq
  obtain ⟨i', hi'⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let W := ((LinearMap.range i).comap (q.map e).mulVecLin).map (M.map e).mulVecLin
  let π := i' ∘ₗ ((q * N).map e).mulVecLin
  have key {v y} (h : i v = q.map e *ᵥ y) : M.map e *ᵥ y ∈ W ∧ π (M.map e *ᵥ y) = v := by
    refine ⟨⟨y, ⟨v, h⟩, rfl⟩, (congrArg i' ?_).trans (LinearMap.congr_fun hi' v)⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc, hM, Matrix.mul_one, h]
  refine ⟨W, π, top_unique fun v _ => ⟨_, key (y := r.map e *ᵥ i v) ?_⟩, ?_⟩
  · rw [mulVec_mulVec, ← Matrix.map_mul, hr, Matrix.map_one _ e.map_zero e.map_one, one_mulVec]
  rintro A B C R hA hB hC _ ⟨y, ⟨v, hv : i v = q.map e *ᵥ y⟩, rfl⟩
  rw [mulVecLin_apply, (key hv).2, mulVec_mulVec, ← Matrix.map_mul, hA, Matrix.map_mul, ← mulVec_mulVec]
  exact key (by simp only [hC, hv, mulVec_mulVec, ← Matrix.map_mul, hB])

end Uniformisation

open Uniformisation in
theorem uniformisation {p : ℕ} [Fact p.Prime] (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian)
    (jacobians : JacobiansExist p) : Uniformisation p := by
  rintro k _ κ V _ _ R ⟨L, _, _, ι, A, T, i, hA, hi, hR⟩
  obtain ⟨_, U, q, C, b, onto, hq, one, hb, hρ, -⟩ := quotient L _ (.refl _) A hA p T
  have _ : Unique (Fin C.r) := one ▸ inferInstance
  obtain ⟨g, Ω, M, hΩ, algebraic, ⟨N, hN⟩, hM⟩ := exists_periodMatrix (κ.toRingHom.comp ι) jacobians
    (C.gen default).1 (C.gen default).2 (b := (Pi.evalAddMonoidHom _ default).comp b) (ρ := fun τ => U.ρ τ)
    (fun v => .trans (by rw [funext_iff, Unique.forall_iff]; rfl) (hb.1 v)) fun τ => by
      obtain ⟨u, hu, H⟩ := hρ τ
      obtain ⟨s, hs, hJ, hu⟩ := hu.2 default
      exact ⟨s, hs, hJ, fun v => by simpa [← H v] using hu (b v)⟩
  obtain ⟨W, π, hW, hπ⟩ := exists_subquotient (algebraMap ℚ_[p] _) hN onto hi
  have : Tendsto (fun σ : k ≃+* k => κ.symm.trans (σ.trans κ)) (globalGalois k) (globalGalois ℂ) :=
    tendsto_iInf.2 fun c => tendsto_principal.2 ((eventually_apply_eq (κ.symm c)).mono fun σ h => by simp [h])
  refine ⟨g, Ω, W, π, hΩ, algebraic, hW, ?_⟩
  filter_upwards [hR, this.eventually hM] with σ ⟨τ, hτ, hσ⟩ hM
  obtain ⟨γ, hγ, hM⟩ := hM τ (by simp [hτ])
  exact ⟨γ, hγ, hπ _ _ _ _ hM (hq τ) hσ⟩

end MainClauses.AnabelianReciprocity.ProP.Motives
