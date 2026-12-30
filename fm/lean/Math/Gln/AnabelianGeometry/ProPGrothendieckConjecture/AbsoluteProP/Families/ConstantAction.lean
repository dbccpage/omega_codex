import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup IntermediateField
theorem a1_sig (rk : RingHomPreservesConstants) {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} (fg : L.FG)
    (b : algebraicClosure K L = ⊥) (e : K →ₐ[ℚ_[p]] Qb p) (ι : Qb p →+* Ω) (h1 : ∀ x, x ∈ Set.range ι ↔ IsAlgebraic K x) (h2 : ∀ c, ι (e c) = algebraMap K Ω c)
    (θ : Ω →+* Ω) (h : ∀ x ∈ L, θ x ∈ L) : ∃ σ : G0 p, ∀ z, ι (σ z) = θ (ι z) := by
  have lift : ∀ (A : Type) [Field A] (i : A →+* Ω), (∀ a, ∃ a', i a' = θ (i a)) → ∃ φ : A →+* A, ∀ a, i (φ a) = θ (i a) := fun A _ i k => by
    choose φ hφ using k
    exact ⟨⟨⟨⟨φ, i.injective (by simp [hφ])⟩, fun x y => i.injective (by simp [hφ])⟩, i.injective (by simp [hφ]), fun x y => i.injective (by simp [hφ])⟩, hφ⟩
  obtain ⟨φ, hφ⟩ := lift K (algebraMap K Ω) fun c => by
    have := essFiniteType_iff.2 fg
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (b.le (mem_algebraicClosure_iff.2 ((rk p K).1 K L ((θ.comp (algebraMap K Ω)).codRestrict L fun c => h _ (L.algebraMap_mem c)) c (fg_top K L))))
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨s, hs⟩ := lift (Qb p) ι fun z => (h1 _).2 (((h1 _).1 ⟨z, rfl⟩).ringHom_of_comp_eq φ θ φ.injective (RingHom.ext hφ))
  let s' : Qb p →ₐ[ℚ_[p]] Qb p := ⟨s, fun c => ι.injective ((hs _).trans (by rw [← e.commutes, h2, ← hφ, (rk p K).2 K φ c]))⟩
  exact ⟨.ofBijective s' (Algebra.IsAlgebraic.algHom_bijective s'), hs⟩
theorem a1_of (br : HyperbolicCurveGaloisComparison) (gq : GaloisGroupStatement) (rk : RingHomPreservesConstants) (az : AutomorphismFamilyExists) : A1 := by
  intro p _ K Ω E _ _ _ _ _ _ L _ _ _ _ j p2 hp
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  obtain ⟨_, _, o, ι, q, q1, q2, q3, q4, q5, q6⟩ := br p K Ω E L j p2 hp e
  obtain ⟨Z, H, z1, -, -, z2, z3⟩ := az p E q q1 (q6 ▸ o) (q5 ▸ gq p K Ω E L j p2 ⟨e.toRingHom⟩ hp)
  obtain ⟨⟨C, c, -⟩, -, js, -⟩ := hp
  refine ⟨Z, z1, fun z m u a => z2 z m _ (q5.ge ⟨u, a, rfl⟩), z3.mono' fun z z' n ⟨θ, t1, t2⟩ => ?_⟩
  obtain ⟨σ, hσ⟩ := a1_sig rk c.1 c.2.2.1 e ι q2 q3 θ.toRingHom fun x => (t1 x).2
  replace hσ : ∀ z, ι (σ z) = θ (ι z) := hσ
  refine n σ ?_
  rw [Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
  refine congrArg (H.map ·) (MonoidHom.ext fun y => ?_)
  obtain ⟨s, hs⟩ := js (z' y)
  let t : Ω ≃ₐ[L] Ω := .ofRingEquiv (f := (θ.symm.trans s.toRingEquiv).trans θ) fun x =>
    (congrArg θ (s.commutes ⟨θ.symm x.1, (t1 _).1 ((θ.apply_symm_apply x.1).symm ▸ x.2)⟩)).trans (θ.apply_symm_apply _)
  have ht : ∀ x, θ (s x) = t (θ x) := fun x => congrArg (fun w => θ (s w)) (θ.symm_apply_apply x).symm
  have k := t2 s t ht
  rw [hs, Function.comp_apply, z'.symm_apply_apply] at k
  show q (z y) = σ * q (z' y) * σ⁻¹
  rw [k, ← hs, eq_mul_inv_iff_mul_eq]
  refine AlgEquiv.ext fun w => ι.injective ?_
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, q4, hσ, hσ, q4, ht]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
