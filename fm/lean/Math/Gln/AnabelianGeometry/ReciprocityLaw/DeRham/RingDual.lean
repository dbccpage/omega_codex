import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Dual
open NumberField Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L] {n : ℕ}
  {t : GaloisGroup L →ₜ* GL (Fin n) (PadicAlgCl p)}
  {r : GaloisGroup L →* GL (Fin n) (PadicAlgCl p)} (hr : ∀ σ, (r σ).val = dual t σ)
include hr

omit [NumberField L] in
theorem continuous : Continuous r := by
  have h : Continuous fun σ => (r σ).val := by
    simp only [hr]
    exact (Units.continuous_val.comp (t.continuous.comp continuous_inv)).matrix_transpose
  exact Units.continuous_iff.2 ⟨h, by simp only [← map_inv]; exact h.comp continuous_inv⟩

omit [NumberField L] in
theorem irreducible (h : AbelianCuspForms.Irreducible t) : AbelianCuspForms.Irreducible r := by
  refine ⟨h.1, fun W hW => ?_⟩
  let e := dotProductEquiv (PadicAlgCl p) (Fin n)
  have : AbelianCuspForms.Stable t (W.dualAnnihilator.comap e.toLinearMap) := fun σ x hx => by
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hx ⊢
    intro w hw
    have : x ⬝ᵥ ((r σ⁻¹).val *ᵥ w) = 0 := hx _ (hW σ⁻¹ w hw)
    rwa [hr, dual, inv_inv, dotProduct_mulVec, vecMul_transpose] at this
  rcases h.2 _ this with h | h <;> rw [Submodule.comap_equiv_eq_map_symm] at h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

theorem ramified (h : ∀ᶠ v : Place L in cofinite, ∀ σ, IsInertia v σ → t σ = 1) :
    {𝔭 : Ideal (𝓞 L) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure L)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia (GaloisGroup L), r σ ≠ 1}.Finite := by
  refine (((eventually_cofinite.1 h).image fun v => v.asIdeal).insert ⊥).subset ?_
  rintro 𝔭 ⟨𝔓, hm, ho, σ, hσ, hne⟩
  refine or_iff_not_imp_left.2 fun h0 => ⟨⟨𝔭, ho.over ▸ inferInstance, h0⟩, fun H => hne ?_, rfl⟩
  exact Units.ext (by simp [hr, dual, H σ ⟨𝔓, hm.isPrime, ho, hσ⟩])

omit [NumberField L] in
theorem exists_subgroup (w : ℕ) (h : (Set.range fun σ : GaloisGroup L => algebraMap ℤ_[p] (PadicAlgCl p)
      (cyclotomicCharacter (AlgebraicClosure L) p σ.toRingEquiv) ^ w • (r σ).val).Finite) :
    ∃ U : Subgroup (GaloisGroup L), U.FiniteIndex ∧ ∀ σ ∈ U, (t σ).val =
      ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ w • 1 := by
  let χ : GaloisGroup L →* PadicAlgCl p :=
    (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom.comp ((Units.coeHom _).comp
      ((cyclotomicCharacter (AlgebraicClosure L) p).comp (MulSemiringAction.toRingAut _ _)))
  let f : GaloisGroup L →* Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
    { toFun σ := χ σ ^ w • (r σ).val
      map_one' := by simp
      map_mul' a b := by rw [map_mul, map_mul, mul_pow, Units.val_mul, smul_mul_smul_comm] }
  have : Finite f.toHomUnits.range :=
    ((h.preimage Units.val_injective.injOn).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨σ, rfl⟩) :
      (f.toHomUnits.range : Set _).Finite).to_subtype
  refine ⟨f.toHomUnits.ker, inferInstance, fun σ hσ => ?_⟩
  have h₁ : χ σ ^ w • (r σ).val = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hσ)
  have h₂ := congrArg (fun M => (t σ).val * Mᵀ) h₁
  simp only [hr, dual, transpose_smul, transpose_transpose, transpose_one, mul_one, map_inv,
    mul_smul_comm, Units.mul_inv] at h₂
  rw [← h₂, ← algebraMap_smul (R := ℚ_[p]) (PadicAlgCl p), map_pow]
  rfl

omit [NumberField L] in
theorem hasWeights_iff {Ω : Type} [Field Ω] [Algebra L Ω] (c : Ω ≃ₐ[L] AlgebraicClosure L)
    (e : Ω →+* PadicAlgCl p) (e' : AlgebraicClosure L →+* PadicAlgCl p) (he : ∀ y, e y = e' (c y))
    (h : Multiset ℤ) :
    (∃ (x : Module.Basis (Fin n) ℂ_[p] (Fin n → ℂ_[p])) (a : Fin n → ℤ), Finset.univ.val.map a = h ∧
      ∀ᶠ g : LocalGroup p in 𝓝 1, ∃ s : Ω ≃ₐ[L] Ω, (∀ y, e (s y) = g (e y)) ∧ ∀ j,
        (r (c.autCongr s)).val.map (algebraMap _ ℂ_[p]) *ᵥ (fun i => act g (x j i)) =
          (algebraMap ℚ_[p] ℂ_[p] (cyclotomic g))⁻¹ ^ a j • x j) ↔ HasWeights (dual t) e' h := by
  refine exists₂_congr fun x a => and_congr_right' (eventually_congr (.of_forall fun g => ?_))
  rw [c.autCongr.surjective.exists]
  refine exists_congr fun s => and_congr ?_ (by rw [hr])
  rw [c.surjective.forall]
  simp [he]

theorem isAbelianRep {A : AbelianCuspForms.Pair L (PadicAlgCl p)} {d : ℕ} {t' : AbelianCuspForms.Rep L p n}
    (h : AbelianCuspForms.Constituent A.A A.φ d t') (hr' : ∀ σ, (r σ).val = dual t' σ) :
    Galois.IsAbelianRep t := by
  refine ⟨1, fun _ => A, fun _ => n, fun _ => d, fun _ => t', fun _ => h, fun σ => ?_⟩
  have := (hr σ⁻¹).symm.trans (hr' σ⁻¹)
  rw [dual, dual, inv_inv, transpose_inj] at this
  simp [this]

omit hr [NumberField L] in
theorem exists_pair (A : AbelianCuspForms.Pair L (PadicAlgCl p)) (ι : ℂ ≃+* PadicAlgCl p)
    (Q : ∀ B : AbelianCuspForms.AbelianVariety L, (B.Centre → PadicAlgCl p) → Prop) (h : Q A.A A.φ) :
    ∃ A' : AbelianCuspForms.Pair L ℂ, Q A'.A fun e => ι (A'.φ e) :=
  ⟨⟨A.A, A.simple, fun e => ι.symm (A.φ e), fun e h => by rw [A.map_one e h, map_one],
    fun a b c h => by rw [A.map_add a b c h, map_add],
    fun a b c h => by rw [A.map_mul a b c h, map_mul]⟩, by simpa using h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Dual
