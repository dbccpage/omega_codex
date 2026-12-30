import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceBoundaryTwist
open Function Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {G Λ B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [CommRing B] [IsDomain B]

theorem eq_zero_of_aeval [CharP B p] {g : G} (hg : ¬ IsOfFinOrder g) {P : B[X]} (h : aeval (Iwasawa.of B g) P = 0) : P = 0 := by
  by_contra n
  let i := algebraMap B (FractionRing B)
  have := charP_of_injective_ringHom (IsFractionRing.injective B (FractionRing B)) p
  refine Iwasawa.isPrimitive_aeval (p := p) hg (P := P.map i) (map_ne_zero ((Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).2 n)) ?_
  have := map_aeval_eq_aeval_map (φ := i) (ψ := Iwasawa.mapCoeff G i) (RingHom.ext fun _ => by simp) P (Iwasawa.of B g)
  simp only [h, map_zero, Iwasawa.mapCoeff_of] at this
  simp [← this]

variable (p) in
theorem exists_edge : ∃ E : Edge p (Multiplicative ℤ_[p]), E.D = ⊤ ∧ ∀ x, E.ℓ x = 1 ↔ x = 1 :=
  ⟨.of ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩ ⊤ (IsFiniteZpModule.subgroup _ isClosed_univ)
    ⟨.ofAdd 1, trivial, one_ne_zero (α := ℚ_[p])⟩, rfl, fun x => PadicInt.coe_eq_zero (x := x.toAdd)⟩

theorem exists_curve [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] (E : Edge p G) (a : G →ₜ* Multiplicative ℤ_[p])
    (ha : ∀ d ∈ E.D, a d = 1 ↔ E.ℓ d = 1) (j : Λ →+* B) [IsLocalHom j] (P : Ideal B) [hP : P.IsPrime] (hp : (p : B) ∈ P) (χ : G →* Bˣ)
    (hχ : ∀ g, (χ g : B) - 1 ∈ maximalIdeal B) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (i : B →+* O) (f : E.𝔸 Λ →+* O) (q : Ideal O) (_ : q.IsPrime), Injective i ∧ q.comap i = P ∧
      (∀ r, f (algebraMap _ _ r) = i (j r)) ∧ (∀ g, a g = 1 → f (E.univ Λ g) = i (χ g)) ∧
      ∀ g, a g ≠ 1 → ∀ H : B[X], H.eval₂ i (f (E.univ Λ g)) ∈ q → ∀ n, H.coeff n ∈ P := by
  obtain ⟨E', top, hE⟩ := exists_edge p
  have : PComplete p B := .of_mem _ (le_maximalIdeal hP.ne_top hp)
  have : CharP (B ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
  let π := Ideal.Quotient.mk P
  have : IsLocalRing (B ⧸ P) := .of_surjective' π Ideal.Quotient.mk_surjective
  have : IsLocalHom π := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal (B ⧸ P)) (B ⧸ P) := by
    have : CA.IsCNL B := {}
    exact (CA.isCNL_of_finite_of_isLocalRing π (.of_surjective _ Ideal.Quotient.mk_surjective)).isAdicComplete
  have h : E.IsHom E' a := ⟨fun _ _ => top ▸ trivial, fun d hd => (hE _).trans (ha d hd)⟩
  obtain ⟨f, f1, f2⟩ : ∃ f : E.𝔸 Λ →+* E'.𝔸 B, (∀ r, f (algebraMap _ _ r) = algebraMap _ _ (j r)) ∧
      ∀ g, f (E.univ Λ g) = algebraMap _ _ (χ g : B) * E'.univ B (a g) := by
    refine ⟨(Edge.map h (.id B)).comp ((E.twist χ hχ).comp (E.spec j)), fun r => ?_, fun g => ?_⟩
    · rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), IsScalarTower.algebraMap_apply B (Iwasawa B (Multiplicative ℤ_[p]))]
      simp
    · rw [IsScalarTower.algebraMap_apply B (Iwasawa B (Multiplicative ℤ_[p]))]
      simp
  refine ⟨E'.𝔸 B, _, inferInstance, algebraMap _ _, f, RingHom.ker (E'.spec π), RingHom.ker_isPrime _,
    E'.algebraMap_injective.comp (FaithfulSMul.algebraMap_injective B _), Ideal.ext fun b => ?_, f1, fun g e => by rw [f2, e]; simp, fun g n H e k => ?_⟩
  · rw [Ideal.mem_comap, RingHom.mem_ker, Edge.spec_algebraMap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff _ E'.algebraMap_injective).trans (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (B ⧸ P) _))
  · have z : (H.map π).comp (C (π (χ g)) * X) = 0 := by
      refine eq_zero_of_aeval (p := p) (not_isOfFinOrder_of_isMulTorsionFree n) (E'.algebraMap_injective ?_)
      rw [map_zero, ← aeval_algebraMap_apply, ← RingHom.mem_ker.1 e, hom_eval₂, aeval_comp, aeval_def, eval₂_map, f2]
      congr 1
      · exact RingHom.ext fun b => (E'.spec_algebraMap π b).symm
      · simp [Edge.spec_algebraMap]
    have := congrArg (coeff · k) z
    simp only [comp_C_mul_X_coeff, coeff_map, coeff_zero, (((χ g).isUnit.map π).pow k).mul_left_eq_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this

end ArtinSoluble.L.SliceTheory.SliceBoundaryTwist
