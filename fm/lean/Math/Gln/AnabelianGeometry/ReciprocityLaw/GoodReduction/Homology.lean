import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyCyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyField

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField Filter Matrix Polynomial

namespace Homology

def IsTwistedDual {R : Type} [CommRing R] {m n : ℕ} (c : R) (B : Matrix (Fin m) (Fin m) R)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ M, M * A = c • 1 ∧ M.charpoly = B.charpoly ∧ (M = 1 ↔ B = 1)

theorem IsTwistedDual.eq_one_iff {R : Type} [CommRing R] {m n : ℕ} {B : Matrix (Fin m) (Fin m) R}
    {A : Matrix (Fin n) (Fin n) R} (h : IsTwistedDual 1 B A) : A = 1 ↔ B = 1 := by
  obtain ⟨M, hM, -, hB⟩ := h
  rw [← hB]
  constructor <;> rintro rfl <;> simpa using hM

variable {k : Type} [Field k] {C : FieldCurve k} {ℓ N : ℕ} [Fact ℓ.Prime]

theorem transpose_toMatrix_mul {b : Module.Basis (Fin N) ℚ_[ℓ] (cohomology C ℓ)}
    {s : C.Ω ≃ₐ[C.F] C.Ω} {A : Matrix (Fin N) (Fin N) ℚ_[ℓ]} (hA : ActsBy b s A)
    {u : cohomology C ℓ →ₗ[ℚ_[ℓ]] cohomology C ℓ} {c : ℚ_[ℓ]}
    (hu : ∀ f (x y : C.geometric), y.1 = s * x.1 * s⁻¹ → (u f).1 y = c * f.1 x) :
    (LinearMap.toMatrix b b u)ᵀ * A = c • 1 := by
  have hval (v : Fin N → ℚ_[ℓ]) (x : C.geometric) :
      (b.equivFun.symm v).1 x = v ⬝ᵥ fun i => (b i).1 x := by
    simp [dotProduct]
  have h (x : C.geometric) : ((LinearMap.toMatrix b b u)ᵀ * A) *ᵥ (fun i => (b i).1 x) =
      (c • 1 : Matrix _ _ ℚ_[ℓ]) *ᵥ fun i => (b i).1 x := by
    rw [← mulVec_mulVec, ← hA x (MulAut.conjNormal s x) rfl, smul_mulVec, one_mulVec]
    funext i
    refine (hval _ _).symm.trans (.trans ?_ (hu (b i) x (MulAut.conjNormal s x) rfl))
    simp only [transpose_apply, LinearMap.toMatrix_apply, b.equivFun_symm_apply, b.sum_repr]
  refine funext fun i => b.equivFun.symm.injective (Subtype.ext (funext fun x => ?_))
  rw [hval, hval]
  exact congrFun (h x) i

variable (C) in
theorem exists_isTwistedDual (kummer : Kummer) [CharZero k] {κ : Type} [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] (j : κ →ₐ[k] C.Ω) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (J : Finset F), IsForm k κ J ∧ ∀ σ : κ ≃ₐ[k] κ,
      ∃ s : C.Ω ≃ₐ[C.F] C.Ω, (∀ y, j (σ y) = s (j y)) ∧
        ∀ {ℓ N : ℕ} [Fact ℓ.Prime] (T : TateModule k κ J ℓ)
          {b : Module.Basis (Fin N) ℚ_[ℓ] (cohomology C ℓ)} {A}, ActsBy b s A →
          IsTwistedDual ((cyclotomicCharacter C.Ω ℓ s.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) (T.ρ σ) A := by
  obtain ⟨F, _, _, i, J, hi, hJ, h⟩ := exists_geometricField C j
  refine ⟨F, inferInstance, inferInstance, J, hJ, fun σ => ?_⟩
  obtain ⟨s, t, hs, ht, hst⟩ := h σ
  refine ⟨s, hs, fun {ℓ N} _ T b A hA => ?_⟩
  obtain ⟨e, he⟩ := kummer k κ F C i ℓ T.N T.b hi T.ker T.range
  have := Module.Finite.of_basis b
  refine ⟨_, transpose_toMatrix_mul hA (u := e.conj (T.ρ σ).toLin') fun f x y hy => ?_, ?_, ?_⟩
  · simpa using he s t (T.ρ σ) hst (T.acts σ t ht) (e.symm f) x y hy
  · rw [charpoly_transpose, LinearMap.charpoly_toMatrix, e.charpoly_conj, charpoly_toLin']
  · rw [transpose_eq_one, ← LinearMap.toMatrix_id b, ← e.conj_id, ← toLin'_one]
    simp only [EmbeddingLike.apply_eq_iff_eq]

theorem exists_factor {L κ Ω : Type} [Field L] [Algebra L k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [Field Ω] [Algebra k Ω] (j : κ →ₐ[k] Ω) (θ : AlgebraicClosure L →+* Ω)
    (hθ : ∀ x : L, θ (algebraMap L _ x) = algebraMap k Ω (algebraMap L k x)) :
    ∃ θ' : AlgebraicClosure L →+* κ, ∀ y, j (θ' y) = θ y := by
  have h (y) : θ y ∈ j.range := (range_eq_setOf_isAlgebraic j).superset
    ((Algebra.IsIntegral.isIntegral (R := L) y).map_of_comp_eq (algebraMap L k) θ
      (RingHom.ext fun x => (hθ x).symm)).isAlgebraic
  exact ⟨(AlgEquiv.ofInjectiveField j).symm.toRingHom.comp (θ.codRestrict j.range h), fun y =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply ⟨θ y, h y⟩)⟩

end Homology
open Homology

theorem localGoodReduction_of (kummer : Kummer) (decomposition : DecompositionGroup)
    (residue : CompletionResidue) (reciprocal : WeilReciprocal) (classGroup : ClassGroupLocal) :
    LocalGoodReduction := by
  intro L _ _ w C θ p M _ ρ hθ hp ⟨b, hb⟩ hρ
  have : CharZero (w.adicCompletion L) := charZero_of_injective_ringHom (algebraMap L _).injective
  obtain ⟨κ, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra (w.adicCompletion L) κ),
      IsAlgClosure (w.adicCompletion L) κ :=
    ⟨AlgebraicClosure (w.adicCompletion L), inferInstance, inferInstance, inferInstance⟩
  have j : κ →ₐ[w.adicCompletion L] C.Ω := IsAlgClosed.lift
  obtain ⟨θ', hθ'⟩ := exists_factor j θ hθ
  obtain ⟨O, res, hO, hres, hI, hI', hFrob⟩ := decomposition L κ w θ' fun x =>
    j.injective ((hθ' _).trans ((hθ x).trans (j.commutes _).symm))
  obtain ⟨_, _, hq, hunit⟩ := residue L w
  have hq0 : w.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  have := Nat.finite_of_card_ne_zero (hq.trans_ne hq0)
  obtain ⟨F, _, _, J, hJ, h⟩ := exists_isTwistedDual C kummer j
  choose s hs dual using h
  replace hs (g y) : θ (res g y) = (s g).toRingEquiv (θ y) := by
    rw [← hθ', hres, hs, hθ']
    rfl
  obtain ⟨P, hmonic, hroots, hP⟩ := classGroup (w.adicCompletionIntegers L) (w.adicCompletion L)
    κ F O J p (fun a => (SetLike.ext_iff.1 hO a).trans
      ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩) hJ (hunit p hp) fun T g hg => by
    have h := dual g T (hb _ _ (hs g))
    rw [cyclotomicCharacter_eq_one hp (hs g) (.refl _) (hI g hg), hρ _ (hI g hg)] at h
    exact h.eq_one_iff.1 rfl
  rw [hq] at hroots hP
  have hWeil : IsWeilPolynomial w.asIdeal.absNorm P := ⟨hmonic, fun z hz => by
    rw [← hroots z (mem_aroots'.1 hz).2, Real.sqrt_sq (norm_nonneg z)]⟩
  refine ⟨P, hWeil, fun ℓ N _ ρ' hℓ ⟨b', hb'⟩ => ?_⟩
  obtain ⟨T, hT⟩ := hP ℓ (hunit ℓ hℓ)
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨g, hconj, hg⟩ := hI' σ hσ
    have h := dual g T (hb' _ _ (hs g))
    rw [cyclotomicCharacter_eq_one hℓ (hs g) hconj hσ] at h
    obtain ⟨c, rfl⟩ := isConj_iff.1 hconj
    rw [map_mul, map_mul, map_inv, conj_eq_one_iff]
    exact Units.ext (h.eq_one_iff.2 ((hT g).1 hg))
  · obtain ⟨g, hconj, hg⟩ := hFrob σ hσ
    obtain ⟨B, hB, hchar, -⟩ := dual g T (hb' _ _ (hs g))
    rw [cyclotomicCharacter_eq hℓ (hs g) hconj hσ, PadicInt.coe_natCast] at hB
    obtain ⟨c, rfl⟩ := isConj_iff.1 hconj
    rw [map_mul, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
    exact reciprocal _ _ _ P B _ hq0 hWeil (hchar.trans ((hT g).2 hg)) hB

theorem homologyFinitelyRamified_of (kummer : Kummer) (classGroup : ClassGroupGlobal) :
    HomologyFinitelyRamified := by
  intro L _ _ C θ ℓ N _ ρ hθ ⟨b, hb⟩
  obtain ⟨F, _, _, J, hJ, h⟩ := exists_isTwistedDual C kummer ⟨θ, hθ⟩
  obtain ⟨T, hT⟩ := classGroup L F J ℓ hJ
  have hℓ : ∀ᶠ w : Place L in cofinite, (ℓ : 𝓞 L) ∉ w.asIdeal := by
    simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 L)}) (by simpa using NeZero.ne ℓ)
  filter_upwards [hT, hℓ] with w hT hℓ σ hσ
  obtain ⟨s, hs, dual⟩ := h σ
  have h := dual T (hb s σ hs)
  rw [cyclotomicCharacter_eq_one (θ := θ) (s := s.toRingEquiv) hℓ hs (.refl σ) hσ] at h
  obtain ⟨𝔓, hprime, hover, hσ⟩ := hσ
  exact Units.ext (h.eq_one_iff.2 (hT 𝔓 hprime hover σ hσ))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
