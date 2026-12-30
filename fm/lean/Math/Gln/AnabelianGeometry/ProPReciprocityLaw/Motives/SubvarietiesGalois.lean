import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Countable
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesPoincare

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Family IntermediateField

variable {p : ℕ} [Fact p.Prime] {g g' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {τ : Matrix (Fin g') (Fin g') ℂ} {S : Set ℂ}

namespace Subvarieties
variable {k L : Type} [Field k] [Field L]

theorem eventually_apply_eq (c : k) : ∀ᶠ σ : k ≃+* k in globalGalois k, σ c = c :=
  mem_iInf_of_mem c (mem_principal_self _)

theorem eventually_of_ringEquiv (κ : k ≃+* L) {P : (L ≃+* L) → Prop} (h : ∀ᶠ σ in globalGalois L, P σ) :
    ∀ᶠ σ : k ≃+* k in globalGalois k, ∀ σ' : L ≃+* L, (∀ c, σ' (κ c) = κ (σ c)) → P σ' := by
  obtain ⟨T, hT, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  filter_upwards [hT.eventually_all.2 fun c _ => eventually_apply_eq (κ.symm c)] with σ hσ σ' hσ'
  exact h (Set.mem_iInter₂.2 fun c hc => by simpa [hσ c hc] using hσ' (κ.symm c))

theorem isAlgebraic_image_iff [Algebra ℚ k] [Algebra ℚ L] (j : k →+* L) {S : Set k} {x : k} :
    IsAlgebraic (adjoin ℚ (j '' S)) (j x) ↔ IsAlgebraic (adjoin ℚ S) x :=
  isAlgebraic_ringHom_iff_of_comp_eq (FRS := adjoin ℚ S ≃+* adjoin ℚ (j '' S))
    (((adjoin ℚ S).toSubfield.toSubring.equivMapOfInjective j j.injective).trans
      (RingEquiv.subringCongr congr($(adjoin_map ℚ S j.toRatAlgHom).toSubfield.toSubring)) :
        adjoin ℚ S ≃+* adjoin ℚ (j '' S)) j j.injective rfl

theorem exists_comp_eq_smul {n : Type} {u : n → ℂ} (σ σ' : ℂ ≃+* ℂ)
    (h : ∀ a b, σ (u a / u b) = σ' (u a / u b)) : ∃ c : ℂ, σ ∘ u = c • σ' ∘ u := by
  by_cases! hu : ∀ b, u b = 0
  · exact ⟨0, funext fun b => by simp [hu]⟩
  obtain ⟨b, hb⟩ := hu
  refine ⟨σ (u b) / σ' (u b), funext fun a => ?_⟩
  have := h a b
  rw [map_div₀, map_div₀, div_eq_iff (by simpa)] at this
  exact this.trans (div_mul_comm ..)

def moduli (Ω : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {ζ | ζ ^ 32 = 1} ∪ Set.range fun β : Quarter g × Quarter g => null Ω β.1 / null Ω β.2

theorem finite_moduli (Ω : Matrix (Fin g) (Fin g) ℂ) : (moduli Ω).Finite :=
  .union ((Polynomial.nthRootsFinset 32 (1 : ℂ)).finite_toSet.subset fun _ =>
    (Polynomial.mem_nthRootsFinset (by simp) _).2) (Set.finite_range _)

theorem isConjugate_of_moduli {σ : ℂ ≃+* ℂ} (h : ∀ x ∈ moduli Ω, σ x = x) : IsConjugate σ Ω Ω :=
  ⟨fun ζ hζ => h ζ (.inl hζ), exists_comp_eq_smul σ 1 fun a b => h _ (.inr ⟨(a, b), rfl⟩)⟩

theorem eventually_isConjugate (Ω : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ σ in globalGalois ℂ, IsConjugate σ Ω Ω :=
  ((finite_moduli Ω).eventually_all.2 fun c _ => eventually_apply_eq c).mono fun _ => isConjugate_of_moduli

theorem exists_injective_conjugate {τ' : Matrix (Fin g') (Fin g') ℂ} {σ : ℂ ≃+* ℂ}
    {i : Matrix (Fin (g + g)) (Fin (g' + g')) ℤ} (hΩ : IsPeriodMatrix Ω) (hτ : IsPeriodMatrix τ)
    (hτ' : IsPeriodMatrix τ') (hσ : IsConjugate σ Ω Ω) (conj : IsConjugate σ τ τ') (hi : IsHom τ Ω i)
    (inj : i.mulVec.Injective) : ∃ i', IsHom τ' Ω i' ∧ i'.mulVec.Injective := by
  obtain ⟨i', hi'⟩ := Varieties.exists_isConjugateHom hτ hτ' hΩ hΩ conj hσ hi
  obtain ⟨γ, hγ⟩ := Varieties.exists_isTateMatrix 3 hτ hτ' conj
  obtain ⟨δ, hδ⟩ := Varieties.exists_isTateMatrix 3 hΩ hΩ hσ
  obtain ⟨G, d, hd, left⟩ := exists_leftInverse inj
  have inj : (i.map (Int.cast : ℤ → ℤ_[3])).mulVec.Injective := fun x y e => by
    have := congr(G.map Int.cast *ᵥ $e)
    simp only [mulVec_mulVec, ← intCast_mul, left, intCast_smul] at this
    simpa [smul_mulVec, hd.ne'] using this
  have inj' : (i'.map (Int.cast : ℤ → ℤ_[3])).mulVec.Injective := by
    refine .of_comp_right ?_
      (mulVec_surjective_iff_isUnit.2 (Varieties.isUnit_of_isTateMatrix (by simp) hτ hτ' hγ))
    simpa [Function.comp_def, hi'.tate (by simp) hΩ hΩ hγ hδ] using
      (mulVec_injective_of_isUnit (Varieties.isUnit_of_isTateMatrix (by simp) hΩ hΩ hδ)).comp inj
  exact ⟨i', hi'.1, fun x y e => Int.cast_injective.comp_left <| inj' <| funext fun a => by
    simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℤ_[3]) (congrFun e a)⟩

end Subvarieties
open Subvarieties

theorem IsDefinedOver.isAlgebraic_div (hS : IsDefinedOver S Ω) {n : Type} {u : n → ℂ} {X : Set (n → ℂ)}
    (hX : X.Countable) (h : ∀ σ, IsConjugate σ Ω Ω → ∃ v ∈ X, ∃ c : ℂ, σ ∘ u = c • v) (a b : n) :
    IsAlgebraic (adjoin ℚ S) (u a / u b) := by
  refine isAlgebraic_of_countable_conjugates (finite_moduli Ω).countable
    ((hX.image fun v => v a / v b).insert 0) ?_ fun σ hσ => ?_
  · rintro ζ ((hζ : ζ ^ 32 = 1) | ⟨β, rfl⟩)
    exacts [.of_pow (n := 32) (by simp) (hζ ▸ isAlgebraic_one), hS _ _]
  obtain ⟨v, hv, c, hc⟩ := h σ (isConjugate_of_moduli hσ)
  replace hc : ∀ a, σ (u a) = c * v a := congrFun hc
  rw [map_div₀, hc, hc]
  obtain rfl | hc := eq_or_ne c 0
  exacts [.inl (by simp), .inr ⟨v, hv, (mul_div_mul_left _ _ hc).symm⟩]

theorem IsDefinedOver.isAlgebraic_torsionPoint (hS : IsDefinedOver S Ω) (hΩ : IsPeriodMatrix Ω) (a : ℕ)
    (m : Fin (g + g) → ℤ) : ∀ β β', IsAlgebraic (adjoin ℚ S)
      (torsionPoint Ω (p ^ a) m β / torsionPoint Ω (p ^ a) m β') := by
  refine hS.isAlgebraic_div (Set.countable_range (torsionPoint Ω (p ^ a))) fun σ hσ => ?_
  obtain ⟨γ, hγ⟩ := Varieties.exists_isTateMatrix p hΩ hΩ hσ
  obtain ⟨m', hm'⟩ := ZMod.intCast_surjective.comp_left
    (γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (p ^ a)))
  exact ⟨_, ⟨m', rfl⟩, hγ a m m' hm'⟩

theorem IsDefinedOver.of_isHom (hS : IsDefinedOver S Ω) (hΩ : IsPeriodMatrix Ω) (hτ : IsPeriodMatrix τ)
    {i : Matrix (Fin (g + g)) (Fin (g' + g')) ℤ} (hi : IsHom τ Ω i) (inj : i.mulVec.Injective) :
    IsDefinedOver S τ := by
  have : (⋃ i : Fin (g + g) → Fin (g' + g') → ℤ,
      {τ | IsPeriodMatrix τ ∧ IsHom τ Ω (of i) ∧ (of i).mulVec.Injective}).Countable :=
    Set.countable_iUnion fun i => Set.Subsingleton.countable fun _ h _ h' =>
      eq_of_isHom hΩ h.1 h'.1 h.2.1 h'.2.1 h.2.2
  refine hS.isAlgebraic_div (this.image null) fun σ hσ => ?_
  obtain ⟨τ', hτ', conj⟩ := Varieties.exists_isConjugate hτ hσ.1
  obtain ⟨i', hi'⟩ := exists_injective_conjugate hΩ hτ hτ' hσ conj hi inj
  exact ⟨_, ⟨τ', Set.mem_iUnion.2 ⟨i', hτ', hi'⟩, rfl⟩, conj.2⟩

end MainClauses.AnabelianReciprocity.ProP.Motives
