import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Fields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Package
open Filter Family Family.Varieties ProP.Count

variable {S G G' : Set ℂ} {ψ : ℂ → ℂ} {σ σ' τ : ℂ ≃+* ℂ} {c : ℂ}

theorem apply_mem_hull (h : ∀ s ∈ G, σ s ∈ G') (hc : c ∈ hull G) : σ c ∈ hull G' := by
  have le : Algebra.adjoin ℚ G ≤ (Algebra.adjoin ℚ G').comap σ.toRingHom.toRatAlgHom :=
    Algebra.adjoin_le fun s hs => Algebra.subset_adjoin (h s hs)
  exact IsIntegral.map_of_comp_eq
    (σ.toRingHom.restrict (Algebra.adjoin ℚ G) (Algebra.adjoin ℚ G') fun _ h => le h) σ.toRingHom rfl hc

theorem decompositionSet_anti (h : G ⊆ G') : decompositionSet G' ψ ⊆ decompositionSet G ψ :=
  fun _ ⟨σ', fixes, lifts⟩ =>
    ⟨σ', fun c hc => fixes c (h hc), fun c hc => lifts c (apply_mem_hull (σ := 1) h hc)⟩

def decompositionGroup (G : Set ℂ) (ψ : ℂ → ℂ) : Subgroup (ℂ ≃+* ℂ) where
  carrier := decompositionSet G ψ
  one_mem' := ⟨1, fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := fun {σ _} ⟨σ', h⟩ ⟨τ', k⟩ =>
    ⟨σ' * τ', fun c hc => (congrArg σ (k.1 c hc)).trans (h.1 c hc), fun c hc =>
      (h.2 _ (apply_mem_hull (fun s hs => (k.1 s hs).symm ▸ hs) hc)).trans (congrArg σ' (k.2 c hc))⟩
  inv_mem' := fun {σ} ⟨σ', h⟩ => by
    have fixes (c) (hc : c ∈ G) : σ.symm c = c := σ.symm_apply_eq.2 (h.1 c hc).symm
    refine ⟨σ'.symm, fixes, fun c hc => σ'.eq_symm_apply.2 ?_⟩
    exact (h.2 _ (apply_mem_hull (σ := σ.symm) (fun s hs => (fixes s hs).symm ▸ hs) hc)).symm.trans
      (congrArg ψ (σ.apply_symm_apply c))

variable {g a n l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ}

theorem isVarietyOver_moduli (h : IsPeriodMatrix Ω) : IsVarietyOver (moduli Ω) Ω :=
  ⟨h, fun β β' => subset_algebraicOver ⟨β, β', rfl⟩⟩

theorem moduli_subset (h : IsVarietyOver S Ω) : moduli Ω ⊆ algebraicOver S :=
  fun _ ⟨β, β', e⟩ => e ▸ h.2 β β'

def FixesConjugates (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (n : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ i : Fin (n + 1), IsConjugate ((τ ^ i.val)⁻¹ * σ * τ ^ i.val) Ω Ω

theorem eventually_fixesConjugates (h : IsPeriodMatrix Ω)
    (hS : ∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) :
    ∀ᶠ σ in fixing (algebraicOver S), FixesConjugates Ω τ n σ :=
  eventually_all.2 fun i =>
    (tendsto_conj (hS i i.is_le)).eventually (eventually_isConjugate (isVarietyOver_moduli h))

theorem eventually_norm_sub_one (hl : l ≠ 2) (h : IsPeriodMatrix Ω)
    (hS : ∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) :
    ∀ᶠ σ in fixing (algebraicOver S), ∀ (i : Fin (n + 1)) a b,
      ‖(shift τ i (tate l Ω) σ - 1) a b‖ < 1 := by
  simp only [eventually_all, Matrix.sub_apply, ← dist_eq_norm]
  intro i a b
  have := (tendsto_tate hl (isVarietyOver_moduli h)).comp (tendsto_conj (hS i i.is_le))
  exact Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 this a) b) 1 one_pos

def action (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (D : Subgroup (ℂ ≃+* ℂ))
    (hD : ∀ σ ∈ D, FixesConjugates Ω τ n σ) : D →* Fin (n + 1) → GL (Fin (g + g)) ℤ_[l] :=
  MonoidHom.pi fun i => MonoidHom.toHomUnits
    { toFun σ := shift τ i (tate l Ω) σ
      map_one' := by simpa [shift] using tate_eq hl h (isTateMatrix_one h)
      map_mul' σ σ' := by
        simpa [shift, mul_assoc] using tate_mul hl h (hD σ σ.2 i) (hD σ' σ'.2 i) }

theorem shift_tate_mul_hom (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (hA : IsVarietyOver ∅ A) {φ}
    (hφ : IsHom A Ω φ) (kA : FixesConjugates A τ n σ) (k : FixesConjugates Ω τ n σ') {m : ℕ}
    (e : ∀ c, IsAlgebraic ℚ c → σ' c = (σ ^ m) c) (i : Fin (n + 1)) :
    shift τ i (tate l Ω) σ' * φ.map (Int.cast : ℤ → ℤ_[l]) =
      φ.map (Int.cast : ℤ → ℤ_[l]) * shift τ i (tate l A) σ ^ m := by
  let t := τ ^ i.val
  have power (m : ℕ) : IsConjugate ((t⁻¹ * σ * t) ^ m) A A ∧
      IsTateMatrix ((t⁻¹ * σ * t) ^ m) A A (shift τ i (tate l A) σ ^ m) := by
    induction m with
    | zero => exact ⟨isConjugate_one A, isTateMatrix_one hA.1⟩
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact ⟨isConjugate_mul ih.1 (kA i), isTateMatrix_mul ih.2 (isTateMatrix_tate l hA.1 (kA i))⟩
  have same (z) (hz : IsAlgebraic (moduliField A) z) : (t⁻¹ * σ' * t) z = ((t⁻¹ * σ * t) ^ m) z := by
    have algebraic : IsAlgebraic ℚ z := algebraicOver_empty.le (mem_algebraicOver_of_isAlgebraic hA hz)
    rw [show (t⁻¹ * σ * t) ^ m = t⁻¹ * σ ^ m * t from conj_pow (a := t⁻¹)]
    exact congrArg t.symm (e _ (algebraic.algHom t.toRingHom.toRatAlgHom))
  rw [← tate_eq hl hA.1 (isTateMatrix_congr hA.1 same (power m).2)]
  refine tate_mul_hom hl hA.1 h ((isConjugate_self_iff hA.1).2 fun z hz => ?_) (k i) hφ
  exact (same z (isAlgebraic_algebraMap (⟨z, hz⟩ : moduliField A))).trans
    ((isConjugate_self_iff hA.1).1 (power m).1 z hz)

end MainClauses.AnabelianReciprocity.ProP.Index.Package
