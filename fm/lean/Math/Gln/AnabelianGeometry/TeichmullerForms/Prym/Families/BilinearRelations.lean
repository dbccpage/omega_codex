import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.HodgeDecomposition
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.PrymDifferentialBundle
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Polarisations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Module Siegel ComplexConjugate
open scoped InnerProductSpace

variable {G : Type} [Group G] [Fintype G] {Λ : Subgroup G} {n g : ℕ} {W : Cover G n ℂ} {Δ : ℂ[X]} {a : G → ℤ}

def project (a : G → ℤ) (α : Point W Δ → ℂ × ℂ) : Point W Δ → ℂ × ℂ := ∑ γ, a γ • α ∘ deck γ

theorem project_mem (a : G → ℤ) {α : Point W Δ → ℂ × ℂ} (h : α ∈ cocycles W Δ) : project a α ∈ cocycles W Δ :=
  sum_mem fun γ _ => zsmul_mem (comp_deck_mem h γ) _

namespace Jacobian
variable (J : Jacobian W Δ)

theorem exists_expand_eq_smul (γ : G) (v : J.V) : ∃ w, J.expand w = γ • J.expand v := by
  obtain ⟨h₁, h₂⟩ := (J.mem_range _).1 ⟨v, rfl⟩
  refine (J.mem_range _).2 ⟨smul_mem_differentials γ h₁, fun w hw hi => ?_⟩
  rw [← residue_group_smul γ⁻¹, smul_mul', inv_smul_smul]
  exact h₂ _ (γ⁻¹ • (⟨w, hw⟩ : W.fractions)).2 (hi.map_of_comp_eq (MulSemiringAction.toRingHom G W.ring γ⁻¹)
    (MulSemiringAction.toRingHom G (Series G n ℂ) γ⁻¹) rfl)

variable (Λ) in
def prym : Submodule ℂ J.V := (prymDifferentials Λ W).comap J.expand

theorem map_prym (hΛ : HasNoResidues Λ W) : (J.prym Λ).map J.expand = prymDifferentials Λ W :=
  Submodule.map_comap_eq_of_le fun u hu => (J.mem_range u).2 ⟨hu.1, hΛ u hu⟩

theorem finrank_prym (hΛ : HasNoResidues Λ W) : finrank ℂ (J.prym Λ) = finrank ℂ (prymDifferentials Λ W) := by
  rw [← J.map_prym hΛ]
  exact (Submodule.equivMapOfInjective _ J.injective _).finrank_eq

theorem harmonic_project (ha : IsProjector Λ a) (α : cocycles W Δ) :
    J.harmonic ⟨_, project_mem a α.2⟩ = Nat.card G • (J.prym Λ).starProjection (J.harmonic α) := by
  choose ρ hρ using J.exists_expand_eq_smul
  have adjoint (γ v w) : ⟪ρ γ v, w⟫_ℂ = ⟪v, ρ γ⁻¹ w⟫_ℂ := by
    rw [← J.hodge_eq, ← J.hodge_eq, hρ, hρ, ← hodge_smul γ⁻¹, inv_smul_smul]
  have hdeck (γ : G) : J.harmonic ⟨_, comp_deck_mem α.2 γ⟩ = ρ γ (J.harmonic α) := ext_inner_right ℂ fun v => by
    rw [adjoint, ← J.period_eq, ← J.period_eq, hρ, ← period_smul γ α.1, smul_inv_smul]
  have hsum (v) : J.expand (∑ γ, a γ • ρ γ v) = groupSum a (J.expand v) := by
    simp only [map_sum, map_zsmul, hρ, groupSum_apply]
  have : (⟨_, project_mem a α.2⟩ : cocycles W Δ) = ∑ γ, a γ • ⟨_, comp_deck_mem α.2 γ⟩ :=
    Subtype.ext (by rw [AddSubgroup.val_finsetSum]; rfl)
  rw [this, map_sum, ← map_nsmul]
  simp only [map_zsmul, hdeck]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_).symm
  · rw [prym, Submodule.mem_comap, hsum]
    exact groupSum_mem ha ((J.mem_range _).1 ⟨_, rfl⟩).1
  have h : ∑ γ, a γ • ρ γ w = (Nat.card G : ℂ) • w := J.injective (by rw [hsum, groupSum_eq ha hw, map_smul])
  rw [← Equiv.sum_comp (Equiv.inv G)] at h
  have := congrArg (⟪J.harmonic α, ·⟫_ℂ) h
  simp only [inner_sum, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right, Equiv.inv_apply, ha.inv] at this
  simp only [inner_sub_left, sum_inner, ← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, inner_smul_left,
    adjoint, map_intCast, map_natCast, this, sub_self]

end Jacobian

theorem exists_cup_eq (hW : W.IsStable g Δ) {α β : Point W Δ → ℂ × ℂ} (hα : α ∈ cocycles W Δ)
    (hβ : β ∈ cocycles W Δ) : ∃ m : ℤ, cup α β = m := by
  obtain ⟨J⟩ := nonempty_jacobian hW
  obtain ⟨m, hm⟩ := (J.principal.2 _).1 ⟨⟨α, hα⟩, rfl⟩ _ ⟨⟨β, hβ⟩, rfl⟩
  exact ⟨m, (J.cup_eq ⟨α, hα⟩ ⟨β, hβ⟩).trans (congrArg Complex.ofReal hm)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} {α : ι ⊕ ι → Point W Δ → ℂ × ℂ}

structure IsSymplectic (a : G → ℤ) (c : ℕ) (α : ι ⊕ ι → Point W Δ → ℂ × ℂ) : Prop where
  pos : 0 < c
  exists_project : ∀ l, ∃ β ∈ cocycles W Δ, α l = project a β
  cup_eq : ∀ l m, cup (α l) (α m) = c * (Matrix.J ι ℤ l m : ℂ)

omit [Fintype ι] in
theorem IsSymplectic.mem (h : IsSymplectic a c α) (l : ι ⊕ ι) : α l ∈ cocycles W Δ := by
  obtain ⟨β, hβ, e⟩ := h.exists_project l
  exact e ▸ project_mem a hβ

theorem exists_isSymplectic (hW : W.IsStable g Δ) (ha : IsProjector Λ a) (hΛ : HasNoResidues Λ W) :
    ∃ (h : ℕ) (α : Fin h ⊕ Fin h → Point W Δ → ℂ × ℂ), IsSymplectic a (Nat.card G ^ 3) α ∧
      finrank ℂ (prymDifferentials Λ W) ≤ h := by
  obtain ⟨J⟩ := nonempty_jacobian hW
  obtain ⟨h, τ, e, he, hK, hL⟩ := exists_isPolarised_of_starProjection (K := J.prym Λ) J.principal
    (Nat.card_pos (α := G)) (by rintro _ ⟨α, rfl⟩; exact ⟨_, J.harmonic_project ha α⟩)
  choose β hβ using hL
  have key (y) : J.harmonic ⟨_, project_mem a (β y).2⟩ = (Nat.card G : ℂ) • e (periodVector τ y) := by
    rw [J.harmonic_project ha, hβ, Submodule.starProjection_eq_self_iff.2 (hK.le ⟨_, rfl⟩), Nat.cast_smul_eq_nsmul]
  refine ⟨h, fun l => project a (β (Pi.single l 1)).1,
    ⟨pow_pos Nat.card_pos 3, fun l => ⟨_, (β _).2, rfl⟩, fun l m => ?_⟩, ?_⟩
  · have : pairing (Pi.single m 1) (Pi.single l 1) = Matrix.J (Fin h) ℤ l m := by
      rcases l with l | l <;> rcases m with m | m <;> simp [pairing, Pi.single_apply, Matrix.J, Matrix.one_apply]
    rw [J.cup_eq ⟨_, project_mem a (β _).2⟩ ⟨_, project_mem a (β _).2⟩, key, key, inner_smul_left, inner_smul_right,
      he.inner_eq]
    simp [im_riemannForm_periodVector he.mem, this]
    ring
  · rw [← J.finrank_prym hΛ, ← hK]
    simpa using e.finrank_range_le

variable (Λ) in
structure HasPeriods (c : ℕ) (α : ι ⊕ ι → Point W Δ → ℂ × ℂ) (v : ι → Series G n ℂ) (τ : Matrix ι ι ℂ) : Prop where
  mem : τ ∈ upperHalfSpace ι
  span_eq : .span ℂ (Set.range v) = prymDifferentials Λ W
  hodge_eq : ∀ i j, hodge W Δ (v j) (v i) = c * ((τ i j).im : ℂ)
  period_eq : ∀ β ∈ cocycles W Δ, ∀ w : ι → ℂ,
    period β (∑ i, w i • v i) = ∑ i, w i * (∑ j, τ i j * cup β (α (.inl j)) - cup β (α (.inr i)))

theorem IsSymplectic.exists_hasPeriods (h : IsSymplectic a c α) (hW : W.IsStable g Δ) (ha : IsProjector Λ a)
    (hΛ : HasNoResidues Λ W) (hd : finrank ℂ (prymDifferentials Λ W) ≤ Fintype.card ι) :
    ∃ v τ, HasPeriods Λ c α v τ := by
  obtain ⟨J⟩ := nonempty_jacobian hW
  let b (l) := J.harmonic ⟨α l, h.mem l⟩
  have hb (l m) : (⟪b l, b m⟫_ℂ).im = c * (Matrix.J ι ℤ l m : ℝ) :=
    Complex.ofReal_injective (by rw [← J.cup_eq, h.cup_eq]; simp)
  have hK (l) : b l ∈ J.prym Λ := by
    obtain ⟨β, hβ, e⟩ := h.exists_project l
    simp only [b, e]
    rw [J.harmonic_project ha ⟨β, hβ⟩]
    exact nsmul_mem (Submodule.starProjection_apply_mem _ _) _
  let B : (ι ⊕ ι → ℤ) →+ J.V := .mk' (fun y => ∑ l, (y l : ℂ) • b l) fun y z => by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
  have hB (y) : B y = ∑ l, (y l : ℂ) • b l := rfl
  obtain ⟨τ, e, he, hr, hy⟩ := exists_isPolarised (K := J.prym Λ) h.pos B (fun y z => by
    simp only [AbcNumberFields.Torelli.sy, hB, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_intCast,
      Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, hb]
    simp [pairing, Matrix.J, Matrix.one_apply, Finset.mul_sum, sub_eq_add_neg, mul_add, Finset.sum_add_distrib,
      mul_comm, mul_left_comm, mul_assoc, add_comm])
    (fun y => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hK l)) (J.finrank_prym hΛ ▸ hd)
  have hl (l) : e (periodVector τ (Pi.single l 1)) = b l := by
    rw [hy, hB, Finset.sum_eq_single l] <;> simp +contextual
  have hz (z : ι → ℂ) : e z = ∑ j, z j • b (.inl j) := by
    rw [e.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hl]
    congr 2 with i
    simp [periodVector, Pi.single_apply, Matrix.mulVec, eq_comm]
  have hinr (i) : b (.inr i) = e (-τ i) := by
    rw [← hl]
    congr 1 with j
    simp [periodVector, Pi.single_apply, Matrix.mulVec, dotProduct, he.mem.1.apply i j]
  refine ⟨fun i => J.expand (e (imPart τ i)), τ.map fun t => -conj t, ⟨he.mem.1.map _, ?_⟩, ?_, fun i j => ?_,
    fun β hβ w => ?_⟩
  · simpa [Function.comp_def] using he.mem.2
  · have : Submodule.span ℂ (Set.range fun i => imPart τ i) = ⊤ :=
      (Matrix.linearIndependent_rows_of_isUnit
        (he.mem.2.isUnit.map Complex.ofRealHom.mapMatrix)).span_eq_top_of_card_eq_finrank' (by simp)
    rw [← J.map_prym hΛ, ← hr, ← Submodule.map_top, ← this, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  · rw [J.hodge_eq, (isPolarised_iff_gram he.mem).1 he]
    simp [he.mem.1.apply i j]
  have hc (l) : cup β (α l) = (⟪J.harmonic ⟨β, hβ⟩, b l⟫_ℂ).im := J.cup_eq ⟨β, hβ⟩ ⟨_, h.mem l⟩
  simp only [← J.expand.map_smul]
  rw [← map_sum, J.period_eq ⟨β, hβ⟩, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]
  congr 1
  simp only [hc, hinr, hz, inner_sum, inner_smul_right, Complex.im_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;> simp [imPart]

namespace HasPeriods
variable {v : ι → Series G n ℂ} {τ : Matrix ι ι ℂ} (hv : HasPeriods Λ c α v τ) (h : IsSymplectic a c α)
include hv h

theorem period_inl (w : ι → ℂ) (i : ι) : period (α (.inl i)) (∑ i, w i • v i) / c = w i := by
  simp [hv.period_eq _ (h.mem _), h.cup_eq, Matrix.J, Matrix.one_apply, h.pos.ne']

theorem period_inr (w : ι → ℂ) (j : ι) : period (α (.inr j)) (∑ i, w i • v i) / c = ∑ i, w i * τ i j := by
  simp [hv.period_eq _ (h.mem _), h.cup_eq, Matrix.J, Matrix.one_apply, h.pos.ne', Finset.sum_div, mul_div_assoc]

theorem sum_period_smul {u : Series G n ℂ} (hu : u ∈ prymDifferentials Λ W) :
    ∑ i, (period (α (.inl i)) u / c) • v i = u := by
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hv.span_eq.ge hu)
  simp only [hv.period_inl h]

theorem finrank_eq : finrank ℂ (prymDifferentials Λ W) = Fintype.card ι := by
  rw [← hv.span_eq]
  refine finrank_span_eq_card (Fintype.linearIndependent_iffₛ.2 fun w w' e i => ?_)
  rw [← hv.period_inl h w, e, hv.period_inl h]

open Rigidity in
theorem exists_isPrymBasis (hW : W.IsStable g Δ) (hΔ : Δ.Separable) {C : GaloisCurve ℂ g G} (j : C.Presentation W) :
    ∃ (x : C.F) (u : ι → C.F), j.expand x = coord ∧ (∀ i, j.expand (u i) = v i) ∧ IsPrymBasis Λ c x u τ := by
  let i₀ : G × Fin n := (1, ⟨0, hW.pos⟩)
  have := (sheet (A := ℂ) i₀).domain_nontrivial
  have hj : Function.Injective j.expand := j.expand.toRingHom.injective
  obtain ⟨x, hx⟩ : ∃ x, j.expand x = coord := j.range_eq.ge ⟨1, monic_one, by simpa using W.coord_mem⟩
  have hprym (f : C.F) : j.expand f ∈ prymPart Λ ℂ (Series G n ℂ) ↔ f ∈ prymPart Λ ℂ C.F := by
    simp only [mem_prymPart, ← j.expand_smul, ← map_sum, map_eq_zero_iff _ hj]
  have hP : prymDifferentials Λ W =
      (sections (canonicalDivisor ℂ x) ⊓ prymPart Λ ℂ C.F).map j.expand.toLinearMap := by
    rw [prymDifferentials, Cover.IsSmooth.differentials_eq ⟨Δ, hW, hΔ⟩ j hx le_rfl, one_smul,
      Submodule.map_inf_eq_map_inf_comap]
    congr 2
    exact Submodule.ext hprym
  have (i : ι) : ∃ f ∈ sections (canonicalDivisor ℂ x) ⊓ prymPart Λ ℂ C.F, j.expand f = v i :=
    (hv.span_eq.trans hP).le (Submodule.subset_span ⟨i, rfl⟩)
  choose u hu e using this
  refine ⟨x, u, hx, e, ⟨hv.mem, ?_, fun i => (hu i).1, ?_, fun i l => ?_⟩, fun γ => hj ?_, ?_⟩
  · intro hx'
    refine (isUnit_poly (G := G) (n := n) (minpoly.monic hx'.isIntegral)).ne_zero ?_
    rw [poly, ← hx, aeval_algHom_apply, minpoly.aeval, map_zero]
  · refine exists_isAbelMap j hW hx (fun i => (hu i).1) τ fun β hβ => ?_
    choose m hm using fun l => exists_cup_eq hW hβ (h.mem l)
    refine ⟨fun l => -m l.swap, funext fun i => ?_⟩
    have := hv.period_eq β hβ (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hm] at this
    simp [e, this, periodVector, Matrix.mulVec, dotProduct, neg_add_eq_sub]
  · rw [← hodge_expand j hW hx (hu i).1 (hu l).1, e, e, hv.hodge_eq]
  · rw [j.expand_smul, hx, smul_coord]
  · refine Submodule.map_injective_of_injective (f := j.expand.toLinearMap) hj ?_
    rw [← hP, ← hv.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext e

end HasPeriods
end MainClauses.AnabelianReciprocity.Forms.Prym.Families
