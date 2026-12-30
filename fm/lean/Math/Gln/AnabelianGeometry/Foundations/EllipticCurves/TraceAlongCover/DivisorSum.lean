import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.PlaceComap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace DivisorPointSums
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]
theorem norm_one_of_r (b : ConstantFieldWithResidueMap l Ω κ) (c : b.O) (h : b.r c ≠ 0) : ‖b.j c‖ = 1 := by
  have := b.ok.1.2.2
  obtain ⟨v, hv⟩ := (isUnit_of_map_unit b.r c (isUnit_iff_ne_zero.2 h)).exists_right_inv
  refine UnitOfReduction.norm_one_of (norm_nonneg _) (norm_nonneg _) (ReductionOfConstants.j_le c) (ReductionOfConstants.j_le v) ?_
  rw [← norm_mul, ← map_mul, show (c : Ω) * v = 1 from congrArg Subtype.val hv, map_one, norm_one]
theorem small_of_r (b : ConstantFieldWithResidueMap l Ω κ) (z : b.O) (h : b.r z = 0) : ‖b.j z‖ < 1 := by
  refine lt_of_le_of_ne (ReductionOfConstants.j_le z) fun he => ?_
  have hz0 : (z : Ω) ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at he; exact zero_ne_one he
  have hi : (z : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, he, inv_one])
  have hu : (z : b.O) * ⟨_, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz0)
  have : b.r z * b.r ⟨_, hi⟩ = 1 := by rw [← map_mul, hu, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this
theorem exists_bound_lt_one_of_fintype {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ k, f k < 1) : ∃ δ < (1 : ℝ), 0 ≤ δ ∧ ∀ k, f k ≤ δ := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, zero_lt_one, le_rfl, fun k => h.elim k⟩
  · obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨max (f k0) 0, max_lt (hf k0) zero_lt_one, le_max_right _ _, fun k => (hk0 k (Finset.mem_univ k)).trans (le_max_left _ _)⟩
section Md
variable {F : Type} [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem fin_anchor (M : GaussModel b F) (i : Fin M.n) {α : Type} (A : Set α) (hA : A.Finite) (P : α → κ → Prop)
    (hP : ∀ a e e', P a e → P a e' → e = e') :
    {W : HPlace κ (M.Fb i) | ∃ a ∈ A, ∃ e, P a e ∧ ArtinSchreierPicard.Val W (M.red i M.t) e}.Finite := by
  have hs : {W : HPlace κ (M.Fb i) | ∃ a ∈ A, ∃ e, P a e ∧ ArtinSchreierPicard.Val W (M.red i M.t) e} ⊆
      ⋃ a ∈ A, {W | ∃ e, P a e ∧ ArtinSchreierPicard.Val W (M.red i M.t) e} := fun W ⟨a, ha, h⟩ => Set.mem_biUnion ha h
  refine (hA.biUnion fun a _ => ?_).subset hs
  by_cases h : ∃ e, P a e
  · obtain ⟨e0, he0⟩ := h
    exact (ModelPlaceValues.fin_val M i e0).subset fun W ⟨e, he, hv⟩ => (hP a e e0 he he0) ▸ hv
  · exact Set.finite_empty.subset fun W ⟨e, he, _⟩ => h ⟨e, he⟩
end Md
theorem isNearValues_comap {A B : Type} [Field A] [Field B] [Algebra Ω A] [Algebra Ω B] (b : ConstantFieldWithResidueMap l Ω κ) (φ : A →ₐ[Ω] B)
    {R : HPlace Ω B} {Q : HPlace Ω A} (hQ : Q.1 = R.1.comap φ.toRingHom) {x y : A} {δ : ℝ} {a : ℂ_[l]} {p : Pt a}
    (h : IsNearValues b R (φ x) (φ y) δ p) : IsNearValues b Q x y δ p := by
  obtain ⟨c1, c2, x', y', v1, v2, co, d1, d2⟩ := h
  exact ⟨c1, c2, x', y', (ModelPlaceValues.val_comap φ hQ).1 v1, (ModelPlaceValues.val_comap φ hQ).1 v2, co, d1, d2⟩
theorem transc {F F'' : Type} [Field F] [Field F''] [Algebra Ω F] [Algebra Ω F''] (q₀ : F →ₐ[Ω] F'') {t : F}
    (ht : Transcendental Ω t) : Transcendental Ω (q₀ t) := by
  rintro ⟨p, hp0, hp⟩
  apply ht
  refine ⟨p, hp0, ?_⟩
  have e : q₀ (Polynomial.aeval t p) = 0 := by rw [← Polynomial.aeval_algHom_apply]; exact hp
  exact (map_eq_zero_iff q₀ q₀.toRingHom.injective).1 e
theorem sum_fam {G : Type} [AddCommGroup G] {d L : ℕ} (v : Fin d → G) (C : G) :
    ∑ s ∈ (Finset.univ : Finset ((Fin d × Fin L) ⊕ Unit)), Sum.elim (fun kr : Fin d × Fin L => v kr.1) (fun _ : Unit => C) s =
      L • (∑ k, v k) + C := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.smul_sum]
theorem sum_divisor_eq_sum_points {F' : Type} [Field F'] [Algebra Ω F'] {G : Type} [AddCommGroup G] {d : ℕ} (Q' : Fin d → HPlace Ω F')
    (hQ' : Function.Injective Q') (p : HPlace Ω F' → G) (E : HDiv Ω F')
    (hE : ∀ Q, E Q = ((Finset.univ.filter fun k => Q' k = Q).card : ℤ)) :
    (E.sum fun Q n => n • p Q) = ∑ k, p (Q' k) := by
  have hEs : E = ∑ k, Finsupp.single (Q' k) (1 : ℤ) := by
    ext Q
    rw [hE Q, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_boole]
  rw [hEs, ← Finsupp.sum_finset_sum_index (h := fun Q (n : ℤ) => n • p Q) (fun a => zero_smul ℤ (p a)) (fun a b1 b2 => add_smul b1 b2 (p a))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.sum_single_index (zero_smul ℤ (p (Q' k))), one_smul]
end DivisorPointSums
end PadicSections.G.LocalCurveModels
