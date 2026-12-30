import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem sum_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (f : ι → AutomorphyLiftingStatement.Ql p) {c : ℝ} (hc : 0 < c)
    (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem eig_near_one {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p))
    (hN : ∀ i j, ‖(N - 1) i j‖ < 1) : ∀ z ∈ N.charpoly.roots, ‖z - 1‖ < 1 := by
  intro z hz
  have h0 : N.charpoly.eval z = 0 := ((mem_roots N.charpoly_monic.ne_zero).1 hz)
  rw [Matrix.eval_charpoly] at h0
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; exact hv (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j0, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) hne
  have hvi : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.2 hj0) (hi j0 (Finset.mem_univ _))
  have e1 : N.mulVec v = z • v := by
    rw [Matrix.sub_mulVec, Matrix.scalar_apply] at hmv
    ext k
    have := congrFun hmv k
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_diagonal] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (sub_eq_zero.1 this).symm
  have e2 : ((N - 1).mulVec v) i = (z - 1) * v i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, e1]
    simp [sub_mul]
  have hb : ‖((N - 1).mulVec v) i‖ < ‖v i‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine sum_lt _ _ hvi fun j _ => ?_
    rw [norm_mul]
    rcases eq_or_lt_of_le (norm_nonneg (v j)) with h | h
    · rw [← h, mul_zero]; exact hvi
    · calc ‖(N - 1) i j‖ * ‖v j‖ < 1 * ‖v j‖ := mul_lt_mul_of_pos_right (hN i j) h
        _ ≤ ‖v i‖ := by rw [one_mul]; exact hi j (Finset.mem_univ _)
  rw [e2, norm_mul] at hb
  exact (mul_lt_iff_lt_one_left hvi).1 hb

theorem jac_norm {p : ℕ} [Fact p.Prime] {E : Cf p} {x : OE E} (hx : x ∈ Ring.jacobson (OE E)) :
    ‖(x : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  have hle : ‖(x : AutomorphyLiftingStatement.Ql p)‖ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 x.2.2
  refine lt_of_le_of_ne hle fun h1 => ?_
  have hx0 : (x : AutomorphyLiftingStatement.Ql p) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hinvE : (x : AutomorphyLiftingStatement.Ql p)⁻¹ ∈ E := E.inv_mem x.2.1
  have hinvO : (x : AutomorphyLiftingStatement.Ql p)⁻¹ ∈ (Ol p) := by
    refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
    change ‖(x : AutomorphyLiftingStatement.Ql p)⁻¹‖ ≤ 1
    rw [norm_inv, h1, inv_one]
  let y : OE E := ⟨(x : AutomorphyLiftingStatement.Ql p)⁻¹, hinvE, hinvO⟩
  rw [← Ideal.jacobson_bot] at hx
  have hu := (Ideal.mem_jacobson_bot.1 hx) (-y)
  have : x * -y + 1 = 0 := by
    apply Subtype.ext
    simp [y, hx0]
  rw [this] at hu
  exact not_isUnit_zero hu

theorem r1Facts : R1Facts := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt K0 hQ hSol g hg
  set H := DworkFamily.St.Gal (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) with hH
  have hF : d9.F ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := le_sup_right.trans le_sup_left
  have hk : d2.k ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := (le_sup_right.trans le_sup_left).trans le_sup_left
  have hMt : d6.Mt ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := le_sup_right
  have hHF : ∀ x ∈ H, x ∈ DworkFamily.St.Gal S.F := fun x hx => by
    rw [hAt.F]; exact ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hF hx
  have hδk : S.δ ∈ d2.k := by
    rw [hAt.δ]
    refine (le_sup_left.trans le_sup_left : d2.E ≤ d2.k) ?_
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hchi : ∀ x ∈ H, ArtinGalois.Lift.chi S.δ x = 1 := fun x hx => by
    have : x S.δ = S.δ := ArtinGaloisProofs.PolarizedExtensionReduction.mem_gal.1 hx _ (hk hδk)
    simp [ArtinGalois.Lift.chi, this]
  have hL := hAt.l1
  have hmul : ∀ a ∈ H, ∀ b ∈ H, r₁ (a * b) = r₁ a * r₁ b := fun a ha b hb => by
    rw [hL.hom a (hHF a ha) b (hHF b hb), hchi a ha]; simp [ArtinGalois.Lift.th]
  have h1 : r₁ 1 = 1 := by
    have := hmul 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have hpow : ∀ x ∈ H, ∀ e : ℕ, r₁ (x ^ e) = r₁ x ^ e := fun x hx e => by
    induction e with
    | zero => simp [h1]
    | succ e ih => rw [pow_succ, hmul _ (H.pow_mem hx e) _ hx, ih, pow_succ]
  have hgi : g⁻¹ ∈ H := H.inv_mem hg
  refine ⟨fun e => ?_, ?_⟩
  · rw [← inv_pow]
    simp only [LocalLiftingRing.push]
    rw [hpow _ hgi e, map_pow, Units.val_pow_eq_pow_val]
  · apply eig_near_one
    intro i j
    have hred := hL.red g⁻¹ (hHF _ hgi)
    have hMt' : g⁻¹ ∈ DworkFamily.St.Gal d6.Mt := ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hMt hgi
    have hω := ((d6.hMt g⁻¹).1 hMt').2.2
    have hs : g⁻¹ S.s = S.s := by
      rw [hAt.s]
      by_contra hne
      simp [I2.ω, ArtinGalois.Data.quad] at hω; exact hne hω
    have hcs : ArtinGalois.Lift.chi S.s g⁻¹ = 1 := by simp [ArtinGalois.Lift.chi, hs]
    rw [hcs] at hred
    have hsg : ArtinGalois.Lift.sg p (OE S.E) 1 = 1 := by
      ext a b; simp [ArtinGalois.Lift.sg, Matrix.diagonal, Matrix.one_apply]
    rw [hsg] at hred
    have := jac_norm (hred i j)
    simpa [LocalLiftingRing.push, Matrix.one_apply, apply_ite, ArtinGalois.Lift.toPadicAlgClosure] using this

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
