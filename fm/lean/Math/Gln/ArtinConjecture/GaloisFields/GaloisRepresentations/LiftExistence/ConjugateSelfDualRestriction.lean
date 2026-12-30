import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
open scoped Matrix Classical
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift Polynomial

noncomputable section
namespace ArtinGaloisProofs.B3pre1

variable {p : ℕ} [Fact p.Prime]

theorem isRep_mono {K K' : Fld} {n : ℕ} {r : Rep p n} (h : IsRep K r) (hle : Gal K' ≤ Gal K) : IsRep K' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono fun x hx => hle hx⟩

theorem irr_mono {A : Type} [Field A] {m : ℕ} {H H' : Subgroup AbsGaloisRat} {r : AutomorphyLiftingStatement.Rep m A} (h : AutomorphyLiftingStatement.Irr H r)
    (hle : H ≤ H') : AutomorphyLiftingStatement.Irr H' r :=
  fun V hV => h V fun g hg v hv => hV g (hle hg) v hv

theorem iso_mono {A : Type} [CommRing A] {m : ℕ} {H H' : Subgroup AbsGaloisRat} {r r' : AutomorphyLiftingStatement.Rep m A}
    (h : AutomorphyLiftingStatement.Iso H r r') (hle : H' ≤ H) : AutomorphyLiftingStatement.Iso H' r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (hle hg)⟩

theorem all_of_span {N : ℕ} {K : Type} [Field K] (S : Set (Matrix (Fin N) (Fin N) K))
    (hS : Submodule.span K S = ⊤) (V : Submodule K (Fin N → K)) (hV : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let T : Submodule K (Matrix (Fin N) (Fin N) K) :=
    { carrier := {M | ∀ v ∈ V, M *ᵥ v ∈ V}
      add_mem' := fun {a b} ha hb v hv => by rw [Matrix.add_mulVec]; exact V.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by rw [Matrix.zero_mulVec]; exact V.zero_mem
      smul_mem' := fun c M hM v hv => by rw [Matrix.smul_mulVec]; exact V.smul_mem c (hM v hv) }
  have hT : ∀ M, M ∈ T := fun M => by
    have : Submodule.span K S ≤ T := Submodule.span_le.2 hV
    exact this (hS ▸ Submodule.mem_top)
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hv0 (funext hc)
    rw [eq_top_iff]
    intro w _
    have := hT (Matrix.vecMulVec w (Pi.single i (v i)⁻¹ : Fin N → K)) v hv
    convert this using 1
    ext a
    show w a = ∑ j, w a * (Pi.single i (v i)⁻¹ : Fin N → K) j * v j
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp [hi]

theorem irr_of_absIrr {N : ℕ} {K : Fld} {r : Rep p N} (h : AbsIrr K (fun g => (r g).val)) :
    AutomorphyLiftingStatement.Irr (Gal K) r := by
  obtain ⟨g, hg, hli⟩ := h
  intro V hV
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Or.inl (Subsingleton.elim _ _)
  haveI : Nonempty (Fin (N * N)) := ⟨⟨0, Nat.mul_pos hN hN⟩⟩
  have hspan : Submodule.span (Ql p) (Set.range fun i => (r (g i)).val) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])
  exact all_of_span _ hspan V (by rintro M ⟨i, rfl⟩ v hv; exact hV _ (hg i) v hv)

theorem gal_adjoin {x : Qb} {g : AbsGaloisRat} (hx : g x = x) : g ∈ Gal (IntermediateField.adjoin ℚ {x}) := by
  have hs : g ∈ MulAction.stabilizer AbsGaloisRat x := hx
  have : IntermediateField.adjoin ℚ {x} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le.2 hs) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

theorem mem_gal_quadraticExtension {δ : Qb} {F : Fld} {g : AbsGaloisRat} (hF : g ∈ Gal F) (hδ : g δ = δ) : g ∈ Gal (kF δ F) := by
  show g ∈ (F ⊔ IntermediateField.adjoin ℚ {δ}).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨hF, gal_adjoin hδ⟩

theorem inverseTranspose_map_mul {n : ℕ} {A : Type} [CommRing A] (X Y : GL (Fin n) A) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := by
  ext1
  simp [inverseTranspose₆, Matrix.transpose_mul, mul_inv_rev]

theorem inverseTranspose_inv {n : ℕ} {A : Type} [CommRing A] (X : GL (Fin n) A) : inverseTranspose₆ X⁻¹ = (inverseTranspose₆ X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inverseTranspose_map_mul, inv_mul_cancel]
  ext1
  simp [inverseTranspose₆]

theorem conjugateSelfDual_restrict {K F : Fld} {δ : Qb} {N : ℕ} {r : Rep p N} (hrep : IsRep K r) (hcsd : IsConjugateSelfDual₃ K r)
    (hKF : Gal (kF δ F) ≤ Gal K) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hc'F : c' ∈ Gal F) (hc'δ : c' δ ≠ δ)
    (hcc : c' * c' = 1) (hδ : ∃ d : ℚ, δ ^ 2 = algebraMap ℚ Qb d) : IsConjugateSelfDual₄ δ F r := by
  intro c hc hcδ
  obtain ⟨X, hX⟩ := hcsd c' hc'
  have neg : ∀ σ : AbsGaloisRat, σ δ ≠ δ → σ δ = -δ := fun σ hσ => by
    obtain ⟨d, hd⟩ := hδ
    have h2 : (σ δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hd, AlgEquiv.commutes]
    have : (σ δ - δ) * (σ δ + δ) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hσ
    · exact eq_neg_of_add_eq_zero_left h
  have hF : c' * c ∈ Gal F := mul_mem hc'F hc
  have hδh : (c' * c) δ = δ := by
    show c' (c δ) = δ
    rw [neg c hcδ, map_neg, neg c' hc'δ, neg_neg]
  have hk : c' * c ∈ Gal (kF δ F) := mem_gal_quadraticExtension hF hδh
  have inv' : c'⁻¹ = c' := inv_eq_of_mul_eq_one_right hcc
  have mulK : ∀ a ∈ Gal K, ∀ b ∈ Gal K, r (a * b) = r a * r b := hrep.1
  have one' : r 1 = 1 := by
    have := mulK 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have invr : ∀ a ∈ Gal K, r a⁻¹ = (r a)⁻¹ := fun a ha => by
    rw [eq_inv_iff_mul_eq_one, ← mulK _ (inv_mem ha) _ ha, inv_mul_cancel, one']
  refine ⟨X⁻¹ * inverseTranspose₆ (r (c' * c)), fun g hg => ?_⟩
  have hy : (c' * c) * g * (c' * c)⁻¹ ∈ Gal (kF δ F) := mul_mem (mul_mem hk hg) (inv_mem hk)
  have key : r (c' * ((c' * c) * g * (c' * c)⁻¹) * c') = X⁻¹ * inverseTranspose₆ (r ((c' * c) * g * (c' * c)⁻¹)) * X := by
    have e := hX _ (hKF hy)
    ext1
    set M := r ((c' * c) * g * (c' * c)⁻¹)
    have hMt : (M⁻¹).valᵀ * M.valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    simp only [Units.val_mul]
    calc (r (c' * ((c' * c) * g * (c' * c)⁻¹) * c')).val
        = (X⁻¹).val * ((M⁻¹).valᵀ * (M.valᵀ * X.val * (r (c' * ((c' * c) * g * (c' * c)⁻¹) * c')).val)) := by
          rw [← Matrix.mul_assoc (M⁻¹).valᵀ, ← Matrix.mul_assoc (M⁻¹).valᵀ, hMt, Matrix.one_mul,
            ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (X⁻¹).val * (inverseTranspose₆ M).val * X.val := by rw [e, ← Matrix.mul_assoc]; rfl
  have hcg : c * g * c⁻¹ = c' * ((c' * c) * g * (c' * c)⁻¹) * c' := by
    have hc0 : c = c' * (c' * c) := by rw [← mul_assoc, hcc, one_mul]
    conv_lhs => rw [hc0]
    rw [mul_inv_rev, inv']
    simp only [mul_assoc]
  have hc1 := hKF hk
  have hg1 := hKF hg
  rw [hcg, key, mulK _ (mul_mem hc1 hg1) _ (inv_mem hc1), mulK _ hc1 _ hg1, invr _ hc1, inverseTranspose_map_mul, inverseTranspose_map_mul,
    inverseTranspose_inv]
  group

end ArtinGaloisProofs.B3pre1
