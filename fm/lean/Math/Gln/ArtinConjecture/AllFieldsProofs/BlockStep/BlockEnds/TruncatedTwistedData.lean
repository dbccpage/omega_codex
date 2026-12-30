import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TruncatedTwistedDatum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)]
theorem exists_trunc {y : Datum (n + 1) (StageRingProduct R) S} (ok : y.Ok) (nb : y.Numbered) : ∃ y' : Datum n (StageRingProduct R) S, y'.Ok ∧ y'.Numbered ∧ y'.δ = Fin.init y.δ := by
  obtain ⟨c, hc⟩ : ∃ c : Tame S → Fin n → StageRingProduct R, ∀ v i, ((y.δ (Fin.castSucc i) v.φ : StageRingProduct R) - 1) ^ n =
      ∑ k : Fin n, c v k * ((y.δ (Fin.castSucc i) v.φ : StageRingProduct R) - 1) ^ k.1 := by
    refine ⟨fun v k => -(∏ j : Fin n, (Polynomial.X - Polynomial.C ((y.δ j.castSucc v.φ : StageRingProduct R) - 1))).coeff k.1, fun v i => ?_⟩
    rcases subsingleton_or_nontrivial (StageRingProduct R) with h | h
    · exact Subsingleton.elim _ _
    set x : Fin n → StageRingProduct R := fun j => (y.δ j.castSucc v.φ : StageRingProduct R) - 1
    set P : Polynomial (StageRingProduct R) := ∏ j : Fin n, (Polynomial.X - Polynomial.C (x j))
    have hd : P.natDegree = n := by simp [P]
    have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have h0 : P.eval (x i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h0
    have hl : P.coeff n = 1 := by simpa [hd] using hm.coeff_natDegree
    rw [hl, one_mul] at h0
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h0
  refine ⟨⟨Fin.init y.δ, fun v k => y.η v k.castSucc + y.η v (.last n) * c v k, fun v => esym fun i => (Fin.init y.δ i v.φ : StageRingProduct R)⟩,
    ⟨ok.deep, ok.ring, fun i => ⟨fun k a => (ok.small i).δ k.castSucc a, fun v k => ?_⟩⟩, ⟨fun v => rfl, fun v i => ?_⟩, rfl⟩
  · have := (ok.ring i.1).isLocal
    refine IsLocalRing.nonunits_add ((ok.small i).η v k.castSucc) ?_
    exact fun h => (ok.small i).η v (.last n) (isUnit_of_mul_isUnit_left h)
  · refine (nb.τ v i.castSucc).trans (congrArg (1 + ·) ?_)
    simp only [Datum.poly, Fin.init, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, hc, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]

omit [Fact p.Prime] in
theorem nil_of_not_isUnit {A : Type} [CommRing A] (h : IsSt p A) {a : A} (ha : ¬ IsUnit a) : IsNilpotent a := by
  have := h.isLocal
  have := h.artinian
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  refine ⟨k, ?_⟩
  have hm : a ∈ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact ha
  simpa [hk] using Ideal.pow_mem_pow hm k

theorem of_sub_one_nilpotent {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] {A : Type} [CommRing A] (j : ℕ)
    (hB : IsSt p (MonoidAlgebra A (Pat.Qt G j))) (g : G) : IsNilpotent (MonoidAlgebra.of A (Pat.Qt G j) (QuotientGroup.mk g) - 1) := by
  refine nil_of_not_isUnit hB ?_
  have := hB.isLocal
  set u := MonoidAlgebra.of A (Pat.Qt G j) (QuotientGroup.mk g)
  have hu : u ^ p ^ (j + 1) = 1 := by
    have e : ((g ^ p ^ (j + 1) : G) : Pat.Qt G j) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (show g ^ p ^ (j + 1) ∈ (powMonoidHom (p ^ (j + 1))).range from ⟨g, rfl⟩)
    exact (map_pow _ _ _).symm.trans ((congrArg _ ((QuotientGroup.mk_pow _ _ _).symm.trans e)).trans (map_one _))
  let k := IsLocalRing.ResidueField (MonoidAlgebra A (Pat.Qt G j))
  have hp : (p : k) = 0 := by
    have := hB.nil.map (IsLocalRing.residue _)
    simpa using this.eq_zero
  have : CharP k p := ringChar.eq_iff.1 (CharP.ringChar_of_prime_eq_zero Fact.out hp)
  intro hun
  have h1 : (IsLocalRing.residue _ u : k) ^ p ^ (j + 1) = 1 := by rw [← map_pow, hu, map_one]
  have h2 : (IsLocalRing.residue _ u - 1 : k) ^ p ^ (j + 1) = 0 := by rw [sub_pow_char_pow, h1, one_pow, sub_self]
  have h3 := (hun.map (IsLocalRing.residue _)).ne_zero
  rw [map_sub, map_one] at h3
  exact h3 (eq_zero_of_pow_eq_zero h2)

theorem mk_artin_eq_one (a : S.H) (h : IsOfFinOrder a ∨ a ∈ S.U) : ClassGroupModTorsion.mk S (S.art a) = 1 := by
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ ?_)
  rcases h with h | h
  · exact S.art.toMonoidHom.isOfFinOrder h
  · rw [show S.art a = 1 from h]; exact one_mem _
end ArtinAllFieldsProofs.TruncatedTwistedDatum
