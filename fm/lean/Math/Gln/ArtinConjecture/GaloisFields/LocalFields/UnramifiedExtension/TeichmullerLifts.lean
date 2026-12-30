import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.unrOne

abbrev OO (y : LocalCorrespondence.LF) := y.v.adicCompletionIntegers y.F
abbrev kk (y : LocalCorrespondence.LF) := IsLocalRing.ResidueField (OO y)

variable {x y : LocalCorrespondence.LF}

theorem nle (a : y.K) : ‖a‖ ≤ 1 ↔ Valued.v a ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (a : y.K) : ‖a‖ < 1 ↔ Valued.v a < 1 := Valued.toNormedField.norm_lt_one_iff

theorem mem_valuationRing_iff_norm_le_one₃ (a : y.K) : a ∈ OO y ↔ ‖a‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, nle]

theorem nO (a : OO y) : ‖(a : y.K)‖ ≤ 1 := (mem_valuationRing_iff_norm_le_one₃ _).1 a.2

theorem res_zero (a : OO y) : IsLocalRing.residue (OO y) a = 0 ↔ ‖(a : y.K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, nlt]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, fun h => h.ne⟩

theorem isUnit_valuationRing_iff_norm_eq_one (a : OO y) : IsUnit a ↔ ‖(a : y.K)‖ = 1 := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  constructor
  · intro h
    exact le_antisymm ((nle _).2 h.le) (not_lt.1 fun h' => ((nlt _).1 h').ne h)
  · intro h
    exact le_antisymm a.2 (not_lt.1 fun h' => ((nlt _).2 h').ne h)

theorem one_lt_q (y : LocalCorrespondence.LF) : 1 < y.q := by
  show 1 < Ideal.absNorm y.v.asIdeal
  have h := SymplecticTransfer.one_lt_residueCard₇ y.v
  simp only [SymplecticTransfer.qv] at h
  exact_mod_cast h

theorem card_residueField_eq₂ (y : LocalCorrespondence.LF) : Nat.card (kk y) = y.q := AutomorphyLiftingStatement.card_res (E := y.F) y.v

instance finite_residueField_localField (y : LocalCorrespondence.LF) : Finite (kk y) :=
  Nat.finite_of_card_ne_zero (by rw [card_residueField_eq₂]; have := one_lt_q y; omega)

theorem card_residueField_eq_q (y : LocalCorrespondence.LF) [Fintype (kk y)] : Fintype.card (kk y) = y.q := by
  rw [← Nat.card_eq_fintype_card, card_residueField_eq₂]

theorem pow_q (r : kk y) : r ^ y.q = r := by
  let _ := Fintype.ofFinite (kk y)
  rw [← card_residueField_eq_q y]
  exact FiniteField.pow_card r

theorem q_zero : ((y.q : ℕ) : kk y) = 0 := by
  let _ := Fintype.ofFinite (kk y)
  rw [← card_residueField_eq_q y]
  exact FiniteField.cast_card_eq_zero (kk y)

instance hens (y : LocalCorrespondence.LF) : HenselianLocalRing (OO y) := by
  have := IsDedekindDomain.HeightOneSpectrum.isAdicComplete_adicCompletionIntegers y.F y.v
  exact HenselianLocalRing.of_isAdicComplete_maximalIdeal (OO y)

theorem teich (r : kk y) : ∃ a : OO y, a ^ y.q = a ∧ IsLocalRing.residue (OO y) a = r := by
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective r
  have hq := one_lt_q y
  have hm : (X ^ y.q - X : (OO y)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have e1 : eval a0 (X ^ y.q - X : (OO y)[X]) ∈ IsLocalRing.maximalIdeal (OO y) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [pow_q]
  have e2 : IsUnit (eval a0 (derivative (X ^ y.q - X : (OO y)[X]))) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, derivative_sub, derivative_X_pow, derivative_X]
    simp [q_zero]
  obtain ⟨a, ha, hd⟩ := HenselianLocalRing.is_henselian _ hm a0 e1 e2
  refine ⟨a, ?_, ?_⟩
  · have h := ha
    rw [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] at h
    exact h
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hd

def tO (r : kk y) : OO y := (teich r).choose
def tch (r : kk y) : y.K := (tO r : y.K)
theorem teichmullerLift_pow_card (r : kk y) : tO r ^ y.q = tO r := (teich r).choose_spec.1
theorem residue_teichmullerLift (r : kk y) : IsLocalRing.residue (OO y) (tO r) = r := (teich r).choose_spec.2
theorem teichmuller_pow_q (r : kk y) : tch r ^ y.q = tch r := by
  have h := congrArg (fun a : OO y => (a : y.K)) (teichmullerLift_pow_card r)
  simpa [tch] using h
theorem norm_teichmuller_le_one₂ (r : kk y) : ‖tch r‖ ≤ 1 := nO _

theorem injective_algebraMap_teichmuller : Function.Injective (fun r : kk y => algebraMap y.K y.Kb (tch r)) := by
  intro r s h
  have h1 : tch r = tch s := (algebraMap y.K y.Kb).injective h
  have h2 : tO r = tO s := Subtype.ext h1
  rw [← residue_teichmullerLift r, ← residue_teichmullerLift s, h2]

theorem rootsIn (z : y.Kb) (hz : z ^ y.q = z) : ∃ a : y.K, a ^ y.q = a ∧ algebraMap y.K y.Kb a = z := by
  classical
  let _ := Fintype.ofFinite (kk y)
  have hq := one_lt_q y
  have hP0 : (X ^ y.q - X : y.Kb[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (K' := y.Kb) hq
  let S : Finset y.Kb := Finset.univ.image (fun r : kk y => algebraMap y.K y.Kb (tch r))
  have hcard : S.card = y.q := by
    rw [Finset.card_image_of_injective _ injective_algebraMap_teichmuller, Finset.card_univ, card_residueField_eq_q]
  have hsub : S ⊆ (X ^ y.q - X : y.Kb[X]).roots.toFinset := by
    intro w hw
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨r, rfl⟩ := hw
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, teichmuller_pow_q, sub_self]
  have hle : (X ^ y.q - X : y.Kb[X]).roots.toFinset.card ≤ y.q :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq (K' := y.Kb) hq).le)
  have heq := Finset.eq_of_subset_of_card_le hsub (hle.trans hcard.ge)
  have hzm : z ∈ (X ^ y.q - X : y.Kb[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, hz, sub_self]
  rw [← heq] at hzm
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hzm
  obtain ⟨r, hr⟩ := hzm
  exact ⟨tch r, teichmuller_pow_q r, hr⟩

theorem lift (y1 y2 : LocalCorrespondence.LF) (τ : y1.Kb ≃+* y2.Kb)
    (h1 : ∀ a : y2.K, ∃ b : y1.K, τ.symm (algebraMap _ _ a) = algebraMap _ _ b) (hq : y1.q = y2.q) (w : y1.W) :
    ∃ w2 : y2.W, ∀ z, w2.1.1 z = τ (w.1.1 (τ.symm z)) := by
  let c : (y1.Kb ≃ₐ[y1.K] y1.Kb) →* (y2.Kb ≃ₐ[y2.K] y2.Kb) :=
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := τ.symm.trans (σ.toRingEquiv.trans τ)) fun a => by
        obtain ⟨b, hb⟩ := h1 a
        show τ (σ (τ.symm (algebraMap y2.K y2.Kb a))) = _
        rw [hb, AlgEquiv.commutes, ← hb, RingEquiv.apply_symm_apply]
      map_one' := AlgEquiv.ext fun z => τ.apply_symm_apply z
      map_mul' := fun σ ρ => AlgEquiv.ext fun z => by
        show τ (σ (ρ (τ.symm z))) = τ (σ (τ.symm (τ (ρ (τ.symm z)))))
        rw [RingEquiv.symm_apply_apply] }
  let P := c.prodMap (MonoidHom.id (Multiplicative ℤ))
  have hP : y1.W ≤ Subgroup.comap P y2.W := by
    refine (Subgroup.closure_le _).2 ?_
    rintro ⟨σ, d⟩ ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨h1, fun ζ m hm hζ => ?_⟩
    show τ (σ (τ.symm ζ)) = ζ ^ y2.q
    have hz : (τ.symm ζ) ^ y1.q ^ m = τ.symm ζ := by
      rw [← map_pow, hq, hζ]
    rw [h2 _ m hm hz, map_pow, RingEquiv.apply_symm_apply, hq]
  exact ⟨⟨P w.1, hP w.2⟩, fun z => rfl⟩

end ArtinGaloisProofs.unrOne
