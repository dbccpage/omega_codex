import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.EigenspaceNonzero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.SphericalLocalVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.GlobalToLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CochainParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RegularWeightCohomologyOccurrence
open ArtinGalois.ZCoh

theorem fix_vec {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (hL : RamanujanSelberg.Link φ π) (w : RamanujanSelberg.Pl K) (V : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (hV : IsOpen (V : Set (GL (Fin n) (w.adicCompletion K)))) (hf : ∀ z ∈ V, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding w z) = φ g) :
    ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ z ∈ V, (π.loc w).π z y = y := by
  let St : Subgroup (GL (Fin n) (w.adicCompletion K)) :=
    { carrier := {k | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  obtain ⟨y, hy, hA⟩ := hL.1 w (Subgroup.isOpen_mono (H₂ := St) hf hV)
  refine ⟨y, hy, fun z hz => ?_⟩
  have key := hA Bool (fun b => if b then 1 else -1) (fun b => if b then z else 1) (fun x => by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, one_mul, neg_one_mul]
    rw [hf z hz x, add_neg_cancel])
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, one_smul, Module.End.one_apply, neg_smul] at key
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact key)

theorem det_dbl {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (w : RamanujanSelberg.Pl E) (j : ℕ) (hj : j ≤ N)
    (h : GL (Fin N) (w.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin N))
    (hh : h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ((UnitaryTraceFormula.tk w N j : GL (Fin N) (w.adicCompletion E)) : GL (Fin N) (w.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin N))) :
    ‖(Quotient.out h).val.det‖ = ((RamanujanSelberg.q w : ℝ) ^ j)⁻¹ := by
  obtain ⟨k, rfl⟩ := hh
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (k.1 * UnitaryTraceFormula.tk w N j)
  show ‖(Quotient.out ((k.1 * UnitaryTraceFormula.tk w N j : GL (Fin N) (w.adicCompletion E)) : GL (Fin N) (w.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin N))).val.det‖ = _
  rw [hk', Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup k.2,
    SymplecticTransfer.norm_det_integralGLSubgroup k'.2, one_mul, mul_one]
  have e : ∑ i : Fin N, (if (i : ℕ) < j then (1 : ℤ) else 0) = j := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then (1 : ℤ) else 0) N, Finset.sum_boole,
      show (Finset.range N).filter (· < j) = Finset.range j from Finset.ext fun i => by simp; omega, Finset.card_range]
  rw [UnitaryTraceFormula.tk, SymplecticTransfer.norm_det_tμ, e, _root_.zpow_neg, zpow_natCast]
  rfl

theorem esymm_scale (s : Multiset ℂ) (c : ℂ) (j : ℕ) : (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [← (Multiset.mem_powersetCard.1 ht).2]
  clear ht
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Function.comp_apply, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem shift_esymm (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) (x : ℝ) (a : Multiset ℂ) (j : ℕ) :
    ev L w j (shift L w x a) = (((((RamanujanSelberg.q w : ℝ) ^ j)⁻¹ : ℝ) : ℂ) ^ (x : ℂ)) * ev L w j a := by
  have hq : (0 : ℝ) ≤ (RamanujanSelberg.q w : ℝ) := Nat.cast_nonneg _
  have hq' : (0 : ℝ) ≤ ((RamanujanSelberg.q w) ^ j)⁻¹ := inv_nonneg.2 (pow_nonneg hq _)
  have e : (((((RamanujanSelberg.q w : ℝ) ^ j)⁻¹ : ℝ) : ℂ) ^ (x : ℂ)) = (((RamanujanSelberg.q w : ℝ) ^ (-x) : ℝ) : ℂ) ^ j := by
    rw [← Complex.ofReal_cpow hq', ← Complex.ofReal_pow]
    congr 1
    rw [Real.inv_rpow (pow_nonneg hq _), Real.rpow_neg hq, inv_pow, Real.rpow_pow_comm hq]
  unfold ArtinGalois.ZCoh.ev shift
  rw [show (fun z : ℂ => z * (((RamanujanSelberg.q w : ℝ) ^ (-x) : ℝ) : ℂ)) = (fun z => (((RamanujanSelberg.q w : ℝ) ^ (-x) : ℝ) : ℂ) * z) from funext fun z => mul_comm _ _, esymm_scale, e]
  ring

theorem tw_vec {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin N)) (w : RamanujanSelberg.Pl E) (x : ℝ) (y : (π.loc w).Y)
    (hy : y ≠ 0) : ∃ y' : ((π.twAbs (x : ℂ)).loc w).Y, y' ≠ 0 ∧
      (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), (π.loc w).π z y = y → ((π.twAbs (x : ℂ)).loc w).π z y' = y') ∧
      ∀ j ≤ N, ∀ c : ℂ, (π.loc w).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N j)) y = c • y →
        ((π.twAbs (x : ℂ)).loc w).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N j)) y' =
          ((((((RamanujanSelberg.q w : ℝ) ^ j)⁻¹ : ℝ) : ℂ) ^ (x : ℂ)) * c) • y' := by
  obtain ⟨e, -, he⟩ := ArtinGaloisProofs.t5_a2i.tw_iso π w x
  refine ⟨e y, fun h => hy (e.injective (h.trans (map_zero e).symm)), fun z hz hzy => ?_, fun j hj c hc => ?_⟩
  · rw [he, hzy, ArtinGaloisProofs.t5_a2i.nu_loc, SymplecticTransfer.norm_det_integralGLSubgroup hz, Complex.ofReal_one, Complex.one_cpow, one_smul]
  · have hf := ArtinGaloisProofs.l1a.orb_fin w (UnitaryTraceFormula.tk w N j) (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero w j)
    unfold ArithmeticGroupCohomology.dbl at hc ⊢
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply] at hc ⊢
    simp only [Representation.asAlgebraHom_single, one_smul, MonoidHom.id_apply] at hc ⊢
    rw [← smul_smul, ← map_smul e, ← hc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [he, ArtinGaloisProofs.t5_a2i.nu_loc, det_dbl w j hj h (hf.mem_toFinset.1 hh)]

end ArtinGaloisProofs.RegularWeightCohomologyOccurrence
