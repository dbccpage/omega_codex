import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Pair

section galois
variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

instance comm_smul : SMulCommClass (M ≃ₐ[ℚ] M) (𝓞 ℚ) (𝓞 M) := ⟨fun g a b => by
  apply RingOfIntegers.ext
  show g ((algebraMap ℚ M (a : ℚ)) * (b : M)) = algebraMap ℚ M (a : ℚ) * g (b : M)
  rw [map_mul, AlgEquiv.commutes]⟩

instance invariant : Algebra.IsInvariant (𝓞 ℚ) (𝓞 M) (M ≃ₐ[ℚ] M) := ⟨fun b hb => by
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (b : M)).2
    fun g => congrArg (fun z : 𝓞 M => (z : M)) (hb g)
  have hi : IsIntegral ℤ q := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ M).injective).1 (hq ▸ b.isIntegral_coe)
  exact ⟨⟨q, hi⟩, RingOfIntegers.ext hq⟩⟩

def gpl (γ : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : RamanujanSelberg.Pl M where
  asIdeal := γ • w.asIdeal
  isPrime := inferInstance
  ne_bot := fun h => w.ne_bot (by
    have := congrArg (fun I : Ideal (𝓞 M) => γ⁻¹ • I) h
    simpa using this)

theorem ratGaloisPlace_mul (γ δ : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : gpl (γ * δ) w = gpl γ (gpl δ w) :=
  HeightOneSpectrum.ext (mul_smul _ _ _)

theorem galoisPlace_one (w : RamanujanSelberg.Pl M) : gpl 1 w = w := HeightOneSpectrum.ext (one_smul _ _)

theorem ratGaloisPlace_injective (γ : M ≃ₐ[ℚ] M) : Function.Injective (gpl γ) := fun a b h => by
  have := congrArg (gpl γ⁻¹) h
  rwa [← ratGaloisPlace_mul, ← ratGaloisPlace_mul, inv_mul_cancel, galoisPlace_one, galoisPlace_one] at this

theorem eventually_cofinite_ratGaloisPlace (γ : M ≃ₐ[ℚ] M) {p : RamanujanSelberg.Pl M → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ w in cofinite, p (gpl γ w) := (ratGaloisPlace_injective γ).tendsto_cofinite.eventually h

theorem under_ratGaloisPlace (γ : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : (gpl γ w).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
  HeightOneSpectrum.ext (Ideal.under_smul _ _ _)

theorem inertiaDeg_ratGaloisPlace (γ : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) :
    (gpl γ w).asIdeal.inertiaDeg (𝓞 ℚ) = w.asIdeal.inertiaDeg (𝓞 ℚ) :=
  Ideal.inertiaDeg_smul (𝓞 ℚ) _ γ

theorem exists_ratGaloisPlace_eq_of_under_eq {w w' : RamanujanSelberg.Pl M} (h : w'.under (𝓞 ℚ) = w.under (𝓞 ℚ)) : ∃ γ : M ≃ₐ[ℚ] M, gpl γ w = w' := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 ℚ) (𝓞 M) (M ≃ₐ[ℚ] M) w.asIdeal w'.asIdeal
    (congrArg HeightOneSpectrum.asIdeal h.symm)
  exact ⟨g, HeightOneSpectrum.ext hg.symm⟩

theorem gal_sum (w : RamanujanSelberg.Pl M) (he : ∀ w' : RamanujanSelberg.Pl M, w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) → w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (x : Dat M) (m : ℕ) : res M (ind ℚ x) w m = ∑ γ : M ≃ₐ[ℚ] M, x (gpl γ w) m := by
  set O := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) (w.under (𝓞 ℚ))).toFinset with hO
  set f := w.asIdeal.inertiaDeg (𝓞 ℚ) with hf
  have hfp : 0 < f := Ideal.inertiaDeg_pos _ _
  have hmem : ∀ {w' : RamanujanSelberg.Pl M}, w' ∈ O ↔ w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) := fun {w'} => Set.Finite.mem_toFinset _
  have hd : ∀ w' ∈ O, w'.asIdeal.inertiaDeg (𝓞 ℚ) = f := fun w' h => by
    obtain ⟨γ, rfl⟩ := exists_ratGaloisPlace_eq_of_under_eq (hmem.1 h)
    exact inertiaDeg_ratGaloisPlace γ w
  set c := fun w' => (Finset.univ.filter fun γ : M ≃ₐ[ℚ] M => gpl γ w = w').card with hc
  have hcc : ∀ w' ∈ O, c w' = c w := fun w' h => by
    obtain ⟨δ, hδ⟩ := exists_ratGaloisPlace_eq_of_under_eq (hmem.1 h)
    refine (Finset.card_equiv (Equiv.mulLeft δ) fun γ => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, ratGaloisPlace_mul]
    exact ⟨fun e => by rw [e, hδ], fun e => ratGaloisPlace_injective δ (e.trans hδ.symm)⟩
  have hmap : ∀ γ ∈ (Finset.univ : Finset (M ≃ₐ[ℚ] M)), gpl γ w ∈ O := fun γ _ => hmem.2 (under_ratGaloisPlace γ w)
  have hcf : c w = f := by
    have h1 : Fintype.card (M ≃ₐ[ℚ] M) = O.card * c w := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl hcc
    have h2 : O.card * f = Module.finrank ℚ M := by
      rw [← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (K := M) (w.under (𝓞 ℚ)), ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun w' h => by rw [he w' (hmem.1 h), one_mul]; exact (hd w' h).symm
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h1
    exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 ⟨w, hmem.2 rfl⟩) (h1.symm.trans h2.symm)
  show ind ℚ x (w.under (𝓞 ℚ)) (f * m) = _
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) (w.under (𝓞 ℚ))), ← hO,
    ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun w' h => ?_
  rw [hd w' h, if_pos (Dvd.intro m rfl), Nat.mul_div_cancel_left _ hfp,
    Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2], Finset.sum_const,
    show (Finset.univ.filter fun γ : M ≃ₐ[ℚ] M => gpl γ w = w').card = f from (hcc w' h).trans hcf, nsmul_eq_mul]

variable (M) in
theorem good_places (K : Type) [Field K] [NumberField K] [Algebra K M] :
    ∀ᶠ w : RamanujanSelberg.Pl M in cofinite, ∀ w' : RamanujanSelberg.Pl M, w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) →
      w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w'.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  ArtinGaloisProofs.WeakTransferDataEquality.under_ae (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ ((RamanujanSelberg.CuspFormVectorClauses.e_ae (F := ℚ) (K := M)).and (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := K) (K := M))))

section tower
variable {K : Type} [Field K] [NumberField K] [Algebra K M]

theorem deg_tower (w : RamanujanSelberg.Pl M) : (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 K) =
    w.asIdeal.inertiaDeg (𝓞 ℚ) :=
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  (Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (w.under (𝓞 K)).asIdeal w.asIdeal).symm

theorem under_under (w : RamanujanSelberg.Pl M) : (w.under (𝓞 K)).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
  HeightOneSpectrum.ext (Ideal.under_under _)

theorem res_ratGaloisPlace_of_fixes (γ : M ≃ₐ[ℚ] M) (hγ : ∀ a : K, γ (algebraMap K M a) = algebraMap K M a) (b : Dat K) (w : RamanujanSelberg.Pl M)
    (m : ℕ) : res M b (gpl γ w) m = res M b w m := by
  have hu : (gpl γ w).under (𝓞 K) = w.under (𝓞 K) := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
    show algebraMap (𝓞 K) (𝓞 M) a ∈ γ • w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 M) a ∈ w.asIdeal
    have e : γ⁻¹ • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
      rw [inv_smul_eq_iff]
      exact RingOfIntegers.ext (hγ a).symm
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]
  have hdeg : (gpl γ w).asIdeal.inertiaDeg (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 K) := by
    have := (deg_tower (K := K) (gpl γ w)).trans ((inertiaDeg_ratGaloisPlace γ w).trans (deg_tower (K := K) w).symm)
    rw [hu] at this
    exact Nat.eq_of_mul_eq_mul_left (Ideal.inertiaDeg_pos _ _) this
  simp [res, hu, hdeg]

theorem gal_tower (w : RamanujanSelberg.Pl M) (he : ∀ w' : RamanujanSelberg.Pl M, w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) →
      w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w'.asIdeal.ramificationIdx (𝓞 K) = 1) (c : Dat K) (m : ℕ) :
    ∑ γ : M ≃ₐ[ℚ] M, res M c (gpl γ w) m = (Module.finrank K M : ℂ) * res M (ind ℚ c) w m := by
  rw [← gal_sum w (fun w' h => (he w' h).1)]
  set l := w.under (𝓞 ℚ) with hl
  set f := w.asIdeal.inertiaDeg (𝓞 ℚ)
  show ind ℚ (res M c) l (f * m) = _ * ind ℚ c l (f * m)
  rw [ind, ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) l),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) l), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun w' : RamanujanSelberg.Pl M => w'.under (𝓞 K))
      (t := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) l).toFinset) fun w' h => ?_]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v.under (𝓞 ℚ) = l := by simpa using hv
    have hset : ((RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) l).toFinset.filter fun w' => w'.under (𝓞 K) = v) =
        (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset := by
      ext w'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨by rw [← under_under (K := K), h, hv'], h⟩⟩
    rw [hset, ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (K := M) v, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    have hv2 : w'.under (𝓞 K) = v := by simpa using hw'
    subst hv2
    have hl' : w'.under (𝓞 ℚ) = l := (under_under (K := K) w').symm.trans hv'
    obtain ⟨γ, hγ⟩ := exists_ratGaloisPlace_eq_of_under_eq hl'
    have hff : w'.asIdeal.inertiaDeg (𝓞 ℚ) = f := by rw [← hγ]; exact inertiaDeg_ratGaloisPlace γ w
    have ht := (deg_tower (K := K) w').trans hff
    have h1 : (w'.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 ℚ) ∣ f * m := Dvd.dvd.mul_right (Dvd.intro _ ht) m
    have hp : 0 < (w'.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos _ _
    rw [hff, if_pos (Dvd.intro m rfl), if_pos h1, (he w' hl').2, one_mul, ArtinGaloisProofs.e_adj.fd,
      Nat.mul_div_cancel_left _ (Ideal.inertiaDeg_pos _ _)]
    simp only [res]
    rw [← ht, mul_assoc, Nat.mul_div_cancel_left _ hp]
    push_cast
    ring
  · have h' : w'.under (𝓞 ℚ) = l := by simpa using h
    exact (Set.Finite.mem_toFinset _).2 ((under_under (K := K) w').trans h')

end tower
end galois
end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
