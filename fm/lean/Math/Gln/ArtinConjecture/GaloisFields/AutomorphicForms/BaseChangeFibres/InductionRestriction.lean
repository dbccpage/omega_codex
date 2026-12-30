import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.GaloisConjugates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation
open DworkFamily.St (Fld)

theorem exists_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (u : RamanujanSelberg.Pl F) :
    ∃ x : RamanujanSelberg.Pl K, x.under (𝓞 F) = u := by
  by_contra h
  push Not at h
  have h1 := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) u
  rw [Finset.sum_eq_zero fun x hx => absurd (Set.Finite.mem_toFinset _ |>.1 hx) (h x)] at h1
  exact Module.finrank_pos.ne h1

theorem isGalois_rat_of_galois_over_rat {M : Fld} [NumberField M] (h : ArtinGalois.Top.GalQ M) : IsGalois ℚ M := by
  suffices h' : M.fixingSubgroup.Normal by
    convert (InfiniteGalois.normal_iff_isGalois M).1 h'
  refine ⟨fun n hn s => ?_⟩
  have h0 : s ∈ CharactersWithLocalConditions.Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact s.commutes q
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2
    (CharactersWithLocalConditions.mem_Gal.1 (h.2 s h0 n (CharactersWithLocalConditions.mem_Gal.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hn))))

variable {M : Type} [Field M] [NumberField M]

theorem residueCard_conjPlace₇ (t : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : RamanujanSelberg.q (cj t w) = RamanujanSelberg.q w := by
  have e : Nat.card (𝓞 M ⧸ (cj t w).asIdeal) = Nat.card (𝓞 M ⧸ w.asIdeal) :=
    Nat.card_congr (Ideal.quotientEquiv w.asIdeal (cj t w).asIdeal
      (MulSemiringAction.toRingEquiv (M ≃ₐ[ℚ] M) (𝓞 M) t) rfl).symm.toEquiv
  unfold RamanujanSelberg.q
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact_mod_cast e

theorem under_conjPlace₂ (t : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : (cj t w).under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  ext x
  show algebraMap (𝓞 ℚ) (𝓞 M) x ∈ t • w.asIdeal ↔ algebraMap (𝓞 ℚ) (𝓞 M) x ∈ w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [show t⁻¹ • algebraMap (𝓞 ℚ) (𝓞 M) x = algebraMap (𝓞 ℚ) (𝓞 M) x from
    RingOfIntegers.ext ((t⁻¹ : M ≃ₐ[ℚ] M).commutes (x : ℚ))]

theorem one_lt_q {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : 1 < RamanujanSelberg.q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  exact Nat.one_lt_cast.2 (show 1 < Ideal.absNorm v.asIdeal by omega)

theorem residueDegree_conjPlace₂ (t : M ≃ₐ[ℚ] M) (w : RamanujanSelberg.Pl M) : ArtinGaloisProofs.e_adj.fd ℚ (cj t w) = ArtinGaloisProofs.e_adj.fd ℚ w := by
  have h : RamanujanSelberg.q (w.under (𝓞 ℚ)) ^ ArtinGaloisProofs.e_adj.fd ℚ (cj t w) = RamanujanSelberg.q (w.under (𝓞 ℚ)) ^ ArtinGaloisProofs.e_adj.fd ℚ w := by
    rw [← ArtinGaloisProofs.e_adj.q_under (F := ℚ) w]
    conv_lhs => rw [← under_conjPlace₂ t w]
    rw [← ArtinGaloisProofs.e_adj.q_under (F := ℚ) (cj t w), residueCard_conjPlace₇]
  exact pow_right_injective₀ (zero_lt_one.trans (one_lt_q _)) (one_lt_q _).ne' h

variable [IsGalois ℚ M]

theorem exists_conjPlace_eq_of_under_eq {w w' : RamanujanSelberg.Pl M} (h : w.under (𝓞 ℚ) = w'.under (𝓞 ℚ)) : ∃ t : M ≃ₐ[ℚ] M, cj t w = w' := by
  have hu : w.asIdeal.under (𝓞 ℚ) = w'.asIdeal.under (𝓞 ℚ) := congrArg HeightOneSpectrum.asIdeal h
  have hz : w.asIdeal.under ℤ = w'.asIdeal.under ℤ := by
    rw [← Ideal.under_under (B := 𝓞 ℚ) w.asIdeal, ← Ideal.under_under (B := 𝓞 ℚ) w'.asIdeal, hu]
  obtain ⟨t, ht⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 M) (M ≃ₐ[ℚ] M) w.asIdeal w'.asIdeal hz
  exact ⟨t, HeightOneSpectrum.ext ht.symm⟩

theorem sum_conjPlace_eq_sum_placesAbove (G : RamanujanSelberg.Pl M → ℂ) (w : RamanujanSelberg.Pl M) (he : ∀ x : RamanujanSelberg.Pl M, x.under (𝓞 ℚ) = w.under (𝓞 ℚ) →
    x.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    ∑ t : M ≃ₐ[ℚ] M, G (cj t w) = (ArtinGaloisProofs.e_adj.fd ℚ w : ℂ) *
      ∑ x ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) (w.under (𝓞 ℚ))).toFinset, G x := by
  set v := w.under (𝓞 ℚ)
  set O := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset
  set c := (Finset.univ.filter fun t : M ≃ₐ[ℚ] M => cj t w = w).card
  have hO : ∀ x, x ∈ O ↔ x.under (𝓞 ℚ) = v := fun x => Set.Finite.mem_toFinset _
  have exists_place_above₆ : ∀ x ∈ O, (Finset.univ.filter fun t : M ≃ₐ[ℚ] M => cj t w = x).card = c := by
    intro x hx
    obtain ⟨s, rfl⟩ := exists_conjPlace_eq_of_under_eq ((hO x).1 hx).symm
    refine Finset.card_nbij' (fun t => s⁻¹ * t) (fun t => s * t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
      refine HeightOneSpectrum.ext ?_
      show (s⁻¹ * t) • w.asIdeal = w.asIdeal
      rw [mul_smul, show t • w.asIdeal = s • w.asIdeal from congrArg HeightOneSpectrum.asIdeal ht, inv_smul_smul]
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
      refine HeightOneSpectrum.ext ?_
      show (s * t) • w.asIdeal = s • w.asIdeal
      rw [mul_smul, show t • w.asIdeal = w.asIdeal from congrArg HeightOneSpectrum.asIdeal ht]
    · intro t _; simp
    · intro t _; simp
  have hmap : ∀ t ∈ (Finset.univ : Finset (M ≃ₐ[ℚ] M)), cj t w ∈ O := fun t _ => (hO _).2 (under_conjPlace₂ t w)
  have hsum : ∀ H : RamanujanSelberg.Pl M → ℂ, ∑ t : M ≃ₐ[ℚ] M, H (cj t w) = (c : ℂ) * ∑ x ∈ O, H x := by
    intro H
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_congr rfl (fun t ht => congrArg H (Finset.mem_filter.1 ht).2), Finset.sum_const, exists_place_above₆ x hx,
      nsmul_eq_mul]
  have hN : Fintype.card (M ≃ₐ[ℚ] M) = O.card * ArtinGaloisProofs.e_adj.fd ℚ w := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := ℚ) (K := M) v,
      Finset.sum_const_nat fun x hx => ?_]
    obtain ⟨s, rfl⟩ := exists_conjPlace_eq_of_under_eq ((hO x).1 hx).symm
    rw [he _ (under_conjPlace₂ s w), one_mul, residueDegree_conjPlace₂]
  have hw : w ∈ O := (hO w).2 rfl
  have hc : (c : ℂ) = ArtinGaloisProofs.e_adj.fd ℚ w := by
    have h1 := hsum fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul, mul_one, Nat.cast_mul] at h1
    refine (mul_left_cancel₀ (show (O.card : ℂ) ≠ 0 from Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hw)) ?_).symm
    rw [h1, mul_comm]
  rw [hsum, hc]

variable {K : Type} [Field K] [NumberField K] [Algebra K M]

theorem fd_tower (w : RamanujanSelberg.Pl M) :
    ArtinGaloisProofs.e_adj.fd ℚ w = ArtinGaloisProofs.e_adj.fd ℚ (w.under (𝓞 K)) * ArtinGaloisProofs.e_adj.fd K w := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (w.under (𝓞 K)).asIdeal w.asIdeal

theorem under_under_Q (w : RamanujanSelberg.Pl M) : (w.under (𝓞 K)).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
  HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 K) w.asIdeal)

theorem res_ind_formula (b : Dat K) :
    EqAtAlmostAllPlaces (fun w m => (Module.finrank K M : ℂ) * res M (ind ℚ b) w m)
      (fun w m => ∑ t : M ≃ₐ[ℚ] M, conjugateDatum t (res M b) w m) := by
  have h : ∀ᶠ w : RamanujanSelberg.Pl M in cofinite, ∀ x : RamanujanSelberg.Pl M, x.under (𝓞 ℚ) = w.under (𝓞 ℚ) →
      x.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ x.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    ArtinGaloisProofs.WeakTransferDataEquality.under_ae (p := fun v => ∀ x : RamanujanSelberg.Pl M, x.under (𝓞 ℚ) = v → _)
      (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ ((RamanujanSelberg.CuspFormVectorClauses.e_ae (F := ℚ) (K := M)).and (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := K) (K := M))))
  filter_upwards [h] with w hw m hm
  rw [show ∑ t : M ≃ₐ[ℚ] M, conjugateDatum t (res M b) w m = _ from
    sum_conjPlace_eq_sum_placesAbove (fun x => res M b x m) w fun x hx => (hw x hx).1]
  set f := ArtinGaloisProofs.e_adj.fd ℚ w
  set v := w.under (𝓞 ℚ)
  set O := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset
  set Obj28 := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset
  have hO : ∀ x, x ∈ O ↔ x.under (𝓞 ℚ) = v := fun x => Set.Finite.mem_toFinset _
  have hK : ∀ u, u ∈ Obj28 ↔ u.under (𝓞 ℚ) = v := fun x => Set.Finite.mem_toFinset _
  have hf : ∀ x ∈ O, ArtinGaloisProofs.e_adj.fd ℚ x = f := by
    intro x hx
    obtain ⟨s, rfl⟩ := exists_conjPlace_eq_of_under_eq ((hO x).1 hx).symm
    exact residueDegree_conjPlace₂ s w
  have hdvd : ∀ u ∈ Obj28, ArtinGaloisProofs.e_adj.fd ℚ u ∣ f := by
    intro u hu
    obtain ⟨x, rfl⟩ := exists_over (K := M) u
    have hx : x ∈ O := (hO x).2 ((under_under_Q x).symm.trans ((hK _).1 hu))
    exact ⟨_, (hf x hx).symm.trans (fd_tower x)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : RamanujanSelberg.Pl M => x.under (𝓞 K)) (t := Obj28)
    fun x hx => (hK _).2 ((under_under_Q x).trans ((hO x).1 hx))]
  have hr : res M (ind ℚ b) w m =
      ∑ u ∈ Obj28, (ArtinGaloisProofs.e_adj.fd ℚ u : ℂ) * b u (f * m / ArtinGaloisProofs.e_adj.fd ℚ u) := by
    show ind ℚ b v (f * m) = _
    rw [ArtinGaloisProofs.e_adj.ind_eq]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    exact Finset.filter_true_of_mem fun u hu => Dvd.dvd.mul_right (hdvd u hu) m
  rw [hr, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have exists_place_above₆ : (O.filter fun x => x.under (𝓞 K) = u) = (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u).toFinset := by
    ext x
    simp only [Finset.mem_filter, hO, Set.Finite.mem_toFinset]
    exact ⟨fun e => e.2, fun e => ⟨by rw [← under_under_Q (K := K) x, show x.under (𝓞 K) = u from e]; exact (hK u).1 hu, e⟩⟩
  have hval : ∀ x ∈ O.filter (fun x => x.under (𝓞 K) = u), res M b x m = b u (f * m / ArtinGaloisProofs.e_adj.fd ℚ u) := by
    intro x hx
    obtain ⟨hx', rfl⟩ := Finset.mem_filter.1 hx
    rw [← hf x hx', fd_tower (K := K) x, mul_assoc, Nat.mul_div_cancel_left _ (ArtinGaloisProofs.e_adj.fd_pos _)]
    rfl
  have hcount : Module.finrank K M * ArtinGaloisProofs.e_adj.fd ℚ u = (O.filter fun x => x.under (𝓞 K) = u).card * f := by
    conv_lhs => rw [← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := K) (K := M) u, Finset.sum_mul, ← exists_place_above₆]
    refine Finset.sum_const_nat fun x hx => ?_
    obtain ⟨hx', rfl⟩ := Finset.mem_filter.1 hx
    rw [(hw x ((hO x).1 hx')).2, one_mul, ← hf x hx', fd_tower (K := K) x, mul_comm]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Nat.cast_mul, ← Nat.cast_mul, hcount, mul_comm]

end ArtinGaloisProofs.BaseChangeFibres
