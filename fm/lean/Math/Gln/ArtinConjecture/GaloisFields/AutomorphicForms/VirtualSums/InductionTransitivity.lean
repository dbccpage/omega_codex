import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisClosureInductionLayers
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.FieldTowers
open DworkFamily.St (Fld AbsGaloisRat Qb)

theorem exists_galois (E : Fld) [NumberField E] :
    ∃ (L : Fld) (_ : NumberField L), E ≤ L ∧ CharactersWithLocalConditions.GalOver ⊥ L := by
  haveI hn : Normal ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.normal ℚ E Qb
  refine ⟨IntermediateField.normalClosure ℚ E Qb,
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance },
    IntermediateField.le_normalClosure E, bot_le, fun g _ h hh => ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hmem : g⁻¹ x ∈ IntermediateField.normalClosure ℚ E Qb :=
    IntermediateField.normal_iff_forall_map_le.1 hn (g⁻¹ : AbsGaloisRat).toAlgHom ⟨x, hx, rfl⟩
  have hfix : h (g⁻¹ x) = g⁻¹ x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ hmem
  show g (h (g⁻¹ x)) = x
  rw [hfix]
  exact g.apply_symm_apply x

theorem galOver_of {E L : Fld} (hEL : E ≤ L) (hG : CharactersWithLocalConditions.GalOver ⊥ L) : CharactersWithLocalConditions.GalOver E L :=
  ⟨hEL, fun g _ h hh => hG.2 g ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q) h hh⟩

theorem layer_of {E L M : Fld} [NumberField L] (hG : CharactersWithLocalConditions.GalOver ⊥ L) (hM : ALayer E L M) : ArtinGalois.Aut.Layer M := by
  obtain ⟨-, hML, m, hm⟩ := hM
  haveI hb : NumberField (⊥ : Fld) :=
    { to_charZero := inferInstance
      to_finiteDimensional := (IntermediateField.botEquiv ℚ Qb).symm.toLinearEquiv.finiteDimensional }
  refine ⟨⊥, L, hb, IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv, bot_le, ?_, hG⟩
  haveI hN : ((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal M)).Normal := ⟨fun a ha g =>
    hG.2 g.1 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact g.1.commutes q) a.1 ha⟩
  have hnil : Group.IsNilpotent (CharactersWithLocalConditions.Gal M ⧸ (CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal M)) := by
    refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨m, ?_⟩
    rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective ((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal M))),
      ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    intro x hx
    refine Subgroup.mem_subgroupOf.2 (hm ?_)
    exact (Subgroup.top_subtype_lowerCentralSeries (CharactersWithLocalConditions.Gal M) m).le (Subgroup.mem_map_of_mem _ hx)
  exact ⟨hML, inferInstance, hN, inferInstance⟩

section ind
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

theorem deg_mul_tower (w : RamanujanSelberg.Pl M) :
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 F) := by
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact (Ideal.inertiaDeg_tower (R := 𝓞 F) (w.under (𝓞 K)).asIdeal w.asIdeal).symm

theorem ind_ind (b : Dat M) : ind F (ind K b) = ind F b := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v)]
  have hmap : ∀ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset, w.under (𝓞 K) ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    exact (HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal)).trans hw
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Set.Finite.mem_toFinset] at hu
  have he : (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u).toFinset =
      (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset.filter (fun w => w.under (𝓞 K) = u) := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨(HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal)).symm.trans (h ▸ hu), h⟩,
      fun h => h.2⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u), he]
  split_ifs with hd
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
    rw [← deg_mul_tower (F := F) (K := K) w]
    obtain ⟨c, rfl⟩ := hd
    have hp := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) (w.under (𝓞 K))
    simp only [Nat.mul_div_cancel_left _ hp, Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_mul_left _ _ hp]
    split_ifs
    · rw [Nat.cast_mul, mul_assoc]
    · rw [mul_zero]
  · refine (Finset.sum_eq_zero fun w hw => ?_).symm
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
    rw [if_neg fun h => hd ((Dvd.intro _ (deg_mul_tower (F := F) (K := K) w)).trans h)]

theorem ind_sum {r : ℕ} (z : Fin r → ℂ) (b : Fin r → Dat K) :
    ind F (fun w m => ∑ i, z i * b i w m) = fun v m => ∑ i, z i * ind F (b i) v m := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · simp

end ind
end ArtinGaloisProofs.GaloisClosureInductionLayers
