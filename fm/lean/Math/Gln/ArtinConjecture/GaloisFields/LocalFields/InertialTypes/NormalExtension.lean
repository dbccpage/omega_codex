import Gln.ArtinConjecture.GaloisFields.LocalFields.InertialTypes.WeilGroupLift
set_option autoImplicit false
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.galExt
open LocalCorrespondence

theorem main (x y₀ : LF) (j₀ : Ext x y₀) (L : IntermediateField x.K x.Kb) (hL : FiniteDimensional x.K L) :
    ∃ (y : LF) (j : Ext x y) (i : Ext y₀ y), ArtinGalois.DeepPlaceCyclicExtension.Compat j₀ i j ∧ ArtinGalois.DeepPlaceCyclicExtension.NormalExt j ∧
      ∀ (w' : y.W) (w : x.W), j.Im w' w → ∀ z ∈ L, w.1.1 z = z := by
  obtain ⟨C, hC, hCimg⟩ := img_fin x y₀ j₀
  let N : IntermediateField x.K x.Kb := IntermediateField.normalClosure x.K ↥(L ⊔ C) x.Kb
  have hNf : FiniteDimensional x.K N := normalClosure.is_finiteDimensional x.K ↥(L ⊔ C) x.Kb
  have hsub : L ⊔ C ≤ N := IntermediateField.le_normalClosure _
  have hLN : L ≤ N := le_sup_left.trans hsub
  have hCN : C ≤ N := le_sup_right.trans hsub
  have hstab : ∀ (σ : x.Kb ≃ₐ[x.K] x.Kb) (m : x.Kb), m ∈ N → σ m ∈ N := fun σ m hm =>
    IntermediateField.normal_iff_forall_map_le.1 (normalClosure.normal x.K ↥(L ⊔ C) x.Kb) σ.toAlgHom
      ((IntermediateField.mem_map _).2 ⟨m, hm, rfl⟩)
  let L₀ : IntermediateField y₀.K y₀.Kb := (N.toSubfield.map j₀.b.toRingHom).toIntermediateField fun a =>
    Subfield.mem_map.2 ⟨j₀.b.symm (algebraMap y₀.K y₀.Kb a), hCN (hCimg a), j₀.b.apply_symm_apply _⟩
  have hL₀ : ∀ z, z ∈ L₀ ↔ ∃ m ∈ N, j₀.b m = z := fun z => Subfield.mem_map
  let B := Module.finBasis x.K N
  let S : Set y₀.Kb := Set.range fun i => j₀.b (B i : x.Kb)
  have hSf : Finite S := Set.finite_range _ |>.to_subtype
  have hA : FiniteDimensional y₀.K (IntermediateField.adjoin y₀.K S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have hle : ∀ m ∈ N, j₀.b m ∈ IntermediateField.adjoin y₀.K S := by
    intro m hm
    have hr : m = ∑ i, (B.repr ⟨m, hm⟩ i) • (B i : x.Kb) := by
      have := congrArg N.val (B.sum_repr ⟨m, hm⟩)
      rw [map_sum] at this
      exact this.symm
    rw [hr, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, j₀.comm]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have hL₀f : FiniteDimensional y₀.K L₀ := by
    let f : L₀ →ₗ[y₀.K] IntermediateField.adjoin y₀.K S :=
      { toFun := fun z => ⟨z, by obtain ⟨m, hm, hz⟩ := (hL₀ z).1 z.2; rw [← hz]; exact hle m hm⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective f fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  obtain ⟨y, i, hy⟩ := LocalCorrespondence.Fin0.all.2 y₀ L₀ hL₀f
  let j : Ext x y := ⟨i.f.comp j₀.f, i.cont.comp j₀.cont, j₀.b.trans i.b, fun a => by
    show i.b (j₀.b _) = _
    rw [j₀.comm, i.comm]
    rfl⟩
  have hin : ∀ z ∈ N, ∃ a : y.K, j.b z = algebraMap y.K y.Kb a := fun z hz =>
    (hy _).1 ((hL₀ _).2 ⟨z, hz, rfl⟩)
  have hout : ∀ (z : x.Kb) (a : y.K), j.b z = algebraMap y.K y.Kb a → z ∈ N := by
    intro z a hz
    obtain ⟨m, hm, hmz⟩ := (hL₀ _).1 ((hy _).2 ⟨a, hz⟩)
    rw [← j₀.b.injective hmz]
    exact hm
  have hfix : ∀ (w' : y.W) (w : x.W), j.Im w' w → ∀ z ∈ N, w.1.1 z = z := by
    intro w' w hw z hz
    obtain ⟨a, ha⟩ := hin z hz
    have h1 := hw z
    rw [ha, AlgEquiv.commutes, ← ha] at h1
    exact j.b.injective h1
  refine ⟨y, j, i, ?_, ?_, fun w' w hw z hz => hfix w' w hw z (hLN hz)⟩
  · intro w'' w' w h1 h2 z
    show i.b (j₀.b (w.1.1 z)) = w''.1.1 (i.b (j₀.b z))
    rw [h2 z, h1]
  · intro w' w g hw
    let τ : x.Kb ≃ₐ[x.K] x.Kb := (g * w * g⁻¹ : x.W).1.1
    have hτ : ∀ z, τ z = g.1.1 (w.1.1 (g.1.1.symm z)) := fun z => by
      simp only [τ, Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv, AlgEquiv.mul_apply,
        AlgEquiv.aut_inv]
    have hτN : ∀ z ∈ N, τ z = z := fun z hz => by
      rw [hτ, hfix w' w hw _ (hstab g.1.1.symm z hz), AlgEquiv.apply_symm_apply]
    let σ : y.Kb ≃ₐ[y.K] y.Kb := AlgEquiv.ofRingEquiv (f := j.b.symm.trans (τ.toRingEquiv.trans j.b)) fun a => by
      show j.b (τ (j.b.symm (algebraMap y.K y.Kb a))) = algebraMap y.K y.Kb a
      rw [hτN _ (hout _ a (j.b.apply_symm_apply _)), RingEquiv.apply_symm_apply]
    have hσ : ∀ z, σ (j.b z) = j.b (τ z) := fun z => by
      show j.b (τ (j.b.symm (j.b z))) = _
      rw [RingEquiv.symm_apply_apply]
    have hw' : ∀ z, w'.1.1 (j.b z) = j.b (w.1.1 z) := fun z => (hw z).symm
    have hB : w'.1.1 = 1 → σ = 1 := by
      intro h1
      have hw1 : ∀ z, w.1.1 z = z := fun z => j.b.injective (by rw [← hw', h1]; rfl)
      ext z
      show j.b (τ (j.b.symm z)) = z
      rw [hτ, hw1, AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    have hR : ∀ (ζ : y.Kb) (m : ℕ), 0 < m → ζ ^ y.q ^ m = ζ → σ ζ = w'.1.1 ζ := by
      intro ζ m hm hζ
      obtain ⟨ξ, rfl⟩ := j.b.surjective ζ
      rw [hσ, hw']
      congr 1
      have hξ : ξ ^ y.q ^ m = ξ := j.b.injective (by rw [map_pow, hζ])
      rw [hτ]
      by_cases h0 : ξ = 0
      · simp [h0]
      · have hq : 1 < y.q := NumberField.HeightOneSpectrum.one_lt_absNorm y.v
        have hQ : 1 < y.q ^ m := Nat.one_lt_pow hm.ne' hq
        have h1 : ξ ^ (y.q ^ m - 1) = 1 := by
          have : ξ ^ (y.q ^ m - 1) * ξ = 1 * ξ := by
            rw [← pow_succ, Nat.sub_add_cancel hQ.le, hξ, one_mul]
          exact mul_right_cancel₀ h0 this
        exact conj_root g.1.1 w.1.1 ξ _ (by omega) h1
    obtain ⟨w'', hw''⟩ := exW y w' σ hB hR
    refine ⟨w'', fun z => ?_⟩
    rw [hw'', hσ]

end ArtinGaloisProofs.galExt
