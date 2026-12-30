import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.R.Nine
open Polynomial IsLocalRing Iwasawa

variable (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ]

def HasPoints {κ : Type} [Field κ] [Algebra Λ κ] (𝒵 : Set κ) : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (a : G →ₜ* Multiplicative ℤ_[p]) (ι : Type) [Finite ι]
    (g : ι → G), IsFreeFamily p g → ∀ α : ι → κ, (∀ i, α i ∈ 𝒵) → ∃ f : Iwasawa Λ G →ₐ[Λ] κ,
      (∀ i, a (g i) = 1 → α i * f (of Λ (g i)) = 1) ∧
      ∀ x, a x ≠ 1 → ∀ P : Λ[X], P.coeff 0 = 1 → aeval (f (of Λ x)) P ≠ 0

variable {Λ} [IsDomain Λ]

theorem exists_splits {P : Λ[X]} (hP : P.Monic) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra Λ B),
    Module.Finite Λ B ∧ FaithfulSMul Λ B ∧ (P.map (algebraMap Λ B)).Splits := by
  let L := AlgebraicClosure (FractionRing Λ)
  have hinj : Function.Injective (algebraMap Λ L) := by
    rw [IsScalarTower.algebraMap_eq Λ (FractionRing Λ) L]
    exact (algebraMap (FractionRing Λ) L).injective.comp (IsFractionRing.injective Λ _)
  refine ⟨Algebra.adjoin Λ (P.rootSet L), inferInstance, inferInstance, inferInstance,
    Algebra.finite_adjoin_of_finite_of_isIntegral (P.rootSet_finite L) fun x hx => ⟨P, hP, (mem_rootSet'.mp hx).2⟩,
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h => hinj (congrArg Subtype.val h), ?_⟩
  refine Splits.of_splits_map_of_injective (i := algebraMap _ L) Subtype.val_injective (IsAlgClosed.splits _) fun a ha => ?_
  rw [map_map, ← IsScalarTower.algebraMap_eq] at ha
  classical
  exact ⟨⟨a, Algebra.subset_adjoin (by simpa only [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] using ha)⟩, rfl⟩

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_field (hp : (p : Λ) ∈ maximalIdeal Λ) {σ : Type} [Fintype σ] (P : σ → Λ[X]) (hP : ∀ s, (P s).Monic)
    (ε : σ → Λ) (hε : ∀ s, ε s * ε s = 1) (hres : ∀ s, ∃ k : ℕ, (P s).map (residue Λ) = (X - C (residue Λ (ε s))) ^ k) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra Λ κ), IsAlgClosed κ ∧ FaithfulSMul Λ κ ∧
      HasPoints p Λ {α : κ | ∃ s β, aeval β (P s) = 0 ∧ β * algebraMap Λ κ (ε s) = α} := by
  have hm : (∏ s, P s).Monic := monic_prod_of_monic _ _ fun s _ => hP s
  obtain ⟨B, _, _, _, _, _, hB⟩ := exists_splits hm
  have := CA.isCNL_of_finite_of_isDomain (algebraMap Λ B) (RingHom.finite_algebraMap.mpr ‹_›)
  have : IsLocalHom (algebraMap Λ B) := inferInstance
  have hpB : (p : B) ∈ maximalIdeal B := by simpa using map_nonunit (algebraMap Λ B) _ hp
  have : PComplete p B := .of_mem _ hpB
  let R := Iwasawa B (Multiplicative ℤ_[p])
  have : IsDomain R := Iwasawa.instIsDomain (p := p)
  obtain ⟨κ, _, _, e, he⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (e : R →+* κ), Function.Injective e :=
    ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap _ _),
      (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)⟩
  let j : B →+* κ := e.comp (algebraMap B R)
  have hj : Function.Injective j := he.comp (FaithfulSMul.algebraMap_injective B R)
  let _ : Algebra Λ κ := (j.comp (algebraMap Λ B)).toAlgebra
  refine ⟨κ, _, inferInstance, ‹_›, (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (hj.comp (FaithfulSMul.algebraMap_injective Λ B)), ?_⟩
  intro G _ _ _ a ι _ g hg α hα
  have hb : ∀ i, ∃ b : B, j b = α i ∧ b - 1 ∈ maximalIdeal B := by
    intro i
    obtain ⟨s, β, hs, hβ⟩ := hα i
    obtain ⟨b, hb⟩ : β ∈ j.range := by
      have : β ∈ (((∏ s, P s).map (algebraMap Λ B)).map j).roots := by
        rw [mem_roots ((hm.map _).map _).ne_zero, map_map, IsRoot, eval_map]
        change aeval β _ = 0
        rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ s) hs
      rw [hB.roots_map_of_injective hj] at this
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp this
      exact ⟨b, hb⟩
    refine ⟨b * algebraMap Λ B (ε s), by rw [map_mul, hb]; exact hβ, ?_⟩
    have h1 : eval₂ (algebraMap Λ B) b (P s) = 0 := hj (by rw [hom_eval₂, hb, map_zero]; exact hs)
    have h2 := congrArg (residue B) h1
    obtain ⟨k, hk⟩ := hres s
    rw [hom_eval₂, ← ResidueField.map_comp_residue, ← eval₂_map, hk, eval₂_pow, map_zero] at h2
    rw [← (algebraMap Λ B).map_one, ← hε s, map_mul, ← sub_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← residue_eq_zero_iff, map_sub]
    simpa using eq_zero_of_pow_eq_zero h2
  choose b hb hb1 using hb
  obtain ⟨χ, hχ, -, hχb⟩ := hg.exists_char (maximalIdeal B) hpB b hb1
  let F : Iwasawa Λ G →+* R := (push B a).toRingHom.comp
    ((Iwasawa.twist (maximalIdeal B) hpB χ⁻¹ hχ.inv).toAlgHom.toRingHom.comp (mapCoeff G (algebraMap Λ B)))
  have hF : ∀ x, F (of Λ x) = algebraMap B R ((χ x)⁻¹ : Bˣ) * of B (a x) := fun x => by simp [F, R]
  have hFa : ∀ r, F (algebraMap Λ _ r) = algebraMap B R (algebraMap Λ B r) := fun r => by
    simp only [F, RingHom.comp_apply, mapCoeff_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, R]
  refine ⟨⟨e.comp F, fun r => congrArg e (hFa r)⟩, fun i hi => ?_, fun x hx Q hQ h => ?_⟩
  · change α i * e (F _) = 1
    rw [hF, hi, map_one, mul_one, ← hb, ← hχb]
    exact (map_mul j _ _).symm.trans (by simp)
  · refine isPrimitive_aeval (p := p) (A := B) (g := a x) (not_isOfFinOrder_of_isMulTorsionFree hx)
      (P := (Q.map (algebraMap Λ B)).comp (C ((χ x)⁻¹ : Bˣ).1 * X)) (fun h0 => ?_) ?_
    · simpa [hQ] using congrArg (coeff · 0) h0
    · rw [show aeval (of B (a x)) _ = 0 from he ?_]
      · simp
      rw [map_zero, ← h, aeval_comp, map_mul, aeval_C, aeval_X, ← hF, aeval_def, eval₂_map, hom_eval₂]
      rfl

end ArtinSoluble.R.Nine
