import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ChainFromRoots

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

theorem kummerIntermediateFieldChain_holds : KummerIntermediateFieldChain := by
  intro k E E' _ _ _ _ _ _ _ p l hk hp hcp hl hlp hfd hgal hab hexp
  classical
  haveI := hk
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  haveI : NeZero (l : k) := ⟨hlk⟩
  letI : CommGroup (E' ≃ₐ[E] E') := { (inferInstance : Group (E' ≃ₐ[E] E')) with mul_comm := hab }
  have hexpG : Monoid.exponent (E' ≃ₐ[E] E') ∣ l :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun g => hexp g)
  haveI : NeZero ((Monoid.exponent (E' ≃ₐ[E] E') : ℕ) : k) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    have h1 := dvd_trans h hexpG
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h1).symm⟩
  have hfix : ∀ (g : E' ≃ₐ[E] E') (c : k), g (algebraMap k E' c) = algebraMap k E' c := by
    intro g c
    rw [IsScalarTower.algebraMap_apply k E E', g.commutes]
  have hkum : ∀ φ : (E' ≃ₐ[E] E') →* kˣ, ∃ α : E'ˣ,
      ∀ g : E' ≃ₐ[E] E', g (α : E') = algebraMap k E' (φ g : k) * α := by
    intro φ
    let f : (E' ≃ₐ[E] E') → E'ˣ := fun g => Units.map (algebraMap k E').toMonoidHom (φ g)
    have hf : groupCohomology.IsMulCocycle₁ f := by
      intro g h
      apply Units.ext
      simp only [f, map_mul, Units.val_mul, Units.coe_map, AlgEquiv.smul_units_def,
        Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hfix]
      ring
    obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
    refine ⟨β, fun g => ?_⟩
    have h1 := congrArg Units.val (hβ g)
    simp only [f, AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at h1
    rw [div_eq_iff β.ne_zero] at h1
    exact h1
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hζ : IsPrimitiveRoot (algebraMap k E' ζ0) l :=
    hζ0.map_of_injective (algebraMap k E').injective
  have hζE : algebraMap k E' ζ0 ∈ (⊥ : IntermediateField E E') := by
    rw [IsScalarTower.algebraMap_apply k E E']
    exact IntermediateField.algebraMap_mem _ _
  have hch : ∀ σ : {σ : E' ≃ₐ[E] E' // σ ≠ 1}, ∃ φ : (E' ≃ₐ[E] E') →* kˣ, φ σ.1 ≠ 1 :=
    fun σ => CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (E' ≃ₐ[E] E') k σ.2
  choose φ hφ using hch
  choose α hα using fun s => hkum (φ s)
  let eS := Fintype.equivFin {σ : E' ≃ₐ[E] E' // σ ≠ 1}
  let y : Fin (Fintype.card {σ : E' ≃ₐ[E] E' // σ ≠ 1}) → E' := fun j => (α (eS.symm j) : E')
  have hy : ∀ j, y j ^ l ∈ (⊥ : IntermediateField E E') := by
    intro j
    have hmem : y j ^ l ∈ fixedField (⊤ : Subgroup (E' ≃ₐ[E] E')) := by
      rw [mem_fixedField_iff]
      intro g _
      simp only [y]
      rw [map_pow, hα, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow (φ _), hexp,
        map_one, Units.val_one, map_one, one_mul]
    rwa [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup] at hmem
  have hset : y '' {i | (i : ℕ) < Fintype.card {σ : E' ≃ₐ[E] E' // σ ≠ 1}} = Set.range y := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  have htop : adjoin E (Set.range y) = ⊤ := by
    have hfs : fixingSubgroup (adjoin E (Set.range y)) = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [Subgroup.mem_bot]
      by_contra hg1
      have hgy := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg (y (eS ⟨g, hg1⟩)) (subset_adjoin E _ ⟨_, rfl⟩)
      simp only [y, Equiv.symm_apply_apply] at hgy
      rw [hα] at hgy
      have h1 : algebraMap k E' (φ ⟨g, hg1⟩ g : k) = 1 := by
        have hne := (α ⟨g, hg1⟩).ne_zero
        field_simp at hgy
        exact hgy
      apply hφ ⟨g, hg1⟩
      apply Units.ext
      rw [Units.val_one]
      exact (algebraMap k E').injective (by rw [h1, map_one])
    rw [← IsGalois.fixedField_fixingSubgroup (adjoin E (Set.range y)), hfs, fixedField_bot]
  obtain ⟨r, K, hK0, hKr, hdeg, hst⟩ := exists_kummer_chain_of_roots hl hζ hζE y hy _ le_rfl
  rw [hset] at hKr
  refine ⟨r, K, hK0, hKr.trans htop, ?_, fun i hi => ?_⟩
  · rw [hKr, htop, hK0, relfinrank_bot_left, finrank_top'] at hdeg
    exact hdeg
  · obtain ⟨w, hwl, hwK, hKeq, hd⟩ := hst i hi
    have hle : K i ≤ K (i + 1) := by
      rw [hKeq]
      exact fun x hx => subset_adjoin E _ (Or.inl hx)
    have hζK : algebraMap k E' ζ0 ∈ K i := (bot_le : (⊥ : IntermediateField E E') ≤ K i) hζE
    have hwlK : w ^ l ∈ K i := (bot_le : (⊥ : IntermediateField E E') ≤ K i) hwl
    have hw0 : w ^ l ≠ 0 := by
      intro h
      have hw : w = 0 := pow_eq_zero_iff hl.ne_zero |>.1 h
      apply hl.one_lt.ne
      rw [← hd]
      refine (relfinrank_eq_one_iff.2 ?_).symm
      rw [hKeq, adjoin_le_iff]
      rintro x (hx | hx)
      · exact hx
      · rw [Set.mem_singleton_iff.1 hx, hw]; exact zero_mem _
    let fC : (K i)ˣ := Units.mk0 ⟨w ^ l, hwlK⟩ (fun h => hw0 (congrArg Subtype.val h))
    refine ⟨hle, ⟨w, hwK⟩, fC, ?_, adjoin_simple_eq_top_of_eq_adjoin_union (K i) (K (i + 1)) hle hwK hKeq,
      not_mem_pow_of_relfinrank_eq_prime hl (K i) (K (i + 1)) hKeq hζ hζK fC rfl hd⟩
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    rfl

end G
end PadicSections
