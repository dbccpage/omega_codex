import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.AuxiliaryCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGaloisProofs.HeckeCharacterOfForm

variable {F : Type} [Field F] [NumberField F] {χ : (RamanujanSelberg.Ad F)ˣ →* Circle}

theorem level (hχ : Continuous χ) : ∃ I : Finset (RamanujanSelberg.Pl F), ∀ y : (R F)ˣ, (∀ v ∈ I, (y : R F) v = 1) →
    χ (Units.map inR y) = 1 := by
  have hc : Continuous fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ) :=
    continuous_subtype_val.comp (hχ.comp (Continuous.units_map _ inR_cont))
  have hN : (fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) (by norm_num))
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hN
  obtain ⟨t, ht, hs⟩ := hN
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  have hB' : MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : R F) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB
  rw [nhds_pi, Filter.mem_pi] at hA hB'
  obtain ⟨I1, hI1, t1, ht1, hs1⟩ := hA
  obtain ⟨I2, hI2, t2, ht2, hs2⟩ := hB'
  refine ⟨hI1.toFinset ∪ hI2.toFinset, fun y hy => ?_⟩
  have mem : ∀ j : ℕ, (fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ)) (y ^ j) ∈ Metric.ball 1 (1 / 2) := by
    intro j
    refine hs (hAB ⟨hs1 fun v hv => ?_, hs2 fun v hv => ?_⟩)
    · have : ((y ^ j : (R F)ˣ) : R F) v = 1 := by
        rw [Units.val_pow_eq_pow_val, Pi.pow_apply, hy v (by simp [hv]), one_pow]
      show ((y ^ j : (R F)ˣ) : R F) v ∈ t1 v
      rw [this]; exact mem_of_mem_nhds (ht1 v)
    · have hyv := hy v (by simp [hv])
      have hinv : (((y ^ j)⁻¹ : (R F)ˣ) : R F) v = 1 := by
        have e := congrFun (congrArg Units.val (mul_inv_cancel (y ^ j))) v
        rw [Units.val_mul, Pi.mul_apply, Units.val_pow_eq_pow_val, Pi.pow_apply, hyv, one_pow, one_mul] at e
        exact e
      show (((y ^ j)⁻¹ : (R F)ˣ) : R F) v ∈ t2 v
      rw [hinv]; exact mem_of_mem_nhds (ht2 v)
  have h1 : ((χ (Units.map inR y) : Circle) : ℂ) = 1 := nss fun j => by
    have := mem j
    simp only [Metric.mem_ball, dist_eq_norm, map_pow, Circle.coe_pow] at this
    exact this
  exact Circle.coe_injective (by rw [h1, Circle.coe_one])

theorem all_units (hχ : Continuous χ)
    (hloc : ∀ (v : RamanujanSelberg.Pl F) (k : (v.adicCompletionIntegers F)ˣ), χ (uF v (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k)) = 1)
    (y : (R F)ˣ) : χ (Units.map inR y) = 1 := by
  obtain ⟨I, hI⟩ := level hχ
  let k : ∀ v : RamanujanSelberg.Pl F, (v.adicCompletionIntegers F)ˣ := fun v => Units.map (Pi.evalMonoidHom _ v) y
  let z : (R F)ˣ := ∏ v ∈ I, one_at v (k v)
  have hz : ∀ v ∈ I, (z : R F) v = (y : R F) v := fun v hv => by
    simp only [z, Units.coe_prod, Finset.prod_apply]
    rw [Finset.prod_eq_single v]
    · simp [one_at, k]
    · intro b _ hb; simp [one_at, Pi.mulSingle_eq_of_ne' hb]
    · intro h; exact absurd hv h
  have hz1 : χ (Units.map inR z) = 1 := by
    simp only [z, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [one_at_eq]
    exact hloc v (k v)
  have hrest : χ (Units.map inR (z⁻¹ * y)) = 1 := hI _ fun v hv => by
    rw [Units.val_mul, Pi.mul_apply, ← hz v hv]
    have e := congrFun (congrArg Units.val (inv_mul_cancel z)) v
    rwa [Units.val_mul, Pi.mul_apply] at e
  have : y = z * (z⁻¹ * y) := by group
  rw [this, map_mul, map_mul, hz1, hrest, one_mul]

end ArtinGaloisProofs.WeakInductionTransitivity
