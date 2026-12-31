import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.FixedIdeles

open NumberField IsDedekindDomain AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {K : Type} [Field K] [NumberField K]

def grp (c : K ≃+* K) : Subgroup (K ≃ₐ[ℚ] K) :=
  Subgroup.zpowers (AlgEquiv.ofRingEquiv (f := c) fun q => map_ratCast c q)

def fixF (c : K ≃+* K) : IntermediateField ℚ K := IntermediateField.fixedField (grp c)

theorem mem_fixF {c : K ≃+* K} {x : K} : x ∈ fixF c ↔ c x = x := by
  rw [fixF, IntermediateField.mem_fixedField_iff]
  refine ⟨fun h => h _ (Subgroup.mem_zpowers _), fun h f hf => ?_⟩
  exact (Subgroup.zpowers_le.2 (show _ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) x from
    (show c x = x from h)) : grp c ≤ _) hf

theorem fixF_gal (c : K ≃+* K) : IsGalois (fixF c) K :=
  IsGalois.of_fixed_field K (grp c)

def gF (c : K ≃+* K) : K ≃ₐ[fixF c] K := AlgEquiv.ofRingEquiv (f := c) fun a => mem_fixF.1 a.2

variable {k : Type} [Field k] [NumberField k] [Algebra k K]

theorem descend (c : K ≃+* K) (ck : k ≃+* k) (c2 : ∀ x, c (c x) = x) (k2 : ∀ x, ck (ck x) = x)
    (hne : ∃ x, ck x ≠ x) (hcomm : ∀ x, c (algebraMap k K x) = algebraMap k K (ck x))
    (z : IdeleGroup₃ K) (hz : cjI c z = z) (u : IdeleGroup₃ k) (x : kˣ) (hx : ck x = x)
    (h : nmI k z = u * cjI ck u * principalIdele₂ k x) :
    ∃ (w : IdeleGroup₃ K) (a : Kˣ), c a = a ∧ z = w * cjI c w * principalIdele₂ K a := by
  have : NumberField (fixF ck) := inferInstance
  have : NumberField (fixF c) := inferInstance
  have := fixF_gal ck
  have := fixF_gal c
  let _ : Algebra (fixF ck) (fixF c) := (RingHom.codRestrict ((algebraMap k K).comp (algebraMap (fixF ck) k))
    (fixF c) fun a => mem_fixF.2 ((hcomm _).trans (congrArg _ (mem_fixF.1 a.2)))).toAlgebra
  obtain ⟨x0, hx0⟩ := hne
  let d : k := x0 - ck x0
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm hx0)
  have cd : ck d = -d := by simp only [d, map_sub, k2, neg_sub]
  have cD : c (algebraMap k K d) = -algebraMap k K d := by rw [hcomm, cd, map_neg]
  have hD : algebraMap k K d ≠ 0 := by simpa using hd
  have genk : ∀ y : k, ∃ p q : fixF ck, y = algebraMap (fixF ck) k p + algebraMap (fixF ck) k q * d := fun y => by
    refine ⟨⟨(y + ck y) / 2, mem_fixF.2 ?_⟩, ⟨(y - ck y) / (2 * d), mem_fixF.2 ?_⟩, ?_⟩
    · rw [map_div₀, map_add, k2, add_comm, map_ofNat]
    · rw [map_div₀, map_sub, k2, map_mul, cd, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub]
    · show y = (y + ck y) / 2 + (y - ck y) / (2 * d) * d
      field_simp
      ring
  have genK : ∀ y : K, ∃ p q : fixF c,
      y = algebraMap (fixF c) K p + algebraMap (fixF c) K q * algebraMap k K d := fun y => by
    refine ⟨⟨(y + c y) / 2, mem_fixF.2 ?_⟩, ⟨(y - c y) / (2 * algebraMap k K d), mem_fixF.2 ?_⟩, ?_⟩
    · rw [map_div₀, map_add, c2, add_comm, map_ofNat]
    · rw [map_div₀, map_sub, c2, map_mul, cD, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub]
    · show y = (y + c y) / 2 + (y - c y) / (2 * algebraMap k K d) * algebraMap k K d
      field_simp
      ring
  have hx' : x.val ∈ fixF ck := mem_fixF.2 hx
  let xu : (fixF ck)ˣ := Units.mk0 ⟨x.val, hx'⟩ fun e => x.ne_zero (congrArg Subtype.val e)
  have ex : Units.map (algebraMap (fixF ck) k).toMonoidHom xu = x := Units.ext rfl
  obtain ⟨w, a, e⟩ := descend_sq (F₀ := fixF ck) (F := fixF c) (k := k) (K := K) (fun _ => rfl) d hd
    ⟨⟨d ^ 2, mem_fixF.2 (by rw [map_pow, cd, neg_sq])⟩, rfl⟩ genk genK (gF c) (gF ck) cD cd z hz u xu
    (by rw [ex]; exact h)
  exact ⟨w, _, mem_fixF.1 (a : fixF c).2, e⟩

end ArtinGaloisProofs.CharacterNormComposite
