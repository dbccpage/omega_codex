import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.GlobalUnitImage
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.GrunwaldWangCharacter
open IsDedekindDomain WeilDeligneTheory ArtinGaloisProofs.GrunwaldWangClassField

section Ideles
variable {k : Type} [Field k] [NumberField k]

def SU (S : Set (HeightOneSpectrum (𝓞 k))) : Subgroup kˣ where
  carrier := {c | ∀ v, v ∉ S → v.valuation k (c : k) = 1}
  mul_mem' ha hb v hv := by simp [ha v hv, hb v hv]
  one_mem' v _ := by simp
  inv_mem' ha v hv := by simp [ha v hv]

def LocalPowersSupSUnits (S : Set (HeightOneSpectrum (𝓞 k))) (u l : HeightOneSpectrum (𝓞 k)) (m : ℕ) :
    Subgroup ((u.adicCompletion k)ˣ × (l.adicCompletion k)ˣ) :=
  (CompletionPowers u m).prod (CompletionPowers l m) ⊔ (SU S).map ((gl u).prod (gl l))

def W2 (S : Set (HeightOneSpectrum (𝓞 k))) (u l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (IdeleGroup₄ k) :=
  IdelesUnitOutside₂ S ⊓ (LocalPowersSupSUnits S u l m).comap ((evI u).prod (evI l))

def Z2 (S : Set (HeightOneSpectrum (𝓞 k))) (u l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (IdeleGroup₄ k) :=
  W2 S u l m ⊔ (principalIdele₄ k).range

variable {S : Set (HeightOneSpectrum (𝓞 k))} {u l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

theorem mem_twoPrimeIdeles_iff {a : IdeleGroup₄ k} : a ∈ W2 S u l m ↔ a ∈ IdelesUnitOutside₂ S ∧ (evI u a, evI l a) ∈ LocalPowersSupSUnits S u l m := Iff.rfl

theorem pow_pair_mem_Bsub (x : (u.adicCompletion k)ˣ) (y : (l.adicCompletion k)ˣ) :
    (x ^ m, y ^ m) ∈ LocalPowersSupSUnits S u l m :=
  Subgroup.mem_sup_left ⟨pow_mem_completionPowers u m x, pow_mem_completionPowers l m y⟩

theorem isOpen_Z2 (hm : m ≠ 0) : IsOpen (Z2 S u l m : Set (IdeleGroup₄ k)) := by
  refine Subgroup.isOpen_mono (H₁ := IdelesUnitOutside₂ S ⊓ ((CompletionPowers u m).comap (evI u) ⊓ (CompletionPowers l m).comap (evI l))) ?_ ?_
  · intro a ⟨h1, h2, h3⟩
    exact Subgroup.mem_sup_left ⟨h1, Subgroup.mem_sup_left ⟨h2, h3⟩⟩
  · exact (isOpen_idelesUnitOutside _).inter (((isOpen_completionPowers u hm).preimage (continuous_ideleComponent₄ u)).inter
      ((isOpen_completionPowers l hm).preimage (continuous_ideleComponent₄ l)))

theorem prin_unit_mem_Z2 (c : kˣ) : principalIdele₄ k c ∈ Z2 S u l m := Subgroup.mem_sup_right ⟨c, rfl⟩

theorem ideleAt_mem_twoPrimeSubgroup_of_mem (hu : u ∉ S) (hl : l ∉ S) {v : HeightOneSpectrum (𝓞 k)} (hv : v ∈ S)
    (b : (v.adicCompletion k)ˣ) : F.atI v b ∈ Z2 S u l m := by
  have hvu : u ≠ v := fun e => hu (e ▸ hv)
  have hvl : l ≠ v := fun e => hl (e ▸ hv)
  refine Subgroup.mem_sup_left ⟨mem_idelesUnitOutside₂.2 fun w hw => ?_, ?_⟩
  · have : w ≠ v := fun e => hw (e ▸ hv)
    rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne this]; simp
  · show (evI u (F.atI v b), evI l (F.atI v b)) ∈ LocalPowersSupSUnits S u l m
    rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvu, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl]
    exact one_mem _

theorem ideleAt_mem_twoPrimeSubgroup_of_unit {v : HeightOneSpectrum (𝓞 k)} (hv : v ∉ S) (hvu : v ≠ u) (hvl : v ≠ l)
    (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) : F.atI v b ∈ Z2 S u l m := by
  refine Subgroup.mem_sup_left ⟨mem_idelesUnitOutside₂.2 fun w _ => ?_, ?_⟩
  · by_cases e : w = v
    · subst e; rw [ClassFieldsTheory.B.finiteComponent_localIdele]; exact hb
    · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne e]; simp
  · show (evI u (F.atI v b), evI l (F.atI v b)) ∈ LocalPowersSupSUnits S u l m
    rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne (Ne.symm hvu), ClassFieldsTheory.B.finiteComponent_localIdele_of_ne (Ne.symm hvl)]
    exact one_mem _

theorem pow_mem_Z2 (hgen : ∀ q, q ∉ S → ∃ y, IsGenAt S q y) (a : IdeleGroup₄ k) : a ^ m ∈ Z2 S u l m := by
  obtain ⟨c, hc⟩ := exists_principal_mul_mem_sUnitIdeles_of_isGenAt hgen a
  have h1 : (principalIdele₄ k c * a) ^ m ∈ Z2 S u l m := by
    refine Subgroup.mem_sup_left ⟨pow_mem hc m, ?_⟩
    show (evI u ((principalIdele₄ k c * a) ^ m), evI l ((principalIdele₄ k c * a) ^ m)) ∈ LocalPowersSupSUnits S u l m
    rw [map_pow, map_pow]
    exact pow_pair_mem_Bsub _ _
  have h2 : (principalIdele₄ k c) ^ m ∈ Z2 S u l m := pow_mem (prin_unit_mem_Z2 c) m
  have e : a ^ m = ((principalIdele₄ k c) ^ m)⁻¹ * (principalIdele₄ k c * a) ^ m := by
    rw [mul_pow]; group
  rw [e]
  exact mul_mem (inv_mem h2) h1

theorem mem_localPowers_of_ideleAt_mem_twoPrimeSubgroup (hu : u ∉ S)
    (hSu : ∀ c : kˣ, c ∈ SU S → gl l c ∈ CompletionPowers l m → gl u c ∈ CompletionPowers u m)
    {t : (u.adicCompletion k)ˣ} (ht : Valued.v (t : u.adicCompletion k) = 1) (hul : u ≠ l)
    (h : F.atI u t ∈ Z2 S u l m) : t ∈ CompletionPowers u m := by
  obtain ⟨w, hw, y, ⟨c, rfl⟩, e⟩ := Subgroup.mem_sup.1 h
  obtain ⟨hwU, hwB⟩ := hw
  have hat : F.atI u t ∈ IdelesUnitOutside₂ S := mem_idelesUnitOutside₂.2 fun v hv => by
    by_cases e : v = u
    · subst e; rw [ClassFieldsTheory.B.finiteComponent_localIdele]; exact ht
    · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne e]; simp
  have hpc : principalIdele₄ k c ∈ IdelesUnitOutside₂ S := by
    have : principalIdele₄ k c = w⁻¹ * F.atI u t := by rw [← e]; group
    rw [this]; exact mul_mem (inv_mem hwU) hat
  have hcS : c ∈ SU S := fun v hv => by
    have := mem_idelesUnitOutside₂.1 hpc v hv
    rwa [ideleEval_principal_eq_local v c, v_gl] at this
  have ewu : evI u w = t * (gl u c)⁻¹ := by
    have := congrArg (evI u) e
    rw [map_mul, ideleEval_principal_eq_local, ClassFieldsTheory.B.finiteComponent_localIdele] at this
    rw [← this]; group
  have ewl : evI l w = (gl l c)⁻¹ := by
    have := congrArg (evI l) e
    rw [map_mul, ideleEval_principal_eq_local, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne (Ne.symm hul)] at this
    rw [← mul_one (evI l w), ← mul_inv_cancel (gl l c), ← mul_assoc, this, one_mul]
  change (evI u w, evI l w) ∈ LocalPowersSupSUnits S u l m at hwB
  obtain ⟨⟨α, β⟩, ⟨hα, hβ⟩, ⟨a1, a2⟩, ⟨d, hd, hde⟩, hsum⟩ := Subgroup.mem_sup.1 hwB
  simp only [MonoidHom.prod_apply, Prod.mk.injEq] at hde
  obtain ⟨rfl, rfl⟩ := hde
  simp only [Prod.mk_mul_mk, Prod.mk.injEq] at hsum
  obtain ⟨h1, h2⟩ := hsum
  rw [ewu] at h1
  rw [ewl] at h2
  have hcd : c * d ∈ SU S := mul_mem hcS hd
  have hl' : gl l (c * d) ∈ CompletionPowers l m := by
    have : gl l (c * d) = β⁻¹ := by
      rw [map_mul, eq_inv_iff_mul_eq_one]
      calc gl l c * gl l d * β = β * gl l d * gl l c := by rw [mul_comm (gl l c), mul_comm _ β, mul_assoc]
        _ = 1 := by rw [h2]; group
    rw [this]; exact inv_mem hβ
  have hu' := hSu _ hcd hl'
  have : t = α * gl u (c * d) := by
    rw [map_mul]
    have := h1
    calc t = (t * (gl u c)⁻¹) * gl u c := by group
      _ = α * gl u d * gl u c := by rw [← h1]
      _ = α * (gl u c * gl u d) := by rw [mul_comm (gl u c), mul_assoc]
  rw [this]; exact mul_mem hα hu'

end Ideles
end ArtinGaloisProofs.GrunwaldWangCharacter
