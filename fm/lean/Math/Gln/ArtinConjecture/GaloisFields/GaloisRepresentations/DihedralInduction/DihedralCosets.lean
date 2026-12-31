import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.ConjugateCharacterWeight
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.RootOfUnityRelations

set_option autoImplicit false
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep)
noncomputable section
namespace ArtinGaloisProofs.F8E_8a
variable {B : Base} {D : Datum B} (A : F0 D)

theorem gal_mono {k L : Fld} (h : k ≤ L) : Gal L ≤ Gal k := IntermediateField.fixingSubgroup_le h

theorem mem_sup {k L : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ L) ↔ g ∈ Gal k ∧ g ∈ Gal L := by
  simp only [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

theorem K_kF : Gal D.K ≤ Gal D.kF := gal_mono (sup_le D.hEK D.hFK)

theorem kF_F : Gal D.kF ≤ Gal D.F := gal_mono le_sup_right

theorem mem_L {g : AbsGaloisRat} : g ∈ Gal (D.kF ⊔ A.M) ↔ g ∈ Gal D.kF ∧ A.cc g = 0 := by
  rw [mem_sup, A.hM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, kF_F h.1, h.2⟩⟩

theorem ω_one : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  rcases A.ωpm 1 with e | e <;> rw [e] at h ⊢
  norm_num at h

theorem cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  simpa [ω_one] using h

theorem ω_inv {a : AbsGaloisRat} (ha : a ∈ Gal D.F) : A.ω a⁻¹ = A.ω a := by
  have h := A.ωmul a⁻¹ (inv_mem ha) a ha
  rw [inv_mul_cancel, ω_one] at h
  rcases A.ωpm a with e | e <;> rcases A.ωpm a⁻¹ with e' | e' <;> rw [e, e'] at h ⊢ <;> norm_num at h

theorem cc_inv {a : AbsGaloisRat} (ha : a ∈ Gal D.F) : A.cc a⁻¹ = -((A.ω a : ZMod B.p) * A.cc a) := by
  have h := A.cocyc a⁻¹ (inv_mem ha) a ha
  rw [inv_mul_cancel, cc_one, ω_inv A ha] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem ω_unit (a : AbsGaloisRat) : (A.ω a : ZMod B.p) ≠ 0 := by
  rcases A.ωpm a with e | e <;> simp [e]

theorem t_kF (a : Fin B.p) : A.t a ∈ Gal D.kF := K_kF (A.cos.1 a)

theorem mem_entry {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = 1) (a b : Fin B.p) :
    (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) ↔ A.cc g + A.cc (A.t b) = A.cc (A.t a) := by
  have ha := kF_F (t_kF A a)
  have hb := kF_F (t_kF A b)
  have hg' := kF_F hg
  rw [mem_L, mul_assoc, A.cocyc _ (inv_mem ha) _ (mul_mem hg' hb), A.cocyc _ hg' _ hb, hω,
    Int.cast_one, one_mul, cc_inv A ha, ω_inv A ha]
  refine ⟨fun h => ?_, fun h => ⟨mul_mem (inv_mem (t_kF A a)) (mul_mem hg (t_kF A b)), by rw [h]; ring⟩⟩
  have e : (A.ω (A.t a) : ZMod B.p) * ((A.cc g + A.cc (A.t b)) - A.cc (A.t a)) = 0 := by
    linear_combination h.2
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (ω_unit A _))

theorem cosetClass_rotation_injective : Function.Injective fun a => A.cc (A.t a) := by
  intro a b e
  refine A.cos.2.1 a b (mem_sup.2 ⟨mul_mem (inv_mem (A.cos.1 a)) (A.cos.1 b), ?_⟩)
  have := (mem_entry A (one_mem _) (ω_one A) a b).2 (by simpa [cc_one] using e.symm)
  rw [mul_one] at this
  exact (mem_sup.1 this).2

def ix : Fin B.p ≃ ZMod B.p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨cosetClass_rotation_injective A, by simp [ZMod.card]⟩)

theorem ix_apply (a : Fin B.p) : ix A a = A.cc (A.t a) := rfl

theorem cosetClass_rotation_symm (x : ZMod B.p) : A.cc (A.t ((ix A).symm x)) = x := by
  rw [← ix_apply, Equiv.apply_symm_apply]

def G0 (K1 : Fld) : Subgroup AbsGaloisRat := Gal (K1 ⊔ A.Mt)

theorem mem_G0 {K1 : Fld} (hK : D.kF ≤ K1) {g : AbsGaloisRat} :
    g ∈ G0 A K1 ↔ g ∈ Gal K1 ∧ A.cc g = 0 ∧ A.ω g = 1 := by
  rw [G0, mem_sup, A.hMt]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, kF_F (gal_mono hK h.1), h.2⟩⟩

theorem G0_entry {K1 : Fld} (hK : D.kF ≤ K1) {g : AbsGaloisRat} (h : g ∈ G0 A K1) (a b : Fin B.p) :
    (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) ↔ a = b := by
  obtain ⟨h1, h2, h3⟩ := (mem_G0 A hK).1 h
  rw [mem_entry A (gal_mono hK h1) h3, h2, zero_add]
  exact (cosetClass_rotation_injective A).eq_iff.trans eq_comm

def cj {R : Type} (e : AbsGaloisRat → R) (x : ZMod B.p) (h : AbsGaloisRat) : R :=
  e ((A.t ((ix A).symm x))⁻¹ * h * A.t ((ix A).symm x))

theorem cj_ix_eq_conj {R : Type} (e : AbsGaloisRat → R) (a : Fin B.p) (h : AbsGaloisRat) :
    cj A e (ix A a) h = e ((A.t a)⁻¹ * h * A.t a) := by simp [cj]

theorem conjugateCharacter_mul {R : Type} [Mul R] {e : AbsGaloisRat → R}
    (he : ∀ u ∈ Gal (D.kF ⊔ A.M), ∀ v ∈ Gal (D.kF ⊔ A.M), e (u * v) = e u * e v) {K1 : Fld} (hK : D.kF ≤ K1)
    {g h : AbsGaloisRat} (hg : g ∈ G0 A K1) (hh : h ∈ G0 A K1) (x : ZMod B.p) :
    cj A e x (g * h) = cj A e x g * cj A e x h := by
  simp only [cj]
  rw [← he _ ((G0_entry A hK hg _ _).2 rfl) _ ((G0_entry A hK hh _ _).2 rfl)]
  congr 1
  group

variable {K1 : Fld} (hK : D.kF ≤ K1) {σ : AbsGaloisRat} (hσ : σ ∈ Gal K1) (hc : A.cc σ = 1) (hω : A.ω σ = 1)
include hK hσ hc hω

theorem rot_mem {h : AbsGaloisRat} (hh : h ∈ G0 A K1) : σ * h * σ⁻¹ ∈ G0 A K1 := by
  obtain ⟨h1, h2, h3⟩ := (mem_G0 A hK).1 hh
  have s' := kF_F (gal_mono hK hσ)
  have h' := kF_F (gal_mono hK h1)
  rw [mem_G0 A hK, A.cocyc _ (mul_mem s' h') _ (inv_mem s'), A.cocyc _ s' _ h', A.ωmul _ (mul_mem s' h') _ (inv_mem s'),
    A.ωmul _ s' _ h', cc_inv A s', ω_inv A s', hc, hω, h2, h3]
  exact ⟨mul_mem (mul_mem hσ h1) (inv_mem hσ), by simp, by norm_num⟩

theorem conjugateCharacter_conj_rotation {R : Type} [CommGroupWithZero R] {e : AbsGaloisRat → R}
    (he : ∀ u ∈ Gal (D.kF ⊔ A.M), ∀ v ∈ Gal (D.kF ⊔ A.M), e (u * v) = e u * e v)
    (e0 : ∀ u ∈ Gal (D.kF ⊔ A.M), e u ≠ 0) {h : AbsGaloisRat} (hh : h ∈ G0 A K1) (x : ZMod B.p) :
    cj A e x (σ * h * σ⁻¹) = cj A e (x - 1) h := by
  set a := (ix A).symm x with ha
  set b := (ix A).symm (x - 1) with hb
  have s' := kF_F (gal_mono hK hσ)
  have hu : (A.t b)⁻¹ * σ⁻¹ * A.t a ∈ Gal (D.kF ⊔ A.M) := by
    rw [mem_entry A (inv_mem (gal_mono hK hσ)) (by rw [ω_inv A s', hω]), cc_inv A s', hc, hω, ha, hb, cosetClass_rotation_symm, cosetClass_rotation_symm]
    push_cast
    ring
  have hv : (A.t b)⁻¹ * h * A.t b ∈ Gal (D.kF ⊔ A.M) := (G0_entry A hK hh b b).2 rfl
  set u := (A.t b)⁻¹ * σ⁻¹ * A.t a with hu'
  change e ((A.t a)⁻¹ * (σ * h * σ⁻¹) * A.t a) = e ((A.t b)⁻¹ * h * A.t b)
  rw [show (A.t a)⁻¹ * (σ * h * σ⁻¹) * A.t a = u⁻¹ * ((A.t b)⁻¹ * h * A.t b) * u from by rw [hu']; group]
  rw [he _ (mul_mem (inv_mem hu) hv) _ hu, he _ (inv_mem hu) _ hv, mul_right_comm, ← he _ (inv_mem hu) _ hu,
    inv_mul_cancel]
  have : e 1 = 1 := by
    have := he 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact (mul_eq_left₀ (e0 1 (one_mem _))).1 this.symm
  rw [this, one_mul]

end ArtinGaloisProofs.F8E_8a
