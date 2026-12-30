import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.LayerIteration

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

def Ser (F0 E : Fld) : ℕ → Subgroup AbsGaloisRat
  | 0 => Gal F0
  | j + 1 => ⁅Ser F0 E j, Ser F0 E j⁆ ⊔ Gal E

section
variable {F0 E : Fld} (hEF : Gal E ≤ Gal F0) (hEn : ∀ τ ∈ Gal F0, ∀ g ∈ Gal E, τ * g * τ⁻¹ ∈ Gal E)
include hEF

lemma ser_ge : ∀ j, Gal E ≤ Ser F0 E j
  | 0 => hEF
  | _ + 1 => le_sup_right

lemma ser_comm {j : ℕ} {a b : AbsGaloisRat} (ha : a ∈ Ser F0 E j) (hb : b ∈ Ser F0 E j) :
    a * b * a⁻¹ * b⁻¹ ∈ Ser F0 E (j + 1) := by
  have := Subgroup.commutator_mem_commutator ha hb
  rw [commutatorElement_def] at this
  exact Subgroup.mem_sup_left this

include hEn in
lemma ser_norm : ∀ j, ∀ τ ∈ Gal F0, (Ser F0 E j).map (MulAut.conj τ).toMonoidHom ≤ Ser F0 E j
  | 0, τ, hτ => by
    rintro g ⟨x, hx, rfl⟩
    exact (Gal F0).mul_mem ((Gal F0).mul_mem hτ hx) ((Gal F0).inv_mem hτ)
  | j + 1, τ, hτ => by
    show (⁅Ser F0 E j, Ser F0 E j⁆ ⊔ Gal E).map _ ≤ ⁅Ser F0 E j, Ser F0 E j⁆ ⊔ Gal E
    rw [Subgroup.map_sup, Subgroup.map_commutator]
    refine sup_le_sup (Subgroup.commutator_mono (ser_norm j τ hτ) (ser_norm j τ hτ)) ?_
    rintro g ⟨x, hx, rfl⟩
    exact hEn τ hτ x hx

include hEn in
lemma ser_iff (j : ℕ) {τ : AbsGaloisRat} (hτ : τ ∈ Gal F0) (g : AbsGaloisRat) : g ∈ Ser F0 E j ↔ τ⁻¹ * g * τ ∈ Ser F0 E j := by
  constructor
  · intro hg
    have := ser_norm hEF hEn j τ⁻¹ ((Gal F0).inv_mem hτ) ⟨g, hg, rfl⟩
    simpa [mul_assoc] using this
  · intro hg
    have := ser_norm hEF hEn j τ hτ ⟨_, hg, rfl⟩
    simpa [mul_assoc] using this

lemma ser_le_F0 : ∀ j, Ser F0 E j ≤ Gal F0
  | 0 => le_rfl
  | j + 1 => sup_le (le_trans (Subgroup.commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact (Ser F0 E j).mul_mem ((Ser F0 E j).mul_mem ((Ser F0 E j).mul_mem ha hb) ((Ser F0 E j).inv_mem ha))
        ((Ser F0 E j).inv_mem hb)) (ser_le_F0 j)) hEF

lemma ser_succ_le (j : ℕ) : Ser F0 E (j + 1) ≤ Ser F0 E j :=
  sup_le (Subgroup.commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact (Ser F0 E j).mul_mem ((Ser F0 E j).mul_mem ((Ser F0 E j).mul_mem ha hb) ((Ser F0 E j).inv_mem ha))
        ((Ser F0 E j).inv_mem hb)) (ser_ge hEF j)

lemma ser_term [hN : ((Gal E).subgroupOf (Gal F0)).Normal]
    (hS : Group.IsSolvable (Gal F0 ⧸ (Gal E).subgroupOf (Gal F0))) : ∃ k, Ser F0 E k ≤ Gal E := by
  set N := (Gal E).subgroupOf (Gal F0)
  let Pj : ℕ → Subgroup AbsGaloisRat := fun j =>
    ((derivedSeries (Gal F0 ⧸ N) j).comap (QuotientGroup.mk' N)).map (Gal F0).subtype
  have key : ∀ j, Ser F0 E j ≤ Pj j := by
    intro j
    induction j with
    | zero => intro g hg; exact ⟨⟨g, hg⟩, by simp [derivedSeries_zero], rfl⟩
    | succ j ih =>
      refine sup_le (Subgroup.commutator_le.2 fun a ha b hb => ?_) fun g hg => ?_
      · obtain ⟨a', ha', rfl⟩ := ih ha
        obtain ⟨b', hb', rfl⟩ := ih hb
        refine ⟨a' * b' * a'⁻¹ * b'⁻¹, ?_, by simp [commutatorElement_def]⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv, derivedSeries_succ]
        have ha2 : (QuotientGroup.mk' N) a' ∈ derivedSeries (Gal F0 ⧸ N) j := ha'
        have hb2 : (QuotientGroup.mk' N) b' ∈ derivedSeries (Gal F0 ⧸ N) j := hb'
        have := Subgroup.commutator_mem_commutator ha2 hb2
        rw [commutatorElement_def] at this
        exact this
      · refine ⟨⟨g, hEF hg⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        have : (QuotientGroup.mk' N) ⟨g, hEF hg⟩ = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hg
        rw [this]; exact Subgroup.one_mem _
  obtain ⟨k, hk⟩ := hS.solvable
  refine ⟨k, (key k).trans ?_⟩
  rintro g ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, hk, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf] at hx
  exact hx
end

end ArtinGaloisProofs.b1_b21
