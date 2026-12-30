import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.EmbeddingProduct
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.ArtinReciprocityComparison
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateHodgeTateWeights
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem mem_sup {k l : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ l) ↔ g ∈ Gal k ∧ g ∈ Gal l := by
  show g ∈ (k ⊔ l).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]; exact Iff.rfl

theorem gal_anti {k l : Fld} (h : k ≤ l) {g : AbsGaloisRat} (hg : g ∈ Gal l) : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem same_mono {k l : Fld} (h : k ≤ l) {P Q : Ideal Zb} (e : ArtinGalois.Data.LieOverSamePlace l P Q) : ArtinGalois.Data.LieOverSamePlace k P Q := by
  unfold ArtinGalois.Data.LieOverSamePlace at e ⊢
  ext a
  exact SetLike.ext_iff.1 e (⟨⟨(a : Qb), h (a : k).2⟩,
    (IsIntegral.map (IntermediateField.inclusion h).toRingHom.toIntAlgHom a.2)⟩ : NumberField.RingOfIntegers l)

theorem dec_sub {B : Base} {D : Datum B} (A : F0 D) {P : Ideal Zb} (hO : ArtinGalois.Data.Over B.p P) {g : AbsGaloisRat}
    (h1 : g ∈ DworkFamily.St.DecompositionGroupAt P) (h2 : g ∈ Gal D.F) : g ∈ Gal (D.kF ⊔ A.M) := by
  have s := A.spl P hO ⟨h1, h2⟩
  rw [mem_sup] at s ⊢
  obtain ⟨sK, sMt⟩ := s
  have t := (A.hMt g).1 sMt
  exact ⟨gal_anti (sup_le D.hEK D.hFK : D.kF ≤ D.K) sK, (A.hM g).2 ⟨t.1, t.2.1⟩⟩

theorem loc_eq {B : Base} {D : Datum B} (A : F0 D) {P : Ideal Zb} (hO : ArtinGalois.Data.Over B.p P) (j : Qb →+* Ql B.p) :
    DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P = DworkFamily.St.localGaloisSubgroup j D.F P := by
  ext g
  rw [RegularReciprocity.PadicHodgeComparison.mem_locR, RegularReciprocity.PadicHodgeComparison.mem_locR]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, gal_anti ((le_sup_right : D.F ≤ B.E ⊔ D.F).trans (le_sup_left : D.kF ≤ D.kF ⊔ A.M)) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, dec_sub A hO h1 h2⟩

theorem norm_eta {B : Base} {D : Datum B} {A : F0 D} (η : A.Wax →* (Ql B.p)ˣ)
    (hc : Continuous fun g => (η g : Ql B.p)) (w : A.Wax) : ‖(η w : Ql B.p)‖ = 1 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have le : ∀ w, ‖(η w : Ql B.p)‖ ≤ 1 := fun w => by
    by_contra! lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C lt
    have := hC (w ^ n) (Set.mem_univ _)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    linarith
  refine le_antisymm (le w) ?_
  have h2 := le w⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  have p0 : 0 < ‖(η w : Ql B.p)‖ := norm_pos_iff.2 (η w).ne_zero
  by_contra! lt
  have := (one_lt_inv₀ p0).2 lt
  linarith

theorem mem_integers_iff_norm_le_one₂₃ {p : ℕ} [Fact p.Prime] {x : Ql p} : x ∈ AutomorphyLiftingStatement.Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

def normOneUnit {p : ℕ} [Fact p.Prime] (z : (Ql p)ˣ) (hz : ‖(z : Ql p)‖ = 1) : (AutomorphyLiftingStatement.Ol p)ˣ :=
  ⟨⟨z, mem_integers_iff_norm_le_one₂₃.2 hz.le⟩, ⟨(z⁻¹ : (Ql p)ˣ), mem_integers_iff_norm_le_one₂₃.2 (by rw [Units.val_inv_eq_inv_val, norm_inv, hz, inv_one])⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩

theorem normOneUnit_val {p : ℕ} [Fact p.Prime] (z : (Ql p)ˣ) (hz : ‖(z : Ql p)‖ = 1) :
    ((normOneUnit z hz : AutomorphyLiftingStatement.Ol p) : Ql p) = z := rfl

end ArtinGaloisProofs.ConjugateHodgeTateWeights
