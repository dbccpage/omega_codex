import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {F : Z.Flip B} {τ : GQ}
open Zeta.Flip.Join (mem_P exists_unflipped)
open scoped Classical

theorem P_subset (h : F.Induces τ) : B.P false ⊆ (Typ.flip F τ).conn := fun v hv => by
  obtain ⟨g, m, rfl⟩ := (B.placesOf_eq _).le hv
  exact (B.placesOf_eq _).ge ((exists_unflipped F h g).imp fun x a => ⟨a.2.2 (m.2 rfl), a.1⟩)

theorem mem_E_of_mem_embeddings (h : F.Induces τ) {g} (hg : g ∈ F.embeddingsOver₂ τ) : g ∈ B.E := by
  obtain ⟨(a : GQ), ha, e⟩ := h
  have v := F.v_mem
  rw [B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff] at e v
  rw [← eq_inv_smul_iff, ← B.inducedPlace_mul, v] at e
  rw [← mul_inv_cancel_left τ g]
  exact mul_mem ((mul_mem_cancel_right (G := GQ) (F.le_E ha)).1 ((mem_P.1 (e ▸ mem_P.2 (iff_of_true F.τ₀_mem rfl))).2 rfl)) (F.le_E hg)

theorem mem_embs_conj_mul_iff {g} : g ∈ F.embeddingsOver₂ (Qb.conj * τ) ↔ Qb.conj * g ∈ F.embeddingsOver₂ τ := by
  have : (Qb.conj : GQ)⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_right (by simpa using Zeta.conj_conj 1)
  simp [Z.Flip.embeddingsOver₂, this, mul_assoc]

theorem count (h : F.Induces τ) (hK : (Typ.flip F τ).Over K) (fixed : IsFixedField K.toSubgroup) (fr : Frame (.flip F τ) K)
    (wt : ∀ g, k g + k (Qb.conj * g) = 1) (inv : ∀ g, ∀ a ∈ fixedGrp K, k (g * a) = k g) :
    weightSum₃ K k {g | B.inducedPlace g ∈ (Typ.flip F τ).conn \ B.P false} = ∑ i, (2 * k (embOf fr i) - 1) + 2 * weightSum₃ K k (F.embeddingsOver₂ (Qb.conj * τ)) := by
  have := Subgroup.quotient_finite_of_isOpen _ (MixedFunctionalEquation.isOpen_fixed fixed)
  have := Fintype.ofFinite (GQ ⧸ fixedGrp K)
  have ws : ∀ X, weightSum₃ K k X = ∑ σ : GQ ⧸ fixedGrp K, if σ.out ∈ X then 2 * k σ.out - 1 else 0 := fun X => by
    simp only [weightSum₃, finsum_eq_if, finsum_eq_sum_of_fintype]
  have ht := Typ.good_flip F h
  have kout : ∀ g : GQ, k (g : GQ ⧸ fixedGrp K).out = k g := fun g => by
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (fixedGrp K) g; rw [e, inv _ _ a.2]
  have e1 : -weightSum₃ K k (F.embeddingsOver₂ (Qb.conj * τ)) = weightSum₃ K k (F.embeddingsOver₂ τ) := by
    rw [ws, ws, ← Finset.sum_neg_distrib]
    refine Fintype.sum_bijective _ (MulAction.bijective (Qb.conj : GQ)) _ _ fun σ => ?_
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (fixedGrp K) (Qb.conj * σ.out)
    have m : ∀ g : GQ, g * a ∈ F.embeddingsOver₂ τ ↔ g ∈ F.embeddingsOver₂ τ := fun g => by
      change _ ∈ F.k ↔ _ ∈ F.k; rw [← mul_assoc]; exact mul_mem_cancel_right (by simpa [Typ.flip] using hK _ a.2)
    simp only [← MulAction.Quotient.mk_smul_out _ _ σ, smul_eq_mul, e, m, mem_embs_conj_mul_iff, inv _ _ a.2]
    have := wt σ.out
    split_ifs <;> omega
  have e2 : ∑ i, (2 * k (embOf fr i) - 1) = weightSum₃ K k {g | g ∉ F.type τ ∧ B.inducedPlace g ∈ (Typ.flip F τ).conn} := by
    obtain ⟨e, he⟩ := fr.bij
    have q : ∀ a b : 𝔾 p, (toAbsoluteGalois p a : GQ ⧸ fixedGrp K) = toAbsoluteGalois p b ↔ (a : 𝔾 p ⧸ K.toSubgroup) = b := fun a b => by
      rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, MixedFunctionalEquation.mem_fixed fixed]
    have o : ∀ g, g ∉ F.type τ ∧ B.inducedPlace g ∈ (Typ.flip F τ).conn ↔ IsOff (.flip F τ) (ofAbsGaloisRat p g : 𝔾 p ⧸ K.toSubgroup).out := fun g => by
      rw [isOff_out ht hK]; simp [IsOff, Typ.flip]
    simp only [ws, Set.mem_setOf_eq]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun i => ↑(embOf fr i)) (fun i _ => ?_) (fun i _ j _ a => e.injective (Subtype.ext (by rwa [he, he, ← q]))) (fun σ a => ?_) fun i _ => by rw [kout]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (o _).2 ?_
      rw [(q _ (B.dec 1 (fr.s i) * fr.base i)).1 (by rw [toAbsGaloisRat_ofAbsGaloisRat, QuotientGroup.out_eq']), ← he]; exact (e i).2
    simp only [Finset.coe_filter] at a
    refine ⟨e.symm ⟨_, (o _).1 a.2⟩, by simp, .trans ((q _ (ofAbsGaloisRat p σ.out)).2 ?_) (by simp)⟩
    exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  rw [e2, two_mul, ← add_assoc, ← sub_eq_iff_eq_add, sub_eq_add_neg, e1]
  simp only [ws, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  generalize σ.out = g
  by_cases c : g ∈ B.E
  · have a : g ∉ F.embeddingsOver₂ (Qb.conj * τ) := fun a => (Zeta.conj_mem_E B g).1 (mem_E_of_mem_embeddings h (mem_embs_conj_mul_iff.1 a)) c
    simp [Z.Flip.type, Z.Base.type, mem_P, c, a, P_subset h (mem_P.2 (iff_of_true c rfl))]
  by_cases a : g ∈ F.embeddingsOver₂ (Qb.conj * τ)
  · have : B.inducedPlace g ∈ (Typ.flip F τ).conn := (B.placesOf_eq _).ge ⟨g, .inr a, rfl⟩
    simp [Z.Flip.type, Z.Base.type, mem_P, c, a, mt (mem_E_of_mem_embeddings h) c, this]
  · simp [Z.Flip.type, Z.Base.type, mem_P, c, a, mt (mem_E_of_mem_embeddings h) c]

end ArtinSoluble.C.Crit
