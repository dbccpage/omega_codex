import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.TorsionCount
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.CosetCount

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem torsion_exists_pow_smul_eq_zero_of_mem_range {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G] {n : Type} [Fintype n]
    (ι₀ : (n → ℚ_[l]) →+ G) (hker : ∀ x, ι₀ x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) :
    ∀ t ∈ ι₀.range, ∃ E : ℕ, l ^ E • t = 0 := by
  rintro t ⟨v, rfl⟩
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (∑ i, ‖v i‖) hl1
  refine ⟨E, ?_⟩
  rw [← map_nsmul, hker]
  intro i
  have hvi : ‖v i‖ ≤ ∑ i, ‖v i‖ :=
    Finset.single_le_sum (fun i _ => norm_nonneg (v i)) (Finset.mem_univ i)
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

theorem pow_smul_eq_zero_of_le₂ {G : Type} [AddCommGroup G] {l E E' : ℕ} {t : G} (h : l ^ E • t = 0)
    (hE : E ≤ E') : l ^ E' • t = 0 := by
  rw [← Nat.sub_add_cancel hE, pow_add, mul_smul, h, smul_zero]

theorem torsionCosetCover_fourth_lemma : BoD := by
  intro l _ G _ n _ ι₀ hker S j
  have htor := torsion_exists_pow_smul_eq_zero_of_mem_range ι₀ hker
  let C : Set (G ⧸ S) := {c | ∃ t ∈ ι₀.range, l ^ j • t ∈ S ∧ (QuotientAddGroup.mk t : G ⧸ S) = c}
  have hC : C.Finite := by
    by_contra hinf
    obtain ⟨P, -, hP⟩ := exists_finset_torsion_range_card_le ι₀ hker j
    obtain ⟨Cs, hCs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (P.card + 1)
    have hrep : ∀ c ∈ Cs, ∃ t ∈ ι₀.range, l ^ j • t ∈ S ∧ (QuotientAddGroup.mk t : G ⧸ S) = c :=
      fun c hc => hCs hc
    choose! rep hrepR hrepS hrepc using hrep
    have hexE : ∀ c ∈ Cs, ∃ E : ℕ, l ^ E • rep c = 0 := fun c hc => htor _ (hrepR c hc)
    choose! Ef hEf using hexE
    let E := j + ∑ c ∈ Cs, Ef c
    have hEc : ∀ c ∈ Cs, l ^ E • rep c = 0 := by
      intro c hc
      refine pow_smul_eq_zero_of_le₂ (hEf c hc) ?_
      have := Finset.single_le_sum (f := Ef) (fun _ _ => Nat.zero_le _) hc
      omega
    obtain ⟨PB, -, hPB⟩ := exists_finset_torsion_range_card_le ι₀ hker E
    let PE := PB.filter (fun x => x ∈ ι₀.range ∧ l ^ E • x = 0)
    have hmemPE : ∀ x, x ∈ PE ↔ x ∈ ι₀.range ∧ l ^ E • x = 0 := by
      intro x
      constructor
      · intro hx; exact (Finset.mem_filter.1 hx).2
      · intro hx; exact Finset.mem_filter.2 ⟨hPB x hx.1 hx.2, hx⟩
    let e := Cs.equivFin
    let tt : Fin Cs.card → G := fun i => rep (e.symm i).1
    have hle := le_card_of_incongruent_torsion S l j PE P ((hmemPE 0).2 ⟨ι₀.range.zero_mem, smul_zero _⟩)
      (fun x hx y hy => (hmemPE _).2 ⟨ι₀.range.add_mem ((hmemPE x).1 hx).1 ((hmemPE y).1 hy).1,
        by rw [smul_add, ((hmemPE x).1 hx).2, ((hmemPE y).1 hy).2, add_zero]⟩)
      (fun x hx y hy => (hmemPE _).2 ⟨ι₀.range.sub_mem ((hmemPE x).1 hx).1 ((hmemPE y).1 hy).1,
        by rw [smul_sub, ((hmemPE x).1 hx).2, ((hmemPE y).1 hy).2, sub_zero]⟩)
      (fun x hx hx0 => hP x ((hmemPE x).1 hx).1 hx0) tt
      (fun i => (hmemPE _).2 ⟨hrepR _ (e.symm i).2, hEc _ (e.symm i).2⟩)
      (fun i => hrepS _ (e.symm i).2)
      (fun i i' h => by
        have h1 : (QuotientAddGroup.mk (tt i) : G ⧸ S) = QuotientAddGroup.mk (tt i') :=
          (QuotientAddGroup.eq_iff_sub_mem).2 h
        have h2 : (e.symm i).1 = (e.symm i').1 := by
          rw [← hrepc _ (e.symm i).2, ← hrepc _ (e.symm i').2]
          exact h1
        exact e.symm.injective (Subtype.ext h2))
    omega
  refine ⟨hC.toFinset.image (fun c => Quotient.out c), ?_⟩
  intro t ht htS
  refine ⟨Quotient.out (QuotientAddGroup.mk t : G ⧸ S),
    Finset.mem_image.2 ⟨_, hC.mem_toFinset.2 ⟨t, ht, htS, rfl⟩, rfl⟩, ?_⟩
  exact (QuotientAddGroup.eq_iff_sub_mem).1 (Quotient.out_eq (QuotientAddGroup.mk t : G ⧸ S)).symm

end PadicSections.G.Mv
