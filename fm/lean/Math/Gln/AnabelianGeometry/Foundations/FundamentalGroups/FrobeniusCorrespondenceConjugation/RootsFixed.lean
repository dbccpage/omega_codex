import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.LevelSubgroupOpen

noncomputable section

namespace PadicSections
namespace G
namespace LevelFieldFixedOffFinite

open HE ConstantsValuationRigidity PartnerConstantSubfield

variable {p : ℕ} [hp : Fact p.Prime]

def fixSub {K : Type} [Field K] (D : Datum K) (g : GK K) : Subfield D.Om where
  carrier := {z | g • z = z}
  zero_mem' := smul_zero g
  one_mem' := smul_one g
  add_mem' := fun {a b} ha hb => by
    show g • (a + b) = a + b
    rw [smul_add, ha, hb]
  mul_mem' := fun {a b} ha hb => by
    show g • (a * b) = a * b
    rw [smul_mul', ha, hb]
  neg_mem' := fun {a} ha => by
    show g • (-a) = -a
    rw [smul_neg, ha]
  inv_mem' := fun a ha => by
    show g • a⁻¹ = a⁻¹
    rw [smul_inv'', ha]

theorem ev_root_inj {K : Type} [Field K] [CharP (Cl K) p] (l : ℕ) (hl : l.Prime) (hpl : p ≠ l)
    (D : Datum K) (i : ℕ) (u : ValuationSubring (Cl K)) (h1 : D.ev i u 1 = 1)
    (hr : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y)
    (b : ℕ) (ω : D.Om) (hω : ω ∈ D.R i) (hωb : ω ^ (l ^ b) = 1) (hev : D.ev i u ω = 1) :
    ω = 1 := by
  by_contra hne
  have hex : ∃ k, ω ^ (l ^ k) = 1 := ⟨b, hωb⟩
  classical
  let k := Nat.find hex
  have hk : ω ^ (l ^ k) = 1 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    have : ω ^ (l ^ k) = 1 := hk
    rw [h0, pow_zero, pow_one] at this
    exact hne this
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  let η := ω ^ (l ^ k')
  have hη1 : η ≠ 1 := by
    intro h
    have := Nat.find_min hex (show k' < k by omega)
    exact this h
  have hηl : η ^ l = 1 := by
    show (ω ^ (l ^ k')) ^ l = 1
    rw [← pow_mul, ← pow_succ, show k' + 1 = k from hk'.symm]; exact hk
  have hmulR : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x * y) = D.ev i u x * D.ev i u y :=
    fun x hx y hy => (hr x hx y hy).2
  have hRm : ∀ x ∈ (D.R i : Set D.Om), ∀ y ∈ (D.R i : Set D.Om), x * y ∈ (D.R i : Set D.Om) :=
    fun x hx y hy => (D.R i).mul_mem hx hy
  have hpowR := fun (y : D.Om) (hy : y ∈ (D.R i : Set D.Om)) (n : ℕ) =>
    j_pow (D.ev i u) (D.R i).one_mem hRm h1 hmulR hy n
  have hηR : η ∈ D.R i := (hpowR ω hω _).1
  have hevη : D.ev i u η = 1 := by rw [(hpowR ω hω _).2, hev, one_pow]
  have hev0 : D.ev i u 0 = 0 := by
    have := (hr 0 (D.R i).zero_mem 0 (D.R i).zero_mem).1
    rw [add_zero] at this
    have h2 : D.ev i u 0 + D.ev i u 0 = D.ev i u 0 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range n, η ^ j) ∈ D.R i ∧
      D.ev i u (∑ j ∈ Finset.range n, η ^ j) = (n : Cl K) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [(D.R i).zero_mem], by simp [hev0]⟩
    | succ n ih =>
      have hηn := hpowR η hηR n
      refine ⟨by rw [Finset.sum_range_succ]; exact (D.R i).add_mem ih.1 hηn.1, ?_⟩
      rw [Finset.sum_range_succ, (hr _ ih.1 _ hηn.1).1, ih.2, hηn.2, hevη, one_pow]
      push_cast; ring
  have hgeom : (∑ j ∈ Finset.range l, η ^ j) = 0 := by
    have := mul_geom_sum η l
    rw [hηl, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hη1)
  have hl0 : (l : Cl K) = 0 := by
    rw [← (hsum l).2, hgeom, hev0]
  have hdvd : p ∣ l := (CharP.cast_eq_zero_iff (Cl K) p l).mp hl0
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp hdvd)

theorem rootsFix_holds : LevelZeroConjugationFacts.DecompositionFixesLevelField := by
  intro p l _ K _ _ D hl hpl hOm hEv m b
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  obtain ⟨hmonoR, hcovR, -, -, hAA⟩ := hEv
  classical
  have hlb : 0 < l ^ b := pow_pos hl.pos b
  have hμ : {x : D.Om | x ^ (l ^ b) = 1}.Finite :=
    (Polynomial.nthRoots (l ^ b) (1 : D.Om)).toFinset.finite_toSet.subset (by
      intro x hx; simp [(Polynomial.mem_nthRoots hlb).mpr hx])
  obtain ⟨i0, hi0⟩ := LevelGroupOpen.exists_R D hmonoR hcovR _ hμ
  obtain ⟨S, hSfin, hS⟩ := hAA i0
  refine ⟨S, hSfin, fun u hu hus g hg hact z hz => ?_⟩
  obtain ⟨h1, hr, -, -, heq⟩ := hS u hu hus
  have hgK : g ∈ (D.Km m).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hg
  have hle : LevelCompositumField l D m b ≤ fixSub D g := by
    unfold LevelCompositumField rootsField
    refine sup_le (fun x hx => hOm.2.2.2.2.2.2.2.2.1 m g hgK x hx) ?_
    rw [Subfield.closure_le]
    intro ζ hζ
    have hζ' : ζ ^ (l ^ b) = 1 := hζ
    show g • ζ = ζ
    have hgζ : (g • ζ) ^ (l ^ b) = 1 := by rw [← smul_pow', hζ', smul_one]
    have hζR := hi0 ζ hζ'
    have hgζR := hi0 (g • ζ) hgζ
    have hmulR : ∀ x ∈ D.R i0, ∀ y ∈ D.R i0, D.ev i0 u (x * y) = D.ev i0 u x * D.ev i0 u y :=
      fun x hx y hy => (hr x hx y hy).2
    have hRm : ∀ x ∈ (D.R i0 : Set D.Om), ∀ y ∈ (D.R i0 : Set D.Om),
        x * y ∈ (D.R i0 : Set D.Om) := fun x hx y hy => (D.R i0).mul_mem hx hy
    have hevζ : D.ev i0 u ζ ^ (l ^ b) = 1 := by
      rw [← (j_pow (D.ev i0 u) (D.R i0).one_mem hRm h1 hmulR hζR _).2, hζ', h1]
    have hmem : D.ev i0 u ζ ∈ D.Km m ⊔ adjRoots (K := K) l b :=
      (le_sup_right : adjRoots (K := K) l b ≤ _) (IntermediateField.subset_adjoin K _ hevζ)
    have hfixev : g (D.ev i0 u ζ) = D.ev i0 u ζ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ hmem
    have hevg : D.ev i0 u (g • ζ) = D.ev i0 u ζ := by
      have := heq g ζ hζR
      rw [hact] at this
      rw [this, hfixev]
    let c := ζ ^ (l ^ b - 1)
    have hc1 : ζ * c = 1 := by
      show ζ * ζ ^ (l ^ b - 1) = 1
      rw [← pow_succ', Nat.sub_add_cancel hlb, hζ']
    have hcR : c ∈ D.R i0 := (j_pow (D.ev i0 u) (D.R i0).one_mem hRm h1 hmulR hζR _).1
    have hω : (g • ζ) * c = 1 := by
      refine ev_root_inj (p := p) l hl hpl D i0 u h1 hr b _ ((D.R i0).mul_mem hgζR hcR) ?_ ?_
      · rw [mul_pow, hgζ, one_mul]
        show (ζ ^ (l ^ b - 1)) ^ (l ^ b) = 1
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ', one_pow]
      · rw [hmulR _ hgζR _ hcR, hevg, ← hmulR _ hζR _ hcR, hc1, h1]
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc1; exact zero_ne_one hc1
    exact mul_right_cancel₀ hc0 (hω.trans hc1.symm)
  exact hle hz

end LevelFieldFixedOffFinite
end G
end PadicSections

end
