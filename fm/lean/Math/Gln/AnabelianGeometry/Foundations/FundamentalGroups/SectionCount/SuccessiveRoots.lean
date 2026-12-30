import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.FieldStatement

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k : Type} [Field k]

def successiveRootChain (l : ℕ) (hl : 0 < l) [IsAlgClosed k] (ze : k) : ℕ → k
  | 0 => ze
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (successiveRootChain l hl ze n) hl)

theorem successiveRootChain_succ (l : ℕ) (hl : 0 < l) [IsAlgClosed k] (ze : k) (n : ℕ) :
    successiveRootChain l hl ze (n + 1) ^ l = successiveRootChain l hl ze n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (successiveRootChain l hl ze n) hl)

theorem successiveRootChain_prim (l : ℕ) (hp : l.Prime) [IsAlgClosed k] (ze : k)
    (hze : IsPrimitiveRoot ze l) (n : ℕ) :
    IsPrimitiveRoot (successiveRootChain l hp.pos ze n) (l ^ (n + 1)) := by
  have : Fact l.Prime := ⟨hp⟩
  induction n with
  | zero => simpa [successiveRootChain] using hze
  | succ n ih =>
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · rw [pow_succ', pow_mul, successiveRootChain_succ]
      exact ih.pow_ne_one_of_pos_of_lt (pow_pos hp.pos n).ne'
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n))
    · rw [pow_succ' l (n + 1), pow_mul, successiveRootChain_succ]
      exact ih.pow_eq_one

theorem exists_twRoots (l : ℕ) (hp : l.Prime) [IsAlgClosed k] (hl : (l : k) ≠ 0) :
    ∃ z : ℕ → k, twRoots k l z := by
  have : NeZero (l : k) := ⟨hl⟩
  obtain ⟨ze, hze⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l k) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne')
  rw [Polynomial.isRoot_cyclotomic_iff] at hze
  refine ⟨fun a => match a with | 0 => 1 | n + 1 => successiveRootChain l hp.pos ze n, ?_⟩
  intro a
  cases a with
  | zero => exact ⟨by simp, by simpa [successiveRootChain] using hze.pow_eq_one⟩
  | succ n => exact ⟨successiveRootChain_prim l hp ze hze n, successiveRootChain_succ l hp.pos ze n⟩

end

theorem exists_valuationSubring_comap_eq₈ {L T : Type} [Field L] [Field T] (f : L →+* T) (V : ValuationSubring L) :
    ∃ O : ValuationSubring T, O.comap f = V := by
  obtain ⟨O, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  refine ⟨O, ?_⟩
  ext b
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hb
    by_contra hbV
    have hb0 : b ≠ 0 := by rintro rfl; exact hbV V.zero_mem
    have hinv : b⁻¹ ∈ V := (V.mem_or_inv_mem b).resolve_left hbV
    have hnu : ¬ IsUnit (⟨b⁻¹, hinv⟩ : V) := by
      intro hu
      obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
      have : (b⁻¹ * c.1 : L) = 1 := congrArg Subtype.val hc
      have hcb : c.1 = b := by
        field_simp at this
        exact this
      exact hbV (hcb ▸ c.2)
    apply hnu
    apply hloc.map_nonunit
    refine isUnit_iff_exists_inv.mpr ⟨⟨f b, hb⟩, ?_⟩
    apply Subtype.ext
    simp [map_inv₀, hb0]
  · intro hb
    exact h ⟨b, hb⟩


end G

theorem cntPt_holds : PadicSections.G.rootsOfUnityAndPlacesExist := by
  intro k L A _ _ _ _ _ l h
  obtain ⟨hk, -, -, -, -, hp, hl, -⟩ := h
  refine ⟨G.exists_twRoots l hp hl, ?_⟩
  intro x
  obtain ⟨O, hO⟩ := G.exists_valuationSubring_comap_eq₈
    (algebraMap L (G.twT k L A l (insert x (∅ : Set (B.HPlace k L))))) x.1
  have hne : O ≠ ⊤ := by
    rintro rfl
    apply x.2.2
    rw [← hO]
    ext b
    simp [ValuationSubring.mem_comap]
  have hkO : ∀ c : k, algebraMap L (G.twT k L A l (insert x (∅ : Set (B.HPlace k L))))
      (algebraMap k L c) ∈ O := by
    intro c
    rw [← ValuationSubring.mem_comap, hO]
    exact x.2.1 c
  exact ⟨⟨O, hne, hkO⟩, hO⟩

end PadicSections
