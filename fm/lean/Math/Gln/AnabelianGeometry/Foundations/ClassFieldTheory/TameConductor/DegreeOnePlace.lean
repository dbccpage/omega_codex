import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.NoRationalPlace
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

theorem constantExtensionPlaceDegreeOne_valOne {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {t : Γ} {N : ℕ}
    (hN : 2 ≤ N) (ht0 : t ≠ 0) (ht : t ^ N = t) : t = 1 := by
  have h1 : t ^ (N - 1) = 1 := by
    have e : t * t ^ (N - 1) = t * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), ht]
    exact mul_left_cancel₀ ht0 e
  rcases lt_trichotomy t 1 with h | h | h
  · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h (by omega)))
  · exact h
  · exact absurd h1 (ne_of_gt (one_lt_pow₀ h (by omega)))

theorem constantExtensionPlaceDegreeOne_fixC {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    {W : ValuationSubring (HE.Cl K)} {F : HE.GK K} (hF : HE.FrobAt F W) {k : ℕ}
    (hN : Nat.card (IsLocalRing.ResidueField (HE.below W)) = p ^ k) (hk : 1 ≤ k)
    (c : HE.Cl K) (hc : c ^ (p ^ k) = c) : F c = c := by
  have hN2 : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hcW : c ∈ W := by
    by_cases h0 : c = 0
    · rw [h0]; exact W.zero_mem
    rw [← W.valuation_le_one_iff]
    have := constantExtensionPlaceDegreeOne_valOne hN2 ((W.valuation.ne_zero_iff).2 h0) (by rw [← map_pow, hc])
    exact this.le
  have hlt := hF.2 c hcW
  rw [hN, hc] at hlt
  have hd : (F c - c) ^ (p ^ k) = F c - c := by
    rw [sub_pow_char_pow, ← map_pow, hc]
  by_contra hne
  have hd0 : F c - c ≠ 0 := sub_ne_zero.2 hne
  have := constantExtensionPlaceDegreeOne_valOne hN2 ((W.valuation.ne_zero_iff).2 hd0) (by rw [← map_pow, hd])
  rw [this] at hlt
  exact lt_irrefl _ hlt


theorem primNDeg1_holds : ConstantExtensionPlaceDegreeOne := by
  intro p hp ka K _ _ _ _ _ hK f K1 hCE hfd ka1 _ _ _ _ hK1 hcard y hy x1 hox1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨s, -, hs⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (s : ℕ) := by rw [Nat.card_eq_fintype_card, hs]
  have hNp : Nat.card ka ^ f = p ^ ((s : ℕ) * f) := by rw [hq, ← pow_mul]
  have hk : 1 ≤ (s : ℕ) * f := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero s.ne_zero hCE.1.ne')
  have hN2 : 2 ≤ Nat.card ka ^ f := by
    rw [hNp]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨φ, hφ, -⟩ := galois_group_transport K K1 K1 (RingEquiv.refl K1)
  obtain ⟨W1, hbW1⟩ := FunctionFieldLFunctionRoots.liftEx_holds K1 x1.1
  have hW1 : W1 ≠ ⊤ := ne_top_of_below_ne_top₂ hbW1 x1.2.2
  have hWne : W1.comap φ.symm.toRingHom ≠ ⊤ := comap_symm_ne_top φ W1 hW1
  have hbW : HE.below (W1.comap φ.symm.toRingHom) = y.1 := by
    rw [← below_comap_algebraMap_eq_below_comap φ hφ W1, hbW1]; exact hox1
  obtain ⟨F, hF⟩ := FunctionFieldLFunctionRoots.frobEx_holds ka K hK _ hWne
  have hNW : Nat.card (IsLocalRing.ResidueField (HE.below (W1.comap φ.symm.toRingHom))) =
      p ^ ((s : ℕ) * f) := by
    rw [hbW, card_residueField_eq_card_pow_deg hp hK y, hy, hNp]
  have hFK1 : F ∈ K1.fixingSubgroup := (hCE.2 F).2 fun c hc =>
    constantExtensionPlaceDegreeOne_fixC hF hNW hk c (by rw [← hNp]; exact hc)
  have hmem : ∀ a : K1, ((a : HE.Cl K) ∈ W1.comap φ.symm.toRingHom ↔ a ∈ x1.1) := by
    intro a
    have e : φ.symm (a : HE.Cl K) = algebraMap K1 (HE.Cl K1) a := by
      rw [RingEquiv.symm_apply_eq, hφ]; rfl
    rw [ValuationSubring.mem_comap, ← hbW1]
    show φ.symm (a : HE.Cl K) ∈ W1 ↔ algebraMap K1 (HE.Cl K1) a ∈ W1
    rw [e]
  have hmax : ∀ b : x1.1, (W1.comap φ.symm.toRingHom).valuation ((b : K1) : HE.Cl K) < 1 →
      b ∈ IsLocalRing.maximalIdeal x1.1 := by
    intro b hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have hcW : ((c : K1) : HE.Cl K) ∈ W1.comap φ.symm.toRingHom := (hmem _).2 c.2
    rw [← ValuationSubring.valuation_le_one_iff] at hcW
    have h1 : ((b : K1) : HE.Cl K) * ((c : K1) : HE.Cl K) = 1 := by
      have := congrArg (fun z : x1.1 => ((z : K1) : HE.Cl K)) hc
      simpa using this
    have h2 := congrArg (W1.comap φ.symm.toRingHom).valuation h1
    rw [map_mul, map_one] at h2
    have h3 : (W1.comap φ.symm.toRingHom).valuation ((b : K1) : HE.Cl K) *
        (W1.comap φ.symm.toRingHom).valuation ((c : K1) : HE.Cl K) ≤
        (W1.comap φ.symm.toRingHom).valuation ((b : K1) : HE.Cl K) := mul_le_of_le_one_right' hcW
    rw [h2] at h3
    exact absurd (lt_of_le_of_lt h3 hb) (lt_irrefl _)
  have hfix : ∀ r : IsLocalRing.ResidueField x1.1, r ^ (Nat.card ka ^ f) = r := by
    intro r
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective r
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply hmax
    have hbW' : ((b : K1) : HE.Cl K) ∈ W1.comap φ.symm.toRingHom := (hmem _).2 b.2
    have h := hF.2 _ hbW'
    rw [hNW] at h
    have hFb : F ((b : K1) : HE.Cl K) = ((b : K1) : HE.Cl K) :=
      (IntermediateField.mem_fixingSubgroup_iff K1 F).1 hFK1 _ (b : K1).2
    rw [hFb] at h
    have e : (((b ^ (Nat.card ka ^ f) - b : x1.1) : K1) : HE.Cl K) =
        -(((b : K1) : HE.Cl K) - ((b : K1) : HE.Cl K) ^ (p ^ ((s : ℕ) * f))) := by
      rw [← hNp]; push_cast; ring
    rw [e, Valuation.map_neg]
    exact h
  have hcardle : Nat.card (IsLocalRing.ResidueField x1.1) ≤ Nat.card ka ^ f := by
    have hP : (Polynomial.X ^ (Nat.card ka ^ f) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField x1.1)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
    let S := (Polynomial.X ^ (Nat.card ka ^ f) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField x1.1)).roots.toFinset
    have hS : ∀ r, r ∈ S := by
      intro r
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        hfix r, sub_self]
    have h1 : Nat.card (IsLocalRing.ResidueField x1.1) ≤ Nat.card S :=
      Nat.card_le_card_of_injective (fun r => ⟨r, hS r⟩) (fun a b h => by simpa using h)
    rw [Nat.card_eq_finsetCard] at h1
    refine h1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)]
  have hd := card_residueField_eq_card_pow_deg hp hK1 x1
  rw [hd, hcard] at hcardle
  have hpos := place_deg_pos_of_isFunField hp hK1 x1
  have hle : x1.deg ≤ 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Nat.card ka ^ f)).1 (by rw [pow_one]; exact hcardle)
  omega

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
