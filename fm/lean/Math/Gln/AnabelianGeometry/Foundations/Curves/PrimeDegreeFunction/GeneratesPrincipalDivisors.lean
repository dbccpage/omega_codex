import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ThroughGivenPlace
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B V

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_reduced_principal_card_poles_eq (hF : IsFunField k F) : ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
    ∀ Z : Finset (HPlace k F), ∃ (R : HDiv k F) (S : Finset (HPlace k F)), R ∈ Prin k F ∧
      IsReducedDivisor₂ R ∧ (∀ V ∈ Z, R V = 0) ∧ S.card = d ∧ ∀ V, (R V = -1 ↔ V ∈ S) := by
  classical
  obtain ⟨⟨g, hg⟩, hunif, hdiv, -, hinf, -, -⟩ := CBaseT_base k F hF
  refine ⟨2 * g + 1, fun d hd Z => ?_⟩
  obtain ⟨t, hZt, hcard⟩ := Infinite.exists_superset_card_eq Z (Z.card + d) (by omega)
  set S := t \ Z with hSdef
  have hSc : S.card = d := by rw [hSdef, Finset.card_sdiff_of_subset hZt]; omega
  have hS : 2 * g ≤ S.card := by omega
  obtain ⟨x, hxS⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hSZ : ∀ V ∈ S, V ∉ Z := fun V hV => (Finset.mem_sdiff.1 hV).2
  obtain ⟨h0, hin, hout⟩ := exists_inL_not_inL_sub_single hF g hg S hS
  have h00 : h0 ≠ 0 := by
    rintro rfl
    exact hout x hxS fun V t _ => by rw [map_zero]; exact zero_le
  obtain ⟨H, hH⟩ := hdiv h0 h00
  obtain ⟨hpole, hreg⟩ := divisor_eq_neg_one_on_and_nonneg_off hunif hH hin hout
  have hdh := kaehlerDifferential_ne_zero_of_simple_pole hF hH (hpole x hxS)
  obtain ⟨T0, hT0⟩ := exists_finset_divisor_sub_const_le_one hF h0 hdh
  set T := T0 ∪ Z
  set Bs : Set k := {c | ∃ V ∈ T, V.1.valuation (h0 - algebraMap k F c) < 1}
  have hBf : Bs.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet
      fun V _ => (subsingleton_valuation_sub_const_lt_one V h0).finite) ?_
    rintro c ⟨V, hV, hc⟩
    exact Set.mem_biUnion hV hc
  obtain ⟨c, hc⟩ := hBf.infinite_compl.nonempty
  have hdd : KaehlerDifferential.D k F (h0 - algebraMap k F c) = KaehlerDifferential.D k F h0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hf0 : h0 - algebraMap k F c ≠ 0 := by
    intro e
    rw [e, map_zero] at hdd
    exact hdh hdd.symm
  obtain ⟨R, hR⟩ := hdiv _ hf0
  have hshift : ∀ V, (H V < 0 → R V = H V) ∧ (0 ≤ H V → 0 ≤ R V) := by
    intro V
    obtain ⟨s, hs⟩ := hunif V
    obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V s hs
    exact divisor_sub_const_of_neg_and_nonneg hφ hH c hR
  have hRS : ∀ P ∈ S, R P = -1 := fun P hP => by
    rw [(hshift P).1 (by rw [hpole P hP]; omega), hpole P hP]
  have hR0 : ∀ V, V ∉ S → 0 ≤ R V := fun V hV => (hshift V).2 (hreg V hV)
  have hRT : ∀ V ∈ T, R V ≤ 0 := by
    intro V hV
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := hunif V
    have e := hR V s hs
    have h1 : V.1.valuation (h0 - algebraMap k F c) ≤ V.1.valuation s ^ (1 : ℤ) := by
      rw [e]; exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V hs) hs.1).2 (by omega)
    rw [zpow_one] at h1
    exact hc ⟨V, hV, lt_of_le_of_lt h1 hs.1⟩
  have hR1 : ∀ V, V ∉ S → R V = 0 ∨ R V = 1 := by
    intro V hV
    have a := hR0 V hV
    by_cases hVT : V ∈ T0
    · have := hRT V (Finset.mem_union_left _ hVT); omega
    · have := hT0 V hVT c R hR; omega
  refine ⟨R, S, ⟨_, hf0, hR⟩, fun V => ?_, fun V hV => ?_, hSc, fun V => ⟨fun e => ?_, hRS V⟩⟩
  · by_cases hV : V ∈ S
    · exact Or.inr (Or.inl (hRS V hV))
    · rcases hR1 V hV with e | e
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  · have hVS : V ∉ S := fun h => hSZ V h hV
    have := hRT V (Finset.mem_union_right _ hV)
    have := hR0 V hVS
    omega
  · by_contra hV
    have := hR0 V hV
    omega

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def CoeffOnePart (X : HDiv k F) : HDiv k F :=
  X.mapRange (fun n => if n = 1 then (1 : ℤ) else 0) (by simp)

noncomputable def CoeffNegOnePart (X : HDiv k F) : HDiv k F :=
  X.mapRange (fun n => if n = -1 then (1 : ℤ) else 0) (by simp)

theorem coeffOnePart_apply (X : HDiv k F) (V : HPlace k F) :
    CoeffOnePart X V = if X V = 1 then 1 else 0 := by
  simp [CoeffOnePart, Finsupp.mapRange_apply]

theorem coeffNegOnePart_apply (X : HDiv k F) (V : HPlace k F) :
    CoeffNegOnePart X V = if X V = -1 then 1 else 0 := by
  simp [CoeffNegOnePart, Finsupp.mapRange_apply]

theorem eq_coeffOnePart_sub_coeffNegOnePart {X : HDiv k F} (hX : IsReducedDivisor₂ X) :
    X = CoeffOnePart X - CoeffNegOnePart X := by
  ext V
  rw [Finsupp.sub_apply, coeffOnePart_apply, coeffNegOnePart_apply]
  rcases hX V with e | e | e <;> simp [e]

theorem coeffOnePart_eq_zero_or_one (X : HDiv k F) (V : HPlace k F) :
    CoeffOnePart X V = 0 ∨ CoeffOnePart X V = 1 := by
  rw [coeffOnePart_apply]; split_ifs <;> simp

theorem coeffNegOnePart_eq_zero_or_one (X : HDiv k F) (V : HPlace k F) :
    CoeffNegOnePart X V = 0 ∨ CoeffNegOnePart X V = 1 := by
  rw [coeffNegOnePart_apply]; split_ifs <;> simp

theorem coeffOnePart_eq_zero_or_coeffNegOnePart_eq_zero (X : HDiv k F) (V : HPlace k F) :
    CoeffOnePart X V = 0 ∨ CoeffNegOnePart X V = 0 := by
  rw [coeffOnePart_apply, coeffNegOnePart_apply]
  by_cases h : X V = 1
  · right; rw [if_neg (by rw [h]; decide)]
  · left; rw [if_neg h]

theorem coeffNegOnePart_add {X Y : HDiv k F} (h : ∀ V, X V = 0 ∨ Y V = 0) :
    CoeffNegOnePart (X + Y) = CoeffNegOnePart X + CoeffNegOnePart Y := by
  ext V
  rw [Finsupp.add_apply, coeffNegOnePart_apply, coeffNegOnePart_apply, coeffNegOnePart_apply,
    Finsupp.add_apply]
  rcases h V with e | e <;> simp [e]

theorem reduced_divisor_add_of_disjoint {X Y : HDiv k F} (hX : IsReducedDivisor₂ X) (hY : IsReducedDivisor₂ Y)
    (h : ∀ V, X V = 0 ∨ Y V = 0) : IsReducedDivisor₂ (X + Y) := by
  intro V
  rw [Finsupp.add_apply]
  rcases h V with e | e
  · rw [e, zero_add]; exact hY V
  · rw [e, add_zero]; exact hX V

theorem coin_exists_eq_mul_add_mul_of_primes_of_le {r₁ r₂ : ℕ} (h₁ : r₁.Prime) (h₂ : r₂.Prime) (hne : r₁ ≠ r₂) (n : ℕ)
    (hn : r₁ * r₂ ≤ n) : ∃ a b : ℕ, n = a * r₁ + b * r₂ := by
  have := Fact.mk h₁
  have hr : (r₂ : ZMod r₁) ≠ 0 := by
    intro e
    rw [ZMod.natCast_eq_zero_iff] at e
    exact hne ((Nat.prime_dvd_prime_iff_eq h₁ h₂).1 e)
  set b := ((n : ZMod r₁) * (r₂ : ZMod r₁)⁻¹).val with hb
  have hblt : b < r₁ := ZMod.val_lt _
  have hcast : ((b * r₂ : ℕ) : ZMod r₁) = (n : ZMod r₁) := by
    rw [Nat.cast_mul, hb, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  have hle : b * r₂ ≤ n := le_trans (Nat.mul_le_mul_right _ hblt.le) hn
  have hmod : b * r₂ ≡ n [MOD r₁] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
  refine ⟨a, b, ?_⟩
  have := Nat.sub_add_cancel hle
  rw [ha] at this
  rw [← this]; ring

end

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

def PrimeDegreePrincipalDifferences (l : ℕ) : Set (HDiv k F) :=
  {X | ∃ (A B : HDiv k F) (m : ℕ), IsPrimeDegreePair l A B m ∧ X = A - B ∧ X ∈ Prin k F}

omit [IsAlgClosed k] in
theorem divisor_deg_add₉ (X Y : HDiv k F) : (X + Y).deg = X.deg + Y.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem coeffNegOnePart_E (X : HDiv k F) (S : Finset (HPlace k F)) (h : ∀ V, X V = -1 ↔ V ∈ S) :
    CoeffNegOnePart X = ReducedDivisorOfSupport S := by
  ext V
  rw [coeffNegOnePart_apply, reducedDivisorOfSupport_apply]
  by_cases hV : V ∈ S
  · rw [if_pos ((h V).2 hV), if_pos hV]
  · rw [if_neg (mt (h V).1 hV), if_neg hV]

theorem coeffNegOnePart_deg (hF : IsFunField k F) (X : HDiv k F) :
    ∃ n : ℕ, (CoeffNegOnePart X).deg = n := by
  classical
  refine ⟨(X.support.filter fun V => X V = -1).card, ?_⟩
  rw [coeffNegOnePart_E X _ (fun V => ?_), deg_reducedDivisorOfSupport hF]
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · intro e; exact ⟨by rw [e]; decide, e⟩
  · exact fun e => e.2

theorem mem_primeDegreePrincipalDifferences (hF : IsFunField k F) {l m : ℕ} (hm : m.Prime) (hml : m ≠ l)
    {X : HDiv k F} (hX : IsReducedDivisor₂ X) (hP : X ∈ Prin k F) (hd : (CoeffNegOnePart X).deg = m) :
    X ∈ PrimeDegreePrincipalDifferences l := by
  have h0 : X.deg = 0 := principalDivisorDegreeZeroAlgClosed_holds k F hF X hP
  have e : CoeffOnePart X = X + CoeffNegOnePart X := by
    have h := eq_coeffOnePart_sub_coeffNegOnePart hX
    rw [eq_sub_iff_add_eq] at h
    exact h.symm
  refine ⟨CoeffOnePart X, CoeffNegOnePart X, m, ⟨coeffOnePart_eq_zero_or_one X, coeffNegOnePart_eq_zero_or_one X,
    coeffOnePart_eq_zero_or_coeffNegOnePart_eq_zero X, ?_, hd, hm, hml⟩, eq_coeffOnePart_sub_coeffNegOnePart hX, hP⟩
  rw [e, divisor_deg_add₉, h0, hd, zero_add]

omit [IsAlgClosed k] in
theorem eq_zero_or_eq_zero_of_vanish_on_support {Y R : HDiv k F} (h : ∀ V ∈ Y.support, R V = 0) :
    ∀ V, Y V = 0 ∨ R V = 0 := by
  intro V
  by_cases hV : V ∈ Y.support
  · exact Or.inr (h V hV)
  · exact Or.inl (Finsupp.notMem_support_iff.1 hV)

theorem exists_mem_closure_primeDegree_deg_eq_mul (hF : IsFunField k F) {N : ℕ} (hN : ∀ d : ℕ, N ≤ d →
    ∀ Z : Finset (HPlace k F), ∃ (R : HDiv k F) (S : Finset (HPlace k F)), R ∈ Prin k F ∧
      IsReducedDivisor₂ R ∧ (∀ V ∈ Z, R V = 0) ∧ S.card = d ∧ ∀ V, (R V = -1 ↔ V ∈ S))
    {l r : ℕ} (hr : r.Prime) (hrl : r ≠ l) (hNr : N ≤ r) : ∀ (a : ℕ) (Z : Finset (HPlace k F)),
    ∃ Y : HDiv k F, Y ∈ AddSubgroup.closure (PrimeDegreePrincipalDifferences l) ∧ Y ∈ Prin k F ∧ IsReducedDivisor₂ Y ∧
      (∀ V ∈ Z, Y V = 0) ∧ (CoeffNegOnePart Y).deg = ((a * r : ℕ) : ℤ) := by
  intro a
  induction a with
  | zero =>
    intro Z
    have hn : CoeffNegOnePart (0 : HDiv k F) = 0 := by
      ext V; rw [coeffNegOnePart_apply]; simp
    refine ⟨0, zero_mem _, zero_mem _, fun V => Or.inr (Or.inr rfl), fun V _ => rfl, ?_⟩
    rw [hn]; simp [HDiv.deg]
  | succ a ih =>
    intro Z
    classical
    obtain ⟨Y, hYG, hYP, hYR, hYZ, hYd⟩ := ih Z
    obtain ⟨R, S, hRP, hRR, hRZ, hSc, hRS⟩ := hN r hNr (Z ∪ Y.support)
    have hdisj := eq_zero_or_eq_zero_of_vanish_on_support (fun V hV => hRZ V (Finset.mem_union_right _ hV))
    have hRd : (CoeffNegOnePart R).deg = r := by
      rw [coeffNegOnePart_E R S hRS, deg_reducedDivisorOfSupport hF, hSc]
    have hRG : R ∈ PrimeDegreePrincipalDifferences l := mem_primeDegreePrincipalDifferences hF hr hrl hRR hRP hRd
    refine ⟨Y + R, add_mem hYG (AddSubgroup.subset_closure hRG), add_mem hYP hRP,
      reduced_divisor_add_of_disjoint hYR hRR hdisj, fun V hV => ?_, ?_⟩
    · rw [Finsupp.add_apply, hYZ V hV, hRZ V (Finset.mem_union_left _ hV), add_zero]
    · rw [coeffNegOnePart_add hdisj, divisor_deg_add₉, hYd, hRd]
      push_cast; ring

end

theorem primeDegreesGenerate_holds : PrimeDegreesGenerate := by
  intro l hl k F _ _ _ _ hF D hDr hDP
  classical
  obtain ⟨N, hN⟩ := exists_reduced_principal_card_poles_eq hF
  obtain ⟨r₁, h1le, h1p⟩ := Nat.exists_infinite_primes (N + l + 1)
  obtain ⟨r₂, h2le, h2p⟩ := Nat.exists_infinite_primes (r₁ + 1)
  obtain ⟨d0, hd0⟩ := coeffNegOnePart_deg hF D
  obtain ⟨m, hmle, hmp⟩ := Nat.exists_infinite_primes (d0 + r₁ * r₂ + l + 1)
  obtain ⟨a, b, hab⟩ := coin_exists_eq_mul_add_mul_of_primes_of_le h1p h2p (by omega) (m - d0) (by omega)
  obtain ⟨Y1, h1G, h1P, h1R, h1Z, h1d⟩ :=
    exists_mem_closure_primeDegree_deg_eq_mul hF hN (l := l) h1p (by omega) (by omega) a D.support
  obtain ⟨Y2, h2G, h2P, h2R, h2Z, h2d⟩ :=
    exists_mem_closure_primeDegree_deg_eq_mul hF hN (l := l) h2p (by omega) (by omega) b (D.support ∪ Y1.support)
  have hd12 := eq_zero_or_eq_zero_of_vanish_on_support (fun V hV => h2Z V (Finset.mem_union_right _ hV))
  have hY : ∀ V ∈ D.support, (Y1 + Y2) V = 0 := fun V hV => by
    rw [Finsupp.add_apply, h1Z V hV, h2Z V (Finset.mem_union_left _ hV), add_zero]
  have hdD := eq_zero_or_eq_zero_of_vanish_on_support hY
  have hYR := reduced_divisor_add_of_disjoint h1R h2R hd12
  have hSum : D + (Y1 + Y2) ∈ PrimeDegreePrincipalDifferences l := by
    refine mem_primeDegreePrincipalDifferences hF hmp (by omega) (reduced_divisor_add_of_disjoint hDr hYR hdD)
      (add_mem hDP (add_mem h1P h2P)) ?_
    rw [coeffNegOnePart_add hdD, coeffNegOnePart_add hd12, divisor_deg_add₉, divisor_deg_add₉,
      hd0, h1d, h2d]
    have : d0 + (a * r₁ + b * r₂) = m := by omega
    rw [← this]; push_cast; ring
  have e : D = (D + (Y1 + Y2)) - (Y1 + Y2) := by abel
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure hSum) (add_mem h1G h2G)

end G
end PadicSections
