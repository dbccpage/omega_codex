import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.BaseFieldEquality
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineUnitCharacters
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem mem_H0 {g : Γ p} : g ∈ ArtinAllFieldsProofs.CrystallinePath.H0 p ↔ ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → g x = x := by
  constructor
  · intro h x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x (IntermediateField.subset_adjoin _ _ hx)
  · intro h
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    refine IntermediateField.adjoin_induction (p := fun y _ => g y = y) ℚ_[p] ?_ ?_ ?_ ?_ ?_ hx
    · exact fun y hy => h y hy
    · exact fun y => g.commutes y
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro a _ ha; rw [map_inv₀, ha]
    · intro a b _ _ ha hb; rw [map_mul, ha, hb]

theorem sq_sub_pos : 0 < p ^ 2 - 1 := by
  have := Nat.one_lt_pow (show 2 ≠ 0 by norm_num) (Fact.out : p.Prime).one_lt
  omega

theorem fix_root {g : Γ p} (h : g ∈ ArtinAllFieldsProofs.CrystallinePath.H0 p) {ζ : Qp p} (hζ : ζ ^ p ^ 2 = ζ) : g ζ = ζ := by
  by_cases h0 : ζ = 0
  · rw [h0, map_zero]
  · refine mem_H0.1 h ζ (mul_right_cancel₀ h0 ?_)
    have := (sq_sub_pos (p := p))
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hζ, one_mul]

theorem near_down {u v : Qp p} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k : ℕ, ‖u ^ p ^ k - v ^ p ^ k‖ < 1 → ‖u - v‖ < 1
  | 0, h => by simpa using h
  | k + 1, h => by
    refine near_down hu hv k (SemistableCompatibility.WeilGroupFrobeniusDegree.pth_near ?_ ?_ ?_)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
    · rwa [← pow_mul, ← pow_mul, ← pow_succ]

theorem deg_fix {g : Γ p} {b : ℕ} (hd : Deg g 0 b) {ζ : Qp p} (hζ : ζ ^ p ^ 2 = ζ) (hb : ζ ^ p ^ b = ζ) :
    g ζ = ζ := by
  have q1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) (Fact.out : p.Prime).one_lt
  have n1 := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 hζ
  by_contra hne
  have h2 : g ζ ^ p ^ 2 = g ζ := by rw [← map_pow, hζ]
  refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (by norm_num)) h2 hζ hne ?_
  refine near_down (by rwa [norm_gal]) n1 b ?_
  have := hd ζ n1
  rw [pow_zero, pow_one] at this
  rwa [hb]

theorem top_residueDegreeDvd_one : EichlerShimuraIwahori.ResidueFieldDegreeDivides (⊤ : Subgroup (Γ p)) 1 := by
  refine ⟨one_pos, fun x hx hn => ?_⟩
  have hb : x ∈ (⊥ : IntermediateField ℚ_[p] (Qp p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] (Qp p)), IntermediateField.mem_fixedField_iff]
    exact fun g _ => hx g trivial
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hb
  have ha : ‖a‖ ≤ 1 := by rwa [norm_algebraMap'] at hn
  let A : ℤ_[p] := ⟨a, ha⟩
  have e : PadicInt.toZMod (A ^ p - A) = 0 := by
    rw [map_sub, map_pow, ZMod.pow_card, sub_self]
  have e2 : A ^ p - A ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; exact e
  rw [pow_one, ← map_pow, ← map_sub, norm_algebraMap']
  exact PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 e2)

theorem exists_F1 : ∃ F : Γ p, Deg F 0 1 := by
  obtain ⟨g, -, hg⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex (H := (⊤ : Subgroup (Γ p))) isOpen_univ
    ⟨top_residueDegreeDvd_one (p := p), fun f' _ => one_dvd f'⟩
  exact ⟨g, hg⟩

theorem exists_F2 : ∃ F ∈ ArtinAllFieldsProofs.CrystallinePath.H0 p, Deg F 0 2 := by
  obtain ⟨F, hF⟩ := exists_F1 (p := p)
  have h2 : Deg (F ^ 2) 0 2 := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hF 2
  refine ⟨F ^ 2, mem_H0.2 fun x hx => deg_fix h2 ?_ ?_, h2⟩
  all_goals
    have := sq_sub_pos (p := p)
    rw [show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, hx, one_mul]

theorem two_dvd {H : Subgroup (Γ p)} (hH : H ≤ ArtinAllFieldsProofs.CrystallinePath.H0 p) {g : Γ p} (hg : g ∈ H) {f : ℕ}
    (hd : Deg g 0 f) : 2 ∣ f := by
  by_contra h
  obtain ⟨t, rfl⟩ : ∃ t, f = 2 * t + 1 := ⟨f / 2, by omega⟩
  have q1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) (Fact.out : p.Prime).one_lt
  have q1' : 1 < p ^ 1 := Nat.one_lt_pow (by norm_num) (Fact.out : p.Prime).one_lt
  have key : ∀ ζ : Qp p, ζ ^ p ^ 2 = ζ → ζ ^ p ^ 1 = ζ := by
    intro ζ hζ
    have n1 := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 hζ
    have a := hd ζ n1
    rw [fix_root (hH hg) hζ, pow_zero, pow_one] at a
    have it : ∀ s : ℕ, ζ ^ p ^ (2 * s) = ζ := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hζ]
    rw [pow_succ (p : ℕ), pow_mul, it] at a
    rw [pow_one]
    by_contra hne
    refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (by norm_num)) ?_ hζ hne a
    rw [← pow_mul, mul_comm, pow_mul, hζ]
  have sub : NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX p (p ^ 2) ⊆ NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX p (p ^ 1) := fun z hz =>
    (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1').2 (key z ((NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1).1 hz))
  have hc := Finset.card_le_card sub
  rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX q1 (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (by norm_num)), NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX q1' (SemistableCompatibility.FrobeniusElementResidueDegree.norm_q (by norm_num))] at hc
  exact absurd ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hc) (by norm_num)

open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L in
theorem fix_le {C : Const p} {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) : 𝒦.fixingSubgroup ≤ ArtinAllFieldsProofs.CrystallinePath.H0 p := by
  rw [ArtinAllFieldsProofs.CrystallinePath.H0, ArtinAllFieldsProofs.CrystallinePath.k0_eq C]
  exact IntermediateField.fixingSubgroup_le h

open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L in
theorem exists_coords_of_mem_quadraticField (C : Const p) {x : PadicAlgCl p} (hx : x ∈ UnramifiedQuadraticBase C) :
    ∃ a b : ℚ_[p], x = algebraMap ℚ_[p] _ a + algebraMap ℚ_[p] _ b * C.B.j C.B.root := by
  set r := C.B.j C.B.root with hr
  have hr2 : r * r = algebraMap ℚ_[p] _ (-(C.B.d₀ : ℚ_[p])) := by
    rw [hr, ← map_mul, ← sq, C.B.root_sq, map_neg, map_natCast, map_neg, map_natCast]
  have sub : ∀ y ∈ Algebra.adjoin ℚ_[p] {r}, ∃ a b : ℚ_[p], y = algebraMap ℚ_[p] _ a + algebraMap ℚ_[p] _ b * r := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact ⟨0, 1, by rw [Set.mem_singleton_iff.1 hy]; simp⟩
    | algebraMap a => exact ⟨a, 0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      refine ⟨a * a' + b * b' * (-(C.B.d₀ : ℚ_[p])), a * b' + b * a', ?_⟩
      simp only [map_add, map_mul]
      linear_combination (algebraMap ℚ_[p] (PadicAlgCl p) b * algebraMap ℚ_[p] (PadicAlgCl p) b') * hr2
  refine sub x ?_
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic r)]
  exact hx

open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L in
theorem norm_le_norm_prime_of_mem_quadraticField (C : Const p) {x : PadicAlgCl p} (hx : x ∈ UnramifiedQuadraticBase C) (h1 : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨a, b, rfl⟩ := exists_coords_of_mem_quadraticField C hx
  set r := C.B.j C.B.root with hr
  have hr2 : r ^ 2 = algebraMap ℚ_[p] _ (-(C.B.d₀ : ℚ_[p])) := by
    rw [hr, ← map_pow, C.B.root_sq, map_neg, map_natCast, map_neg, map_natCast]
  have rn : ‖r‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) (show (2 : ℕ) ≠ 0 by norm_num)).1 ?_
    rw [← norm_pow, hr2, norm_algebraMap', norm_neg]
    exact_mod_cast Padic.norm_int_le_one (p := p) (C.B.d₀ : ℤ)
  by_contra hlt
  push Not at hlt
  have pq : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  by_cases hab : a = 0 ∧ b = 0
  · rw [hab.1, hab.2] at hlt; simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  obtain ⟨m, hm0, hma, hmb, hm⟩ : ∃ m : ℚ_[p], m ≠ 0 ∧ ‖a‖ ≤ ‖m‖ ∧ ‖b‖ ≤ ‖m‖ ∧ (m = a ∨ m = b) := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · exact ⟨b, fun e => hab ⟨norm_eq_zero.1 (le_antisymm (by rw [e, norm_zero] at h; exact h) (norm_nonneg _)), e⟩, h, le_rfl, .inr rfl⟩
    · exact ⟨a, fun e => hab ⟨e, norm_eq_zero.1 (le_antisymm (by rw [e, norm_zero] at h; exact h) (norm_nonneg _))⟩, le_rfl, h, .inl rfl⟩
  have mpos : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hA : ‖a / m‖ ≤ 1 := by rw [norm_div, div_le_one mpos]; exact hma
  have hB : ‖b / m‖ ≤ 1 := by rw [norm_div, div_le_one mpos]; exact hmb
  set y := algebraMap ℚ_[p] (PadicAlgCl p) (a / m) + algebraMap ℚ_[p] _ (b / m) * r with hy
  have ey : algebraMap ℚ_[p] _ a + algebraMap ℚ_[p] _ b * r = algebraMap ℚ_[p] (PadicAlgCl p) m * y := by
    have hm' : algebraMap ℚ_[p] (PadicAlgCl p) m ≠ 0 := by simpa using hm0
    rw [hy, map_div₀, map_div₀]; field_simp
  set z := algebraMap ℚ_[p] (PadicAlgCl p) (a / m) - algebraMap ℚ_[p] _ (b / m) * r with hz
  have zn : ‖z‖ ≤ 1 := by
    rw [hz, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_algebraMap']) ?_)
    rw [norm_neg, norm_mul, norm_algebraMap']; exact mul_le_one₀ hB (norm_nonneg _) rn
  set A : ℤ_[p] := ⟨a / m, hA⟩ with hAd
  set B : ℤ_[p] := ⟨b / m, hB⟩ with hBd
  have yz : y * z = algebraMap ℚ_[p] _ ((A * A + (C.B.d₀ : ℤ_[p]) * (B * B) : ℤ_[p]) : ℚ_[p]) := by
    rw [hy, hz, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_natCast, hAd, hBd]
    simp only [map_add, map_mul, map_natCast]
    have e2 : r ^ 2 = -(C.B.d₀ : PadicAlgCl p) := by rw [hr2, map_neg, map_natCast]
    linear_combination (-(algebraMap ℚ_[p] (PadicAlgCl p) (b / m)) ^ 2) * e2
  have unit : PadicInt.toZMod (A * A + (C.B.d₀ : ℤ_[p]) * (B * B)) ≠ 0 := by
    intro h0
    rw [map_add, map_mul, map_mul, map_mul, map_natCast] at h0
    by_cases hB0 : PadicInt.toZMod B = 0
    · have hA0 : PadicInt.toZMod A = 0 := by rw [hB0] at h0; simpa using h0
      have one : (A : ℚ_[p]) = 1 ∨ (B : ℚ_[p]) = 1 := by
        rcases hm with rfl | rfl
        · exact .inl (div_self hm0)
        · exact .inr (div_self hm0)
      rcases one with h | h
      · rw [show A = 1 from Subtype.ext h, map_one] at hA0; exact one_ne_zero hA0
      · rw [show B = 1 from Subtype.ext h, map_one] at hB0; exact one_ne_zero hB0
    · refine C.B.inert ⟨PadicInt.toZMod A / PadicInt.toZMod B, ?_⟩
      field_simp
      linear_combination (-1 : ZMod p) * h0
  have yzn : ‖y * z‖ = 1 := by
    rw [yz, norm_algebraMap', ← PadicInt.norm_def]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hl => unit ?_)
    have : A * A + (C.B.d₀ : ℤ_[p]) * (B * B) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 hl)
    rwa [← PadicInt.ker_toZMod] at this
  have y1 : 1 ≤ ‖y‖ := by
    rw [← yzn, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) zn
  have y2 : ‖y‖ ≤ 1 := by
    rw [hy]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_algebraMap']) ?_)
    rw [norm_mul, norm_algebraMap']; exact mul_le_one₀ hB (norm_nonneg _) rn
  rw [ey, norm_mul, le_antisymm y2 y1, mul_one, norm_algebraMap'] at h1 hlt
  rw [pq, Padic.norm_p] at hlt
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ‖m‖ = (p : ℝ) ^ n := ⟨_, Padic.norm_eq_zpow_neg_valuation hm0⟩
  rw [hn] at h1 hlt
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← zpow_neg_one, zpow_lt_zpow_iff_right₀ p1] at hlt
  rw [zpow_lt_one_iff_right₀ p1] at h1
  omega

open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L in
theorem k0_pow (C : Const p) {x : Qp p} (hx : x ∈ ArtinAllFieldsProofs.CrystallinePath.K0 p) (h1 : ‖x‖ = 1) :
    ‖x ^ (p ^ 2 - 1) - 1‖ ≤ ‖(p : Qp p)‖ := by
  obtain ⟨F, hF, hd⟩ := exists_F2 (p := p)
  have h := hd x h1.le
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hF x hx, pow_zero, pow_one] at h
  have hlt : ‖x ^ (p ^ 2 - 1) - 1‖ < 1 := by
    have := sq_sub_pos (p := p)
    rwa [show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, ← sub_one_mul, norm_mul, h1, mul_one] at h
  refine norm_le_norm_prime_of_mem_quadraticField C ?_ hlt
  rw [← ArtinAllFieldsProofs.CrystallinePath.k0_eq C]
  exact sub_mem (pow_mem hx _) (one_mem _)

end ArtinAllFieldsProofs.CrystallineUnitCharacters
