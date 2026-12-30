import Mathlib
open scoped Matrix Classical
open Matrix
noncomputable section
namespace TotallyRealModularity.D.c
variable {k : Type} [Field k] {K : Subfield k}
abbrev M2 (k : Type) [Field k] : Type := GL (Fin 2) k
theorem det_ne (g : M2 k) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem det_mem {g : Matrix (Fin 2) (Fin 2) k} (h : ∀ i j, g i j ∈ K) : g.det ∈ K := by
  rw [det_fin_two]
  exact sub_mem (mul_mem (h _ _) (h _ _)) (mul_mem (h _ _) (h _ _))
theorem mul_ent {a b : Matrix (Fin 2) (Fin 2) k} (ha : ∀ i j, a i j ∈ K) (hb : ∀ i j, b i j ∈ K) (i j) :
    (a * b) i j ∈ K := by
  rw [Matrix.mul_apply]
  exact sum_mem fun x _ => mul_mem (ha _ _) (hb _ _)
def GLTwoOverSubfield (K : Subfield k) : Subgroup (M2 k) where
  carrier := {g | ∀ i j, g.val i j ∈ K}
  one_mem' i j := by
    rw [Units.val_one, one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  mul_mem' ha hb := mul_ent ha hb
  inv_mem' {g} h i j := by
    rw [Matrix.coe_units_inv, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_fin_two]
    refine mul_mem (inv_mem (det_mem h)) ?_
    fin_cases i <;> fin_cases j <;> simp [h _ _]
theorem det_inv (g : M2 k) : (g⁻¹).val.det = (g.val.det)⁻¹ := by
  rw [Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
def SLTwoOverSubfield (K : Subfield k) : Subgroup (M2 k) where
  carrier := {g | g ∈ GLTwoOverSubfield K ∧ g.val.det = 1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by rw [Units.val_mul, det_mul, ha.2, hb.2, one_mul]⟩
  inv_mem' h := ⟨inv_mem h.1, by rw [det_inv, h.2, inv_one]⟩
instance finite_slTwoOverSubfield [Finite K] : Finite (SLTwoOverSubfield K) :=
  Finite.of_injective (fun (g : SLTwoOverSubfield K) i j => (⟨g.1.val i j, g.2.1 i j⟩ : K)) fun _ _ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun e i) j)))
theorem act_mem {a b x : M2 k} (ha : a ∈ GLTwoOverSubfield K) (hb : b ∈ GLTwoOverSubfield K) (d : a.val.det = b.val.det) (hx : x ∈ SLTwoOverSubfield K) :
    a * x * b⁻¹ ∈ SLTwoOverSubfield K :=
  ⟨mul_mem (mul_mem ha hx.1) (inv_mem hb), by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, det_inv, hx.2, d, mul_one, mul_inv_cancel₀ (det_ne b)]⟩
theorem ent {a b c d : k} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) (i j) : !![a, b; c, d] i j ∈ K := by
  fin_cases i <;> fin_cases j <;> assumption
def mk (a b c d : k) (h : a * d - b * c ≠ 0) : M2 k :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])
theorem mk_val (a b c d : k) (h) : (mk a b c d h).val = !![a, b; c, d] := rfl
theorem swp (h2 : (2 : k) ≠ 0) {A : M2 k} (hA : A ∈ GLTwoOverSubfield K) (s : A * A = 1) (d : A.val.det = -1) :
    ∃ P ∈ SLTwoOverSubfield K, A * P = P * mk 0 1 1 0 (by simp) := by
  have s' : A.val * A.val = 1 := congrArg Units.val s
  have a := congrFun (congrFun s' 0) 0
  have b := congrFun (congrFun s' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
  rw [det_fin_two] at d
  have t : A.val 1 1 = -A.val 0 0 :=
    eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination a + b + 2 * d))
  have key : ∀ x y : k, x ∈ K → y ∈ K → x * (A.val 1 0 * x + A.val 1 1 * y) - (A.val 0 0 * x + A.val 0 1 * y) * y ≠ 0 →
      ∃ P ∈ SLTwoOverSubfield K, A * P = P * mk 0 1 1 0 (by simp) := by
    intro x y hx hy h
    have m1 := add_mem (mul_mem (hA 0 0) hx) (mul_mem (hA 0 1) hy)
    have m2 := add_mem (mul_mem (hA 1 0) hx) (mul_mem (hA 1 1) hy)
    set D := x * (A.val 1 0 * x + A.val 1 1 * y) - (A.val 0 0 * x + A.val 0 1 * y) * y with hD
    have mD : D ∈ K := sub_mem (mul_mem hx m2) (mul_mem m1 hy)
    have two : (2 : k) ∈ K := by exact_mod_cast natCast_mem K 2
    have mu : (D⁻¹ + 1) / 2 ∈ K := div_mem (add_mem (inv_mem mD) (one_mem _)) two
    have mv : (D⁻¹ - 1) / 2 ∈ K := div_mem (sub_mem (inv_mem mD) (one_mem _)) two
    have e : ((D⁻¹ + 1) / 2) * ((D⁻¹ + 1) / 2) - ((D⁻¹ - 1) / 2) * ((D⁻¹ - 1) / 2) = D⁻¹ := by
      field_simp; ring
    generalize (D⁻¹ + 1) / 2 = u at mu e
    generalize (D⁻¹ - 1) / 2 = v at mv e
    refine ⟨mk x _ y _ h * mk u v v u (e ▸ inv_ne_zero h), ⟨mul_mem (ent hx m1 hy m2) (ent mu mv mv mu), ?_⟩, ?_⟩
    · rw [Units.val_mul, det_mul, mk_val, mk_val, det_fin_two_of, det_fin_two_of, e, mul_inv_cancel₀ h]
    · have e1 : A * mk x _ y _ h = mk x _ y _ h * mk 0 1 1 0 (by simp) := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        rw [t] at b
        fin_cases i <;> fin_cases j <;> simp [mk_val, Matrix.mul_apply, Fin.sum_univ_two, t]
        · linear_combination x * a
        · linear_combination y * b
      have e2 : mk (0 : k) 1 1 0 (by simp) * mk u v v u (e ▸ inv_ne_zero h) =
          mk u v v u (e ▸ inv_ne_zero h) * mk 0 1 1 0 (by simp) := Units.ext (by simp [mk_val])
      rw [← mul_assoc, e1, mul_assoc, e2, mul_assoc]
  by_cases c1 : A.val 1 0 = 0
  · by_cases c2 : A.val 0 1 = 0
    · refine key 1 1 (one_mem _) (one_mem _) fun z => ?_
      rw [c1, c2, t] at z
      have : A.val 0 0 = 0 := (mul_eq_zero.1 (show 2 * A.val 0 0 = 0 by linear_combination -z)).resolve_left h2
      rw [this, c1] at a
      simp at a
    · exact key 0 1 (zero_mem _) (one_mem _) (by simpa using c2)
  · exact key 1 0 (one_mem _) (zero_mem _) (by simpa using c1)
theorem inv_conj (h2 : (2 : k) ≠ 0) {A B : M2 k} (hA : A ∈ GLTwoOverSubfield K) (hB : B ∈ GLTwoOverSubfield K) (s : A * A = 1) (s' : B * B = 1)
    (d : A.val.det = -1) (d' : B.val.det = -1) : ∃ x ∈ SLTwoOverSubfield K, A * x * B⁻¹ = x := by
  obtain ⟨P, hP, e⟩ := swp h2 hA s d
  obtain ⟨Q, hQ, e'⟩ := swp h2 hB s' d'
  refine ⟨P * Q⁻¹, mul_mem hP (inv_mem hQ), ?_⟩
  rw [← mul_assoc, e, eq_mul_inv_of_mul_eq e']
  group
theorem ord_lt [Finite K] {l : ℕ} (h : Nat.card K ^ 2 < l) {s : M2 k} (hs : s ∈ GLTwoOverSubfield K) :
    ∃ d, 0 < d ∧ d < l ∧ s ^ d = 1 := by
  have ch : s.val * s.val = s.val.trace • s.val - s.val.det • (1 : Matrix (Fin 2) (Fin 2) k) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  have tm : s.val.trace ∈ K := by rw [trace_fin_two]; exact add_mem (hs _ _) (hs _ _)
  have ex : ∀ n : ℕ, ∃ p : K × K, (s ^ n).val = (p.1 : k) • (1 : Matrix (Fin 2) (Fin 2) k) + (p.2 : k) • s.val := by
    intro n
    induction n with
    | zero => exact ⟨(1, 0), by simp⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨(-(p.2 * ⟨_, det_mem hs⟩), p.1 + p.2 * ⟨_, tm⟩), ?_⟩
      rw [pow_succ, Units.val_mul, hp, add_mul, smul_mul_assoc, smul_mul_assoc, ch, one_mul]
      push_cast
      module
  choose f hf using ex
  have := Fintype.ofFinite K
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin l => f i) (by
    rwa [Fintype.card_prod, Fintype.card_fin, ← sq, ← Nat.card_eq_fintype_card])
  have e' : s ^ i.val = s ^ j.val := Units.ext (by rw [hf, hf, e])
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm e'.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
  have lt' : i.val < j.val := lt
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  rw [pow_sub _ lt'.le, e', mul_inv_cancel]
theorem up_pow (x : k) (n : ℕ) : mk 1 x 0 1 (by simp) ^ n = mk 1 (n * x) 0 1 (by simp) := by
  induction n with
  | zero => exact Units.ext (by simp [mk_val, one_fin_two])
  | succ n ih => rw [pow_succ, ih]; exact Units.ext (by simp [mk_val]; ring)
theorem lo_pow (x : k) (n : ℕ) : mk 1 0 x 1 (by simp) ^ n = mk 1 0 (n * x) 1 (by simp) := by
  induction n with
  | zero => exact Units.ext (by simp [mk_val, one_fin_two])
  | succ n ih => rw [pow_succ, ih]; exact Units.ext (by simp [mk_val]; ring)
theorem gen_le {l : ℕ} (hl : (l : k) = 0) (N : Subgroup (M2 k)) (h : ∀ u ∈ SLTwoOverSubfield K, u ^ l = 1 → u ∈ N) : SLTwoOverSubfield K ≤ N := by
  have up : ∀ x ∈ K, mk 1 x 0 1 (by simp) ∈ N := fun x hx =>
    h _ ⟨ent (one_mem _) hx (zero_mem _) (one_mem _), by simp [mk_val]⟩
      (by rw [up_pow]; exact Units.ext (by simp [mk_val, hl, one_fin_two]))
  have lo : ∀ x ∈ K, mk 1 0 x 1 (by simp) ∈ SLTwoOverSubfield K ∧ mk 1 0 x 1 (by simp) ∈ N := fun x hx => by
    have : mk 1 0 x 1 (by simp) ∈ SLTwoOverSubfield K := ⟨ent (one_mem _) (zero_mem _) hx (one_mem _), by simp [mk_val]⟩
    exact ⟨this, h _ this (by rw [lo_pow]; exact Units.ext (by simp [mk_val, hl, one_fin_two]))⟩
  have key : ∀ s ∈ SLTwoOverSubfield K, s.val 1 0 ≠ 0 → s ∈ N := fun s hs c => by
    have d := hs.2
    rw [det_fin_two] at d
    have := mul_mem (mul_mem (up _ (div_mem (sub_mem (hs.1 0 0) (one_mem _)) (hs.1 1 0))) (lo _ (hs.1 1 0)).2)
      (up _ (div_mem (sub_mem (hs.1 1 1) (one_mem _)) (hs.1 1 0)))
    convert this using 1
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [mk_val, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · ring
    · linear_combination -d
    · ring
  intro s hs
  by_cases c : s.val 1 0 = 0
  · have := key _ (mul_mem (lo 1 (one_mem _)).1 hs) (by
      have d := det_ne s
      rw [det_fin_two, c] at d
      simp [mk_val, Matrix.mul_apply, Fin.sum_univ_two, c]
      intro z
      simp [z] at d)
    exact (N.mul_mem_cancel_left (lo 1 (one_mem _)).2).1 this
  · exact key s hs c
theorem goursat_SLTwoOverSubfield {H : Type} [Group H] {k' : Type} [Field k'] {K' : Subfield k'} [Finite K] {l : ℕ} (lp : l.Prime)
    (hl : (l : k') = 0) (h : Nat.card K ^ 2 < l) (U : Subgroup H) (A : H →* M2 k) (A' : H →* M2 k')
    (r : ∀ g ∈ U, A g ∈ GLTwoOverSubfield K) (r' : ∀ g ∈ U, A' g ∈ SLTwoOverSubfield K') (s : ∀ x ∈ SLTwoOverSubfield K, ∃ g ∈ U, A g = x)
    (s' : ∀ x ∈ SLTwoOverSubfield K', ∃ g ∈ U, A' g = x) : ∀ x ∈ SLTwoOverSubfield K, ∀ y ∈ SLTwoOverSubfield K', ∃ g ∈ U, A g = x ∧ A' g = y := by
  have le : SLTwoOverSubfield K' ≤ (U ⊓ A.ker).map A' := gen_le hl _ fun u hu ul => by
    obtain ⟨g, hg, rfl⟩ := s' u hu
    obtain ⟨d, d0, dl, hd⟩ := ord_lt h (r g hg)
    have co : Nat.Coprime d l := (Nat.coprime_of_lt_prime d0.ne' dl lp).symm
    obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime co lp.one_lt
    refine ⟨g ^ (d * e), ⟨pow_mem hg _, ?_⟩, ?_⟩
    · show A _ = 1
      rw [map_pow, pow_mul, hd, one_pow]
    · rw [map_pow, ← Nat.div_add_mod (d * e) l, he, pow_add, pow_mul, ul, one_pow, one_mul, pow_one]
  intro x hx y hy
  obtain ⟨g, hg, rfl⟩ := s x hx
  obtain ⟨g', ⟨h1, h2⟩, e⟩ := le (mul_mem hy (inv_mem (r' g hg)))
  refine ⟨g' * g, mul_mem h1 hg, ?_, ?_⟩
  · rw [map_mul, show A g' = 1 from h2, one_mul]
  · rw [map_mul, e, inv_mul_cancel_right]
def IterateFrobeniusFixedField (k : Type) [Field k] (p f : ℕ) [Fact p.Prime] [CharP k p] : Subfield k :=
  RingHom.eqLocusField (iterateFrobenius k p f) (RingHom.id k)
theorem mem_iterateFrobeniusFixedField {p f : ℕ} [Fact p.Prime] [CharP k p] {x : k} : x ∈ IterateFrobeniusFixedField k p f ↔ x ^ p ^ f = x := Iff.rfl
theorem finite_Fq_and_card_le_pow {p f : ℕ} [Fact p.Prime] [CharP k p] (h : 0 < f) :
    Finite (IterateFrobeniusFixedField k p f) ∧ Nat.card (IterateFrobeniusFixedField k p f) ≤ p ^ f := by
  have lt : 1 < p ^ f := Nat.one_lt_pow h.ne' (Fact.out : p.Prime).one_lt
  have ne := FiniteField.X_pow_card_sub_X_ne_zero k lt
  have e : (IterateFrobeniusFixedField k p f : Set k) = ((Polynomial.X ^ p ^ f - Polynomial.X : Polynomial k).roots.toFinset : Set k) := by
    ext x
    simp [mem_iterateFrobeniusFixedField, ne, sub_eq_zero]
  refine ⟨show Finite (IterateFrobeniusFixedField k p f : Set k) from e ▸ Finset.finite_toSet _, ?_⟩
  show Nat.card (IterateFrobeniusFixedField k p f : Set k) ≤ _
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
    (FiniteField.X_pow_card_sub_X_natDegree_eq k lt).le
end TotallyRealModularity.D.c
