import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
open scoped Matrix
namespace TotallyRealModularity.SLTwoPerfect
open EllipticTateModule.Se
variable {l : ℕ} [Fact l.Prime] {H : Subgroup (GL (Fin 2) (ZMod l))} {M : Matrix (Fin 2) (Fin 2) (ZMod l)}

def IsNormalizedBySL2ZMod (H : Subgroup (GL (Fin 2) (ZMod l))) : Prop :=
  ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H

lemma nrm (hN : IsNormalizedBySL2ZMod H) {S S' : Matrix (Fin 2) (Fin 2) (ZMod l)} (a : In H M) (e : S * S' = 1) (d : S.det = 1) :
    In H (S * M * S') := by
  obtain ⟨g, a, rfl⟩ := a
  exact ⟨_, hN ⟨S, S', e, mul_eq_one_comm.1 e⟩ d g a, rfl⟩

lemma of_L (hN : IsNormalizedBySL2ZMod H) (L : ∀ t, In H !![1, 0; t, 1]) : SL H :=
  gen (fun t => (nrm hN (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) (L (-t)) (by simp [Matrix.one_fin_two])
    (by simp [Matrix.det_fin_two])).of (by simp)) L

lemma of_U (hN : IsNormalizedBySL2ZMod H) (U : ∀ t, In H !![1, t; 0, 1]) : SL H :=
  of_L hN fun t => (nrm hN (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) (U (-t)) (by simp [Matrix.one_fin_two])
    (by simp [Matrix.det_fin_two])).of (by simp)

lemma of_D (hN : IsNormalizedBySL2ZMod H) {a b x : ZMod l} (ab : a * b = 1) (h : 1 - b ^ 2 ≠ 0) (D : In H !![a, 0; x, b]) : SL H :=
  of_L hN fun t => by
    have E := (nrm hN (S := !![1, 0; t / (1 - b ^ 2), 1]) (S' := !![1, 0; -(t / (1 - b ^ 2)), 1]) D
      (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).mul
      (D.inv (M' := !![b, 0; -x, a]) (by
        simp [Matrix.one_fin_two, ab, mul_comm b a]; ring))
    refine E.of ?_
    simp [Fin.forall_fin_two]
    have hw : t / (1 - b ^ 2) * (1 - b ^ 2) = t := div_mul_cancel₀ _ h
    exact ⟨ab, by linear_combination t / (1 - b ^ 2) * ab + hw, by rw [mul_comm]; exact ab⟩

lemma of_S {c q : ZMod l} (hN : IsNormalizedBySL2ZMod H) (hq : q ≠ 0) (a : In H !![c, q; 0, c]) : SL H := by
  have c0 : c ≠ 0 := by simpa using a.det
  refine of_U hN fun t => ?_
  have := (a.of (M' := !![c, c * (q / c); 0, c]) (by simp [mul_div_cancel₀ _ c0])).pow ((l - 1) * (-t * c / q).val)
  rw [up_pow, pow_mul, ZMod.pow_card_sub_one_eq_one c0] at this
  exact this.of (by simp [Fin.forall_fin_two, Nat.cast_pred (Fact.out : l.Prime).pos]; field_simp)

lemma corner (hN : IsNormalizedBySL2ZMod H) {h} (a : h ∈ H) (b : ∀ c : ZMod l, h.val ≠ c • 1) :
    ∃ u r v : ZMod l, u ≠ 0 ∧ r ≠ 0 ∧ In H !![0, u; r, v] := by
  have A : ∃ p q r s : ZMod l, r ≠ 0 ∧ In H !![p, q; r, s] := by
    have c := In.eta a
    by_cases r0 : h.val 1 0 = 0
    · by_cases q0 : h.val 0 1 = 0
      · have : h.val 0 0 - h.val 1 1 ≠ 0 := fun e => b (h.val 0 0) (by
          rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, r0, q0, sub_eq_zero.1 e |>.symm])
        exact ⟨h.val 0 0, 0, h.val 0 0 - h.val 1 1, h.val 1 1, this, (nrm hN (S := !![1, 0; 1, 1]) (S' := !![1, 0; -1, 1]) c
          (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).of (by simp [r0, q0, sub_eq_add_neg])⟩
      · exact ⟨h.val 1 1, 0, -h.val 0 1, h.val 0 0, neg_ne_zero.2 q0, (nrm hN (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) c
          (by simp [Matrix.one_fin_two]) (by simp [Matrix.det_fin_two])).of (by simp [r0])⟩
    · exact ⟨_, _, _, _, r0, c⟩
  obtain ⟨p, q, r, s, r0, c⟩ := A
  have B : In H !![0, q - p * s / r; r, s + p] := (nrm hN (S := !![1, -p / r; 0, 1]) (S' := !![1, p / r; 0, 1]) c
    (by simp [Matrix.one_fin_two]; field_simp; simp) (by simp [Matrix.det_fin_two])).of (by
      simp [Fin.forall_fin_two]; field_simp; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring)
  generalize q - p * s / r = u, s + p = v at B
  exact ⟨u, r, v, fun e => by simpa [e] using B.det, r0, B⟩

lemma big_l (hN : IsNormalizedBySL2ZMod H) {u r v : ZMod l} (u0 : u ≠ 0) (r0 : r ≠ 0) (B : In H !![0, u; r, v])
    (h2 : (2 : ZMod l) ≠ 0) (h4 : (4 : ZMod l) ≠ 0) (h15 : (15 : ZMod l) ≠ 0) : SL H := by
  have C : In H !![0, 4 * u; r / 4, v] := (nrm hN (S := !![2, 0; 0, 2⁻¹]) (S' := !![2⁻¹, 0; 0, 2]) B
    (by simp [Matrix.one_fin_two, *]) (by simp [Matrix.det_fin_two, *])).of (by
      simp [Fin.forall_fin_two]; field_simp; norm_num)
  have D := C.mul (B.inv (M' := !![-v / (u * r), r⁻¹; u⁻¹, 0]) (by
    simp [Matrix.one_fin_two, *]; field_simp; simp))
  have D' : In H !![4, 0; 3 * v / (4 * u), 4⁻¹] := D.of (by simp [Fin.forall_fin_two]; field_simp; norm_num)
  refine of_D hN (a := 4) (b := 4⁻¹) (by simp [h4]) ?_ D'
  intro e
  apply h15
  field_simp at e
  linear_combination e

lemma c5 : ∀ c : ZMod 5, c ≠ 0 → (∃ t : ZMod 5, t * t * c = 2) ∨ (∃ t : ZMod 5, t * t * c = 4) := by decide

lemma five [Fact (Nat.Prime 5)] {H : Subgroup (GL (Fin 2) (ZMod 5))} (hN : IsNormalizedBySL2ZMod H) {u r v : ZMod 5} (u0 : u ≠ 0)
    (r0 : r ≠ 0) (B : In H !![0, u; r, v]) : SL H := by
  have h5 : (5 : ZMod 5) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 5) 5
  have Cc : ∀ t, In H !![1 - t * t * (r / u), t; -t * (r / u), 1] := fun t =>
    ((nrm hN (S := !![1, t; 0, 1]) (S' := !![1, -t; 0, 1]) B (by simp [Matrix.one_fin_two])
      (by simp [Matrix.det_fin_two])).mul (B.inv (M' := !![-v / (u * r), r⁻¹; u⁻¹, 0]) (by
        simp [Matrix.one_fin_two, *]; field_simp; simp))).of (by
      simp [Fin.forall_fin_two]; field_simp; exact ⟨⟨by ring, trivial⟩, by ring, trivial⟩)
  have c0 : r / u ≠ 0 := div_ne_zero r0 u0
  generalize r / u = c at Cc c0
  rcases c5 c c0 with ⟨t, e⟩ | ⟨t, e⟩
  · have W := (nrm hN (S := !![1, t; 0, 1]) (S' := !![1, -t; 0, 1]) (Cc t) (by simp [Matrix.one_fin_two])
      (by simp [Matrix.det_fin_two]))
    refine of_D hN (a := 2) (b := 3) (x := -t * c) (by linear_combination h5) (fun e => one_ne_zero (α := ZMod 5) (by linear_combination (-2) * e - 3 * h5)) (W.of ?_)
    simp [Fin.forall_fin_two]
    exact ⟨⟨by linear_combination (-2) * e - h5, by linear_combination (2 * t) * e + t * h5⟩, by linear_combination e⟩
  · have t0 : t ≠ 0 := fun z => one_ne_zero (α := ZMod 5) (by
      simp [z] at e; linear_combination h5 + e)
    have W := (nrm hN (S := !![1, 0; 2 * t * c, 1]) (S' := !![1, 0; -(2 * t * c), 1]) (Cc t) (by simp [Matrix.one_fin_two])
      (by simp [Matrix.det_fin_two]))
    refine of_S (c := 4) (q := t) hN t0 (W.of ?_)
    simp [Fin.forall_fin_two]
    exact ⟨by linear_combination (-3) * e - 3 * h5, by linear_combination (-6 * t * c) * e - 5 * t * c * h5,
      by linear_combination 2 * e + h5⟩

theorem d2 (hl : 5 ≤ l) (hN : IsNormalizedBySL2ZMod H) {h} (a : h ∈ H) (b : ∀ c : ZMod l, h.val ≠ c • 1) : SL H := by
  obtain ⟨u, r, v, u0, r0, B⟩ := corner hN a b
  rcases eq_or_ne l 5 with rfl | h5
  · exact five hN u0 r0 B
  have hp : l.Prime := Fact.out
  have nd : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p < 5 ∨ p = 5) → (n : ZMod l) ≠ 0 := fun n n0 k e => by
    rcases k l hp ((ZMod.natCast_eq_zero_iff n l).1 e) with h | h <;> omega
  have pf : ∀ p : ℕ, p.Prime → p ∣ 240 → p < 5 ∨ p = 5 := fun p pp d => by
    have : p ≤ 240 := Nat.le_of_dvd (by norm_num) d
    have : p ∣ 2 ^ 4 * 3 * 5 := by simpa using d
    rcases (Nat.Prime.dvd_mul pp).1 this with h | h
    · rcases (Nat.Prime.dvd_mul pp).1 h with h | h
      · have := Nat.le_of_dvd (by norm_num) (pp.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have n : ∀ n : ℕ, n ≠ 0 → n ∣ 240 → (n : ZMod l) ≠ 0 := fun n n0 d => nd n n0 fun p pp e => pf p pp (e.trans d)
  exact big_l hN u0 r0 B (by exact_mod_cast n 2 (by norm_num) (by norm_num)) (by exact_mod_cast n 4 (by norm_num) (by norm_num))
    (by exact_mod_cast n 15 (by norm_num) (by norm_num))

def Sg (l : ℕ) [Fact l.Prime] : Subgroup (GL (Fin 2) (ZMod l)) := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod l)).ker

lemma mem_SL2Subgroup {s : GL (Fin 2) (ZMod l)} : s ∈ Sg l ↔ s.val.det = 1 := by
  rw [Sg, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem perf (hl : 5 ≤ l) : Sg l ≤ ⁅Sg l, Sg l⁆ := by
  have hp : l.Prime := Fact.out
  have h2 : (2 : ZMod l) ≠ 0 := fun e => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast e)); omega
  have h3 : (3 : ZMod l) ≠ 0 := fun e => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 l).1 (by exact_mod_cast e)); omega
  let a : GL (Fin 2) (ZMod l) := ⟨!![2, 0; 0, 2⁻¹], !![2⁻¹, 0; 0, 2], by simp [Matrix.one_fin_two, h2], by
    simp [Matrix.one_fin_two, h2]⟩
  let n : GL (Fin 2) (ZMod l) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by
    simp [Matrix.one_fin_two]⟩
  have am : a ∈ Sg l := mem_SL2Subgroup.2 (by simp [a, Matrix.det_fin_two, h2])
  have nm : n ∈ Sg l := mem_SL2Subgroup.2 (by simp [n, Matrix.det_fin_two])
  have hc := Subgroup.commutator_mem_commutator am nm
  have hS : (Sg l).Normal := MonoidHom.normal_ker _
  have cN : IsNormalizedBySL2ZMod ⁅Sg l, Sg l⁆ := fun s _ h hh => Subgroup.Normal.conj_mem inferInstance h hh s
  intro s hs
  refine d2 hl cN hc (fun c e => h3 ?_) s (mem_SL2Subgroup.1 hs)
  have e01 := congrFun (congrFun e 0) 1
  have e00 := congrFun (congrFun e 0) 0
  simp [commutatorElement_def, a, n] at e01 e00
  rw [mul_inv_cancel₀ h2] at e01
  linear_combination e01
end TotallyRealModularity.SLTwoPerfect
