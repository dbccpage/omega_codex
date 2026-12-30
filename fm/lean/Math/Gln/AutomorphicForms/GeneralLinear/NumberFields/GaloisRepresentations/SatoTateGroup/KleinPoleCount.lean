import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps

open Matrix MeasureTheory MulAction
open ModelCorollaries.Statement (Rep)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
namespace TriB

theorem avg_eq {e : ℕ} (n : e ≠ 0) (h : ℝ → ℂ) : e * avg e h = ∑ j ∈ Finset.range e, h ‖1 + Complex.exp (2 * Real.pi * Complex.I / e) ^ j‖ := by
  rw [avg, ite_eq_right n, mul_div_cancel₀ _ (by exact_mod_cast n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]; congr 4; ring

theorem sum_roots {H : Type} [Group H] [Fintype H] (ζ : H →* ℂ) (i : Function.Injective ζ) (h : ℝ → ℂ) : ∑ s, h ‖1 + ζ s‖ = Nat.card H * avg (Nat.card H) h := by
  have n : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have := NeZero.mk n
  have p := Complex.isPrimitiveRoot_exp _ n
  rw [avg_eq n, ← Finset.sum_image (f := fun z : ℂ => h ‖1 + z‖) i.injOn,
    ← Finset.sum_image (f := fun z : ℂ => h ‖1 + z‖) fun a ha b hb => p.pow_inj (by simpa using ha) (by simpa using hb)]
  congr 1
  refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (Finset.card_image_le.trans (by simp [Finset.card_image_of_injective _ i]))
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
  simpa using p.eq_pow_of_pow_eq_one (ξ := ζ s) (by rw [← map_pow, pow_card_eq_one', map_one])

theorem avg_one {e : ℕ} (n : e ≠ 0) : avg e (fun _ => 1) = 1 := by simp [avg, n]

theorem avg_sq {e : ℕ} (n : 2 ≤ e) : avg e (fun t => t ^ 2) = 2 := by
  have n' : e ≠ 0 := by omega
  have p := Complex.isPrimitiveRoot_exp _ n'
  apply mul_left_cancel₀ (show (e : ℂ) ≠ 0 by exact_mod_cast n')
  rw [avg_eq n']
  generalize Complex.exp _ = w at p
  have k (j : ℕ) : ((‖1 + w ^ j‖ : ℝ) : ℂ) ^ 2 = 2 + w ^ j + conj (w ^ j) := by
    have := Complex.mul_conj' (w ^ j)
    rw [norm_pow, p.norm'_eq_one n'] at this
    rw [← Complex.mul_conj', map_add, map_one]; push_cast at this; linear_combination this
  simp only [k, Finset.sum_add_distrib, ← map_sum, p.geom_sum_eq_zero n]; simp

theorem numbers {a b c x y z N : ℕ} (h : 2 ≤ a) (k : a ≤ b) (l : b ≤ c) (A : x * a = N) (B : y * b = N) (C : z * c = N) (s : x + y + z = N + 2) :
    a = 2 ∧ ((b = 2 ∧ 2 ≤ c ∧ N = 2 * c) ∨ b = 3 ∧ (c, N) ∈ [(3, 12), (4, 24), (5, 60)]) := by
  have m {x a : ℕ} (A : x * a = N) (j : ℕ) : a < j ∨ x * j ≤ N := (lt_or_ge a j).imp_right fun h => A ▸ Nat.mul_le_mul_left _ h
  obtain rfl : a = 2 := by have := m A 3; have := m B 3; have := m C 3; omega
  obtain rfl | rfl : b = 2 ∨ b = 3 := by have := m B 4; have := m C 4; omega
  · obtain rfl : z = 2 := by omega
    simp [l, C]
  · obtain rfl | rfl | rfl : c = 3 ∨ c = 4 ∨ c = 5 := by have := m C 6; omega
    all_goals simp; omega

variable {Q X : Type} [Group Q] [Fintype Q] [MulAction Q X]

theorem sum_orbits [Fintype X] (G : ℕ → ℂ) : ∑ x : X, G (Nat.card (stabilizer Q x)) =
    ∑ w : orbitRel.Quotient Q X, (stabilizer Q w.out).index * G (Nat.card (stabilizer Q w.out)) := by
  rw [← Finset.sum_fiberwise (g := fun x => (Quotient.mk'' x : orbitRel.Quotient Q X))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have m (x : X) : Quotient.mk'' x = w ↔ orbitRel Q X x w.out := by rw [← Quotient.eq'', Quotient.out_eq']
  rw [Finset.sum_congr rfl fun x h => congrArg G (Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel ((m x).1 (by simpa using h))).toEquiv),
    Finset.sum_const, nsmul_eq_mul, index_stabilizer, ← Set.ncard_coe_finset]
  congr 3; ext x; simp [m, orbitRel_apply]

theorem sum_pairs [Fintype X] (two : ∀ s : Q, s ≠ 1 → Nat.card (fixedBy X s) = 2) (f : Q → ℂ) :
    ∑ x : X, ∑ s : stabilizer Q x, f s = (Fintype.card X - 2) * f 1 + 2 * ∑ s, f s := by
  have (s : Q) : (∑ x : X, if s • x = x then f s else 0) = (if s = 1 then (Fintype.card X - 2) * f 1 else 0) + 2 * f s := by
    split_ifs with h
    · simp [h]; ring
    · have := two s h
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      simp only [mem_fixedBy] at this
      simp [← Finset.sum_filter, this]
  rw [Finset.sum_congr rfl fun x _ => (Finset.sum_subtype (Finset.univ.filter (· • x = x)) (by simp) f).symm.trans (Finset.sum_filter ..), Finset.sum_comm]; simp [this, Finset.sum_add_distrib, Finset.mul_sum]

variable (t : Q → ℝ) (one : ∀ s, t s = 2 ↔ s = 1) (sq : ∑ s, (t s : ℂ) ^ 2 = Nat.card Q) (two : ∀ s : Q, s ≠ 1 → Nat.card (fixedBy X s) = 2)
  (ch : ∀ x : X, ∃ ζ : stabilizer Q x →* ℂ, ∀ s, t s.1 = ‖1 + ζ s‖)
include one sq two ch

theorem poles (nt : ∀ x : X, ∃ s : Q, s ≠ 1 ∧ s • x = x) :
    ∃ p q, Poles Q X p q ∧ ∀ h : ℝ → ℂ, (∑ s, h (t s)) / Nat.card Q = (avg 2 h + avg p h + avg q h - h 2) / 2 := by
  have : Finite X := Set.finite_univ_iff.1 <| (Set.toFinite {s : Q | s ≠ 1}).biUnion (t := fixedBy X) (fun s h => Nat.finite_of_card_ne_zero (by simp [two s h])) |>.subset
    fun x _ => by simpa using nt x
  have := Fintype.ofFinite X
  choose ζ hζ using ch
  have i (x) : Function.Injective (ζ x) := (injective_iff_map_eq_one _).2 fun s h => Subtype.ext ((one _).1 (by rw [hζ, h]; norm_num))
  have ge (x : X) : 2 ≤ Nat.card (stabilizer Q x) := have ⟨s, n, h⟩ := nt x
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨s, h⟩, 1, mt Subtype.ext_iff.1 n⟩
  have N : (Nat.card Q : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have key (h : ℝ → ℂ) : Nat.card Q * ∑ w : orbitRel.Quotient Q X, avg (Nat.card (stabilizer Q w.out)) h = (Fintype.card X - 2) * h 2 + 2 * ∑ s, h (t s) := by
    rw [← (one 1).2 rfl, ← sum_pairs two fun s => h (t s)]
    simp only [hζ, sum_roots _ (i _)]
    simp only [sum_orbits fun e => e * avg e h, ← mul_assoc, ← Nat.cast_mul, Subgroup.index_mul_card, Finset.mul_sum]
  have k1 := key fun _ => 1
  have k2 := key fun t => t ^ 2
  simp only [avg_one Nat.card_pos.ne', avg_sq (ge _), sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card (α := Q)] at k1 k2
  push_cast at k2
  have r : (Fintype.card (orbitRel.Quotient Q X) : ℂ) = 3 := mul_left_cancel₀ N (by linear_combination 2 * k1 - k2 / 2)
  have c : (Fintype.card X : ℂ) = Nat.card Q + 2 := by rw [r] at k1; linear_combination -k1
  let E := (Fintype.equivFinOfCardEq (show Fintype.card (orbitRel.Quotient Q X) = 3 by exact_mod_cast r)).symm
  obtain ⟨E, m⟩ : ∃ E : Fin 3 ≃ orbitRel.Quotient Q X, Monotone fun i => Nat.card (stabilizer Q (E i).out) :=
    ⟨(Tuple.sort _).trans E, Tuple.monotone_sort fun i => Nat.card (stabilizer Q (E i).out)⟩
  have s := sum_orbits (Q := Q) (X := X) fun _ => 1
  simp only [← E.sum_comp, Fin.sum_univ_three, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, c] at s key
  obtain ⟨a, l⟩ := numbers (ge _) (m (show 0 ≤ 1 by simp)) (m (show 1 ≤ 2 by simp)) (Subgroup.index_mul_card _) (Subgroup.index_mul_card _) (Subgroup.index_mul_card _) (by exact_mod_cast s.symm)
  refine ⟨_, _, ⟨inferInstance, two, ⟨fun i => (E i).out, fun y => ?_, fun j => ⟨isCyclic_of_injective_ringHom _ (i _), ?_⟩⟩, l⟩, fun h => ?_⟩
  · simp only [← orbitRel_apply, ← Quotient.eq'', Quotient.out_eq', ← E.symm_apply_eq]; simp
  · fin_cases j <;> first | exact a | rfl
  · have := key h
    rw [a] at this
    field_simp; linear_combination -this

theorem poles' : ∃ (X : Type) (_ : MulAction Q X) (p q : ℕ), Poles Q X p q ∧ ∀ h : ℝ → ℂ, (∑ s, h (t s)) / Nat.card Q = (avg 2 h + avg p h + avg q h - h 2) / 2 := by
  let Y : SubMulAction Q X := ⟨{x | ∃ s : Q, s ≠ 1 ∧ s • x = x}, fun g x ⟨s, n, h⟩ => ⟨g * s * g⁻¹, by simpa, by simp [mul_smul, h]⟩⟩
  refine ⟨Y, inferInstance, poles t one sq (fun s n => two s n ▸ Nat.card_congr ?_) (fun x => ?_) fun x => x.2.imp fun s h => ⟨h.1, Subtype.ext h.2⟩⟩
  · exact ⟨fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩, fun y => ⟨⟨y.1, s, n, y.2⟩, Subtype.ext y.2⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [SubMulAction.stabilizer_of_subMul]; exact ch _

end TriB
end GeneralLinearForms.Link.SatoTateGroupIdentification
