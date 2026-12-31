import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.UnitValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.StandardCusps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative PadicInt Function ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime]
theorem l3_lin {f : ℤ_[p] → ℤ_[p]} (c : Continuous f) (a : ∀ s t, f (s + t) = f s + f t) (t : ℤ_[p]) : f t = t * f 1 := by
  have z : f 0 = 0 := by simpa using a 0 0
  refine congrFun (denseRange_natCast.equalizer c (continuous_id.mul continuous_const) (funext fun n => ?_)) t
  show f n = n * f 1
  induction n with
  | zero => simpa using z
  | succ n i => rw [Nat.cast_succ, a, i]; ring
theorem l3_dec (s : ℤ_[p]) : ∃ m < p, (p : ℤ_[p]) ∣ s - (m : ℕ) :=
  ⟨s.appr 1, by simpa using appr_lt s 1, by simpa using Ideal.mem_span_singleton.1 (appr_spec 1 s)⟩
section
variable {D : Type} [Group D]
theorem prod_conj_pow_mul_pow_eq_mul_pow (A B : D) (n : ℕ) : (List.ofFn fun k : Fin n => A ^ k.1 * B * (A ^ k.1)⁻¹).prod * A ^ n = (B * A) ^ n := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, pow_succ (B * A), ← i]
    simp only [Fin.val_castSucc, Fin.val_last]
    group
theorem l3_rot (w : Fin 3 → D) (h : (List.ofFn w).prod = 1) (z : Fin 3) : ∃ g, w (z.succAbove 1) * w (z.succAbove 0) = g * (w z)⁻¹ * g⁻¹ := by
  have h' : w 0 * (w 1 * w 2) = 1 := by simpa [List.ofFn_succ] using h
  fin_cases z
  · exact ⟨(w 1)⁻¹, by
      show w 2 * w 1 = (w 1)⁻¹ * (w 0)⁻¹ * (w 1)⁻¹⁻¹
      rw [eq_inv_of_mul_eq_one_left h']; group⟩
  · exact ⟨1, by
      show w 2 * w 0 = 1 * (w 1)⁻¹ * 1⁻¹
      have : w 1 = (w 0)⁻¹ * (w 2)⁻¹ := by rw [eq_inv_mul_iff_mul_eq, eq_inv_iff_mul_eq_one, mul_assoc, h']
      rw [this]; group⟩
  · exact ⟨(w 0)⁻¹, by
      show w 1 * w 0 = (w 0)⁻¹ * (w 2)⁻¹ * (w 0)⁻¹⁻¹
      rw [← mul_assoc] at h'
      rw [eq_inv_of_mul_eq_one_right h']; group⟩
variable [TopologicalSpace D]
theorem exists_not_commute_of_genus_zero_surfaceGroup {n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) D) : ∃ x y : D, x * y ≠ y * x := by
  obtain ⟨G, _, _, hG, x, y, h⟩ := ForallProSigmaSurfaceQuotients.exists_noncommutative_finite_pGroup p
  obtain ⟨t, ⟨-, -, -, ht⟩, -⟩ := T.univ G hG 1 1 (Fin.cons x (Fin.cons y (Fin.cons (x * y)⁻¹ fun _ => 1))) (by
    rw [AbsoluteGenusZero.l0_rel]; simp [List.ofFn_succ])
  refine ⟨T.c 0 (ofAdd 1), T.c 1 (ofAdd 1), fun e => h ?_⟩
  have := congrArg t e
  rw [map_mul, map_mul, ht, ht] at this
  simpa using this
def l3_N (Λ : D →* Multiplicative ℤ_[p]) : Subgroup D where
  carrier := {d | (p : ℤ_[p]) ∣ toAdd (Λ d)}
  one_mem' := by simp
  mul_mem' := fun {x y} h k => by
    show _ ∣ toAdd (Λ (x * y))
    rw [map_mul, toAdd_mul]; exact dvd_add h k
  inv_mem' := fun {x} h => by
    show _ ∣ toAdd (Λ x⁻¹)
    rw [map_inv, toAdd_inv]; exact (dvd_neg).2 h
omit [TopologicalSpace D] in
theorem l3_mem {Λ : D →* Multiplicative ℤ_[p]} {d : D} : d ∈ l3_N Λ ↔ (p : ℤ_[p]) ∣ toAdd (Λ d) := Iff.rfl
theorem l3_open {Λ : D →* Multiplicative ℤ_[p]} (c : Continuous Λ) : IsOpen (l3_N Λ : Set D) := by
  have : (l3_N Λ : Set D) = (fun d => toZModPow 1 (toAdd (Λ d))) ⁻¹' {0} := Set.ext fun d => by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, pow_one]; rfl
  rw [this]
  exact ((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ 1).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0
variable [IsTopologicalGroup D]
def l3_mk (N : Subgroup D) (φ : Multiplicative ℤ_[p] →ₜ* D) (s : ℤ_[p]) (g : D) (h : ∀ t : ℤ_[p], g * φ (ofAdd (s * t)) * g⁻¹ ∈ N) : Multiplicative ℤ_[p] →ₜ* N where
  toFun t := ⟨g * φ (ofAdd (s * toAdd t)) * g⁻¹, h _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_add, ofAdd_add])
  continuous_toFun := Continuous.subtype_mk ((continuous_const.mul (φ.continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)))).mul continuous_const) _
omit [IsTopologicalGroup D] in
theorem l3_pro {N : Subgroup D} (o : IsOpen (N : Set D)) (h : ∀ U : OpenSubgroup D, ∃ e, U.toSubgroup.index = p ^ e) (U : OpenSubgroup N) : ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨e, h⟩ := h ⟨U.toSubgroup.map N.subtype, o.isOpenMap_subtype_val _ U.isOpen'⟩
  rw [show (U.toSubgroup.map N.subtype).index = _ from Subgroup.index_map_subtype _] at h
  obtain ⟨k, -, q⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ h)
  exact ⟨k, q⟩
end
end ProPGrothendieck.MotivicMarkedExtensions
