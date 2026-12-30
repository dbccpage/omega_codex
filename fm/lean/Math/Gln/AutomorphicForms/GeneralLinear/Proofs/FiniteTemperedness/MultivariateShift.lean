import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.RecurrenceGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.FixedVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_42
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.ShiftSequenceGrowth

open Module

theorem kill {V : Type} [AddCommGroup V] [Module ℂ V] (f : End ℂ V) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (h : ∀ x ∈ W, f x ∈ W) {D : ℕ} (hD : finrank ℂ W ≤ D) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = D ∧ ∀ x ∈ W, aeval f P x = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := FiniteTemperedness_rec.exists_monic_natDegree_eq_aeval_eq_zero₂ (f.restrict h) hD
  refine ⟨P, h1, h2, fun x hx => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun h3 ⟨x, hx⟩)
  rw [aeval_eq_sum_range] at this ⊢
  simp only [End.pow_restrict _ h] at this
  simpa [LinearMap.sum_apply] using this

theorem ker_fin (p : ℂ[X]) (h : p.Monic) : FiniteDimensional ℂ (LinearMap.ker (aeval sh p)) ∧ finrank ℂ (LinearMap.ker (aeval sh p)) ≤ p.natDegree := by
  let f : LinearMap.ker (aeval sh p) →ₗ[ℂ] (Fin p.natDegree → ℂ) := (LinearMap.funLeft ℂ ℂ Fin.val).comp (Submodule.subtype _)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => Subtype.ext (funext fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < p.natDegree
      · exact congrFun ha ⟨j, hj⟩
      · have := congrFun a.2 (j - p.natDegree)
        rw [ev_sh p le_rfl, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by rw [ih _ (by have := Finset.mem_range.1 hi; omega)]; simp, zero_add, h.coeff_natDegree, one_mul,
          Nat.sub_add_cancel (not_lt.1 hj)] at this
        exact this)
  exact ⟨FiniteDimensional.of_injective f hf, by simpa using LinearMap.finrank_le_finrank_of_injective hf⟩

theorem ker_sh (p : ℂ[X]) {a : ℕ → ℂ} (h : a ∈ LinearMap.ker (aeval sh p)) : sh a ∈ LinearMap.ker (aeval sh p) := by
  have : aeval sh p * sh = sh * aeval sh p := by simpa using congrArg (aeval sh) (mul_comm p X)
  rw [LinearMap.mem_ker, ← End.mul_apply, this, End.mul_apply, h, map_zero]

theorem exists_recurrence_mul (p p' : ℂ[X]) (h : p.Monic) (h' : p'.Monic) (z : ℂ) : ∃ P : ℂ[X], P.Monic ∧ P.natDegree = p.natDegree * p'.natDegree ∧
    ∀ a b : ℕ → ℂ, aeval sh p a = 0 → aeval sh p' b = 0 → aeval sh P (fun j => z ^ j * (a j * b j)) = 0 := by
  obtain ⟨f1, r1⟩ := ker_fin p h
  obtain ⟨f2, r2⟩ := ker_fin p' h'
  let L := (LinearMap.mulLeft ℂ fun j : ℕ => z ^ j).comp ((LinearMap.ker (aeval sh p)).mulMap (LinearMap.ker (aeval sh p')))
  obtain ⟨P, h1, h2, h3⟩ := kill sh (LinearMap.range L) (by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul a b => exact ⟨z • (⟨_, ker_sh p a.2⟩ ⊗ₜ ⟨_, ker_sh p' b.2⟩), by
        rw [map_smul]; funext j
        show z * (z ^ j * (a.1 (j + 1) * b.1 (j + 1))) = z ^ (j + 1) * (a.1 (j + 1) * b.1 (j + 1))
        ring⟩)
    (D := p.natDegree * p'.natDegree) (L.finrank_range_le.trans (by rw [finrank_tensorProduct]; exact Nat.mul_le_mul r1 r2))
  exact ⟨P, h1, h2, fun a b ha hb => h3 _ ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩⟩

def ShiftOperator {Y : Type} [AddCommMonoid Y] (e : Y) : End ℂ (Y → ℂ) := LinearMap.funLeft ℂ ℂ (· + e)

theorem shiftOperator_pow {Y : Type} [AddCommMonoid Y] (e : Y) (i : ℕ) : ShiftOperator e ^ i = ShiftOperator (i • e) := by
  induction i with
  | zero => ext; simp [ShiftOperator]
  | succ i ih => rw [pow_succ', ih]; ext; simp [ShiftOperator, succ_nsmul', add_assoc]

theorem aeval_shiftOperator_apply {Y : Type} [AddCommMonoid Y] (e : Y) (p : ℂ[X]) (F : Y → ℂ) (l : Y) : aeval (ShiftOperator e) p F l = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * F (l + i • e) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp only [shiftOperator_pow]; rfl

theorem commute_aeval_shiftOperator {Y : Type} [AddCommMonoid Y] (e e' : Y) (p p' : ℂ[X]) : Commute (aeval (ShiftOperator e) p) (aeval (ShiftOperator e') p') := by
  have : Commute (ShiftOperator e) (ShiftOperator e') := by show _ * _ = _ * _; ext; simp [ShiftOperator, add_right_comm]
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((this.pow_pow i j).smul_left _).smul_right _

variable {m : ℕ}
def Rel (F : (Fin m → ℤ) → ℂ) (c : ℤ → ℂ) : Prop := ∀ j, (Function.support fun l : {l : Fin m → ℤ // ∑ i, l i = j} => F l.1).Finite ∧ c j = ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, F l.1

theorem Rel.sf {F : (Fin m → ℤ) → ℂ} {c : ℤ → ℂ} (h : Rel F c) (e : Fin m → ℤ) : Rel (ShiftOperator e F) (ShiftOperator (∑ i, e i) c) := fun j => by
  let E : {l : Fin m → ℤ // ∑ i, l i = j} ≃ {l : Fin m → ℤ // ∑ i, l i = j + ∑ i, e i} := (Equiv.addRight e).subtypeEquiv fun l => by simp [Finset.sum_add_distrib]
  exact ⟨(h _).1.preimage E.injective.injOn, (h _).2.trans (finsum_comp_equiv E).symm⟩

theorem Rel.ev {F : (Fin m → ℤ) → ℂ} {c : ℤ → ℂ} (h : Rel F c) (e : Fin m → ℤ) (p : ℂ[X]) : Rel (aeval (ShiftOperator e) p F) (aeval (ShiftOperator (∑ i, e i)) p c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro j
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    exact ⟨((hp j).1.union (hq j).1).subset (Function.support_add _ _), by rw [finsum_add_distrib (hp j).1 (hq j).1, (hp j).2, (hq j).2]⟩
  | monomial n a =>
    intro j
    obtain ⟨h1, h2⟩ := h.sf (n • e) j
    simp only [aeval_monomial, shiftOperator_pow, End.mul_apply, algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum] at h2 ⊢
    exact ⟨h1.subset (Function.support_mul_subset_right _ _), by rw [← mul_finsum, ← h2]⟩

theorem multi {F : (Fin m → ℤ) → ℂ} {c : ℤ → ℂ} (h : Rel F c) {ι : Type} (e : ι → Fin m → ℤ) (s : ι → ℕ) (hs : ∀ a, ∑ i, e a i = s a) (Z : ι → Set (Fin m → ℤ)) (hZ : ∀ a b, ∀ l ∈ Z a, l + e b ∈ Z a)
    (P : ι → ℂ[X]) (hP : ∀ a, ∀ l ∈ Z a, aeval (ShiftOperator (e a)) (P a) F l = 0) (S : Finset ι) (j : ℤ) (hj : ∀ l, ∑ i, l i = j → ∃ a ∈ S, l ∈ Z a) :
    aeval (ShiftOperator (1 : ℤ)) (∏ a ∈ S, expand ℂ (s a) (P a)) c j = 0 := by
  have van : ∀ a b p (H : (Fin m → ℤ) → ℂ), (∀ l ∈ Z a, H l = 0) → ∀ l ∈ Z a, aeval (ShiftOperator (e b)) p H l = 0 := fun a b p H hH l hl => by
    rw [aeval_shiftOperator_apply]
    refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ (hH _ ?_)
    clear hi
    induction i with
    | zero => simpa using hl
    | succ i ih => rw [succ_nsmul, ← add_assoc]; exact hZ a b _ ih
  have key : ∀ S : Finset ι, ∃ H, Rel H (aeval (ShiftOperator (1 : ℤ)) (∏ a ∈ S, expand ℂ (s a) (P a)) c) ∧ (∀ a ∈ S, ∀ l ∈ Z a, H l = 0) ∧ ∀ a, ∀ l ∈ Z a, aeval (ShiftOperator (e a)) (P a) H l = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨F, by simpa using h, by simp, hP⟩
    | insert b S hb ih =>
      obtain ⟨H, h1, h2, h3⟩ := ih
      refine ⟨aeval (ShiftOperator (e b)) (P b) H, ?_, fun a ha => ?_, fun a => ?_⟩
      · have := h1.ev (e b) (P b)
        rwa [Finset.prod_insert hb, map_mul, End.mul_apply, expand_aeval, shiftOperator_pow, nsmul_one, ← hs]
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact h3 a
        · exact van a b _ H (h2 a ha)
      · rw [← End.mul_apply, (commute_aeval_shiftOperator _ _ _ _).eq]
        exact van a b _ _ (h3 a)
  obtain ⟨H, h1, h2, -⟩ := key S
  rw [(h1 j).2]
  refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
  obtain ⟨a, ha, hl⟩ := hj l.1 l.2
  exact h2 a ha _ hl

end GeneralLinearForms.Proofs₂.FiniteTemperedness_42
