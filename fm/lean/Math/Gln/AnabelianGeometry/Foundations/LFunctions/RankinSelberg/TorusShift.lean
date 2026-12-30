import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.SlopeBound
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.WhittakerOnTorus
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k a : ℕ}

theorem finsum_divisors_eq_finprod_append {m : ℕ} {S : Finset (P ka K)} {A A' : Sat ka K Om} {s : P ka K → (Fin (a + (m + 1)) → ℤ) → Om} {s' : P ka K → (Fin a → ℤ) → Om}
    (hs : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) (s V) ∧ SymmetricFunctionAlgebra.IsSch (A' V) (s' V)) (F : (Fin a → B.HDiv ka K) → Om) (t : Fin a → B.HDiv ka K)
    (ht : ∀ i, ∀ z ∈ S, t i z = 0) (w : Om) (d : ℤ)
    (hF : ∀ E : Fin a → B.HDiv ka K, hd E a = d → ∀ T : Finset (P ka K), (∀ V ∈ T, V ∉ S) → (∀ i V, V ∉ T → E i V = 0) →
      F (t + E) = w * ∏ V ∈ T, s V (Fin.append (fun i => E i V) 0) * s' V (fun i => E i V)) :
    ∑ᶠ (x : Fin a → B.HDiv ka K) (_ : (∀ i, ∀ z ∈ S, x i z = 0) ∧ hd x a = hd t a + d), F x =
      w * ∑ᶠ (x : Fin a → B.HDiv ka K) (_ : (∀ i, Off S (x i)) ∧ hd x a = d), ∏ᶠ (V) (_ : V ∉ S), s V (Fin.append (fun i => x i V) 0) * s' V (fun i => x i V) := by
  rw [← finsum_comp_equiv (Equiv.addLeft t), mul_finsum]
  refine finsum_congr fun E => ?_
  simp only [Equiv.coe_addLeft]
  have e : ((∀ i, ∀ z ∈ S, (t + E) i z = 0) ∧ hd (t + E) a = hd t a + d) ↔ (∀ i, ∀ z ∈ S, E i z = 0) ∧ hd E a = d := by
    rw [divisor_partial_sum_add, add_right_inj]
    refine and_congr_left' (forall_congr' fun i => forall_congr' fun z => forall_congr' fun hz => ?_)
    rw [Pi.add_apply, Finsupp.add_apply, ht i z hz, zero_add]
  rw [finsum_eq_if, finsum_eq_if]
  by_cases h : (∀ i, ∀ z ∈ S, E i z = 0) ∧ hd E a = d
  swap
  · rw [if_neg (mt e.1 h), if_neg (fun H => h ⟨fun i => (H.1 i).2, H.2⟩), mul_zero]
  let T : Finset (P ka K) := Finset.univ.biUnion fun i => (E i).support
  have t1 : ∀ V ∈ T, V ∉ S := fun V hV hS => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hV
    exact Finsupp.mem_support_iff.1 hi (h.1 i V hS)
  have t2 : ∀ i V, V ∉ T → E i V = 0 := fun i V hV => by
    by_contra H
    exact hV (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 H⟩)
  rw [if_pos (e.2 h), hF E h.2 T t1 t2]
  congr 1
  split_ifs with H
  · symm
    refine finprod_cond_eq_prod_of_cond_iff _ fun {V} hV => ⟨fun hS => by_contra fun hT => hV ?_, t1 V⟩
    have z : (fun i => E i V) = 0 := funext fun i => t2 i V hT
    have z' : (Fin.append (0 : Fin a → ℤ) (0 : Fin (m + 1) → ℤ)) = 0 := by
      funext i; induction i using Fin.addCases <;> simp
    rw [z, z', (hs V hS).1.1, (hs V hS).2.1, one_mul]
  · have : ∃ i V, E i V < 0 := by
      by_contra c
      push Not at c
      exact H ⟨fun i => ⟨fun V => c i V, h.1 i⟩, h.2⟩
    obtain ⟨i, V, hV⟩ := this
    have hT : V ∈ T := by_contra fun c => hV.ne (t2 i V c)
    refine Finset.prod_eq_zero hT ?_
    rw [(hs V (t1 V hT)).1.2.1, zero_mul]
    intro hD
    have := hD (a := i.castAdd (m + 1)) (b := Fin.natAdd a 0) (Fin.le_def.2 (by simp))
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply] at this
    omega

theorem de_torusShift_eq (m : ℕ) (E : Fin (a + 1) → B.HDiv ka K) :
    de (k := a + 1 + m) (Fin.append (m := a + 1) (n := m + 1) E (0 : Fin (m + 1) → B.HDiv ka K)) = de E + (m + 1) * hd E (a + 1) := by
  unfold de hd
  refine (Fin.sum_univ_add (a := a + 1) (b := m + 1) _).trans ?_
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, show B.HDiv.deg (0 : B.HDiv ka K) = 0 from (B.degHom ka K).map_zero,
    mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos i.2, Fin.val_castAdd]
  push_cast
  ring

def CanonicalTorusShift (a m : ℕ) (K0 : B.HDiv ka K) : Fin (a + 1 + m + 1) → B.HDiv ka K :=
  fun i => (if (i : ℕ) < a + 1 then -((m : ℤ) + 1) else ((i : ℕ) : ℤ) - (a + 1 + m : ℕ)) • K0

theorem append_zero_divisor_apply {b : ℕ} (E : Fin a → B.HDiv ka K) (V : P ka K) :
    (fun i => Fin.append E (0 : Fin b → B.HDiv ka K) i V) = Fin.append (fun i => E i V) 0 := by
  funext i; induction i using Fin.addCases <;> simp

theorem bd_mul_tp_canonicalTorusShift (m : ℕ) (pi : P ka K → Kˣ) (K0 : B.HDiv ka K) (E : Fin (a + 1) → B.HDiv ka K) :
    bd (tp pi (t0 a K0 + E)) (1 : Fam ka K (m + 1)) * tp pi (CanonicalTorusShift a m K0) =
      tp pi (t0 (a + 1 + m) K0 + Fin.append E (0 : Fin (m + 1) → B.HDiv ka K)) := by
  funext V
  rw [Pi.mul_apply, blockDiagonal_one_apply_eq_upperLeftEmbedding]
  unfold tp
  rw [upperLeftEmbedding_torus_power]
  refine (torus_power_add _ _ _).symm.trans (congrArg _ (funext fun i => ?_))
  refine Fin.addCases (m := a + 1) (n := m + 1) (fun i => ?_) (fun i => ?_) i
  · simp only [Pi.add_apply, Fin.append_left, CanonicalTorusShift, t0, Fin.val_castAdd, if_pos i.2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [Pi.add_apply, Fin.append_right, CanonicalTorusShift, t0, Fin.val_natAdd, Pi.zero_apply, add_zero, zero_add]
    rw [if_neg (by omega)]

theorem bd_tp_canonicalTorusShift_comm (m : ℕ) (pi : P ka K → Kˣ) (K0 : B.HDiv ka K) (x : Fam ka K (a + 1)) :
    bd x (1 : Fam ka K (m + 1)) * tp pi (CanonicalTorusShift a m K0) = tp pi (CanonicalTorusShift a m K0) * bd x (1 : Fam ka K (m + 1)) :=
  funext fun V => upperLeftEmbedding_comm_torusPow (m + 1) (pi V) (x V) _ (-((m : ℤ) + 1) * K0 V) fun i hi => by
    simp only [CanonicalTorusShift, if_pos hi, Finsupp.smul_apply, smul_eq_mul]

theorem itg_eq_zero_of_eq_zero {N : B.HDiv ka K} {d : ℤ} {f : Fam ka K k → Om} (h : ∀ g, IsAdelicFamily g → IsDeg g d → f g = 0) : DegreeClassIntegral N d f = 0 :=
  (itg_eq_mul_itg_of_eq_mul_on_deg (f' := f) (c := 0) fun g h1 h2 => by rw [h g h1 h2, zero_mul]).trans (zero_mul _)
end PadicSections.G.FunctionFieldLanglands.B2
