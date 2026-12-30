import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.UnitBall
noncomputable section
open Classical
namespace PadicSections.G.TiltConstruction
variable {C : Type} [NormedField C] [IsUltrametricDist C] {l : ℕ} [Fact l.Prime]
  [Fact ¬ IsUnit (l : ball C)] [IsAdicComplete (Ideal.span {(l : ball C)}) (ball C)]

def ofSeq (s : ℕ → ball C) (hs : ∀ n, s (n + 1) ^ l = s n) : PreTilt (ball C) l :=
  Perfection.quotientMulEquiv l (Ideal.span {(l : ball C)}) (⟨s, hs⟩ : Perfection (ball C) l)

theorem coeff_ofSeq (s : ℕ → ball C) (hs : ∀ n, s (n + 1) ^ l = s n) (n : ℕ) :
    PreTilt.coeff n (ofSeq s hs) = Ideal.Quotient.mk _ (s n) := rfl

theorem compatible_seq_pow_eq_zeroth (s : ℕ → ball C) (hs : ∀ n, s (n + 1) ^ l = s n) (n : ℕ) : s n ^ l ^ n = s 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hs, ih]

theorem untilt_ofSeq (s : ℕ → ball C) (hs : ∀ n, s (n + 1) ^ l = s n) :
    PreTilt.untilt (ofSeq s hs) = s 0 := by
  show Perfection.teichmuller l (Ideal.span {(l : ball C)}) (ofSeq s hs) = s 0
  exact Perfection.teichmuller_spec fun n => ⟨s n, rfl, by rw [compatible_seq_pow_eq_zeroth s hs n]; exact SModEq.rfl⟩

def rt (n : ℕ) (x : PreTilt (ball C) l) : PreTilt (ball C) l :=
  (frobeniusEquiv (PreTilt (ball C) l) l).symm^[n] x

def seq (x : PreTilt (ball C) l) (n : ℕ) : ball C := PreTilt.untilt (rt n x)

theorem preTiltRoot_succ_pow (n : ℕ) (x : PreTilt (ball C) l) : rt (n + 1) x ^ l = rt n x := by
  rw [rt, Function.iterate_succ_apply', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  rfl

theorem preTilt_seq_succ_pow (x : PreTilt (ball C) l) (n : ℕ) : seq x (n + 1) ^ l = seq x n := by
  rw [seq, seq, ← map_pow, preTiltRoot_succ_pow]

theorem seq_pow (x : PreTilt (ball C) l) (n : ℕ) : seq x n ^ l ^ n = PreTilt.untilt x :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

theorem ofSeq_seq (x : PreTilt (ball C) l) : ofSeq (seq x) (preTilt_seq_succ_pow x) = x := by
  apply Perfection.ext
  intro n
  change PreTilt.coeff n _ = PreTilt.coeff n x
  rw [coeff_ofSeq, seq, PreTilt.mk_untilt_eq_coeff_zero, rt,
    PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

theorem ofSeq_zero : ofSeq (l := l) (fun _ => (0 : ball C))
    (fun _ => zero_pow (Fact.out : l.Prime).ne_zero) = 0 := by
  apply Perfection.ext
  intro n
  change PreTilt.coeff n _ = PreTilt.coeff n 0
  rw [coeff_ofSeq, map_zero, map_zero]

theorem untilt_ne_zero {x : PreTilt (ball C) l} (hx : x ≠ 0) : PreTilt.untilt x ≠ 0 := by
  intro h
  apply hx
  have hs : seq x = fun _ => 0 := by
    funext n
    have := seq_pow x n
    rw [h] at this
    exact pow_eq_zero_iff (pow_ne_zero n (Nat.Prime.ne_zero (Fact.out : l.Prime))) |>.1 this
  rw [← ofSeq_seq x]
  simp only [hs]
  exact ofSeq_zero

theorem coeff_eq_mk_seq (x : PreTilt (ball C) l) (n : ℕ) :
    PreTilt.coeff n x = Ideal.Quotient.mk _ (seq x n) := by
  rw [seq, PreTilt.mk_untilt_eq_coeff_zero, rt, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

theorem untilt_eq_zero_iff {x : PreTilt (ball C) l} : PreTilt.untilt x = 0 ↔ x = 0 := by
  refine ⟨fun h => by_contra fun hx => untilt_ne_zero hx h, fun h => ?_⟩
  rw [h, ← ofSeq_zero (C := C) (l := l), untilt_ofSeq]

theorem preTilt_isDomain : IsDomain (PreTilt (ball C) l) := by
  have : NoZeroDivisors (PreTilt (ball C) l) := ⟨fun {x y} h => by
    have h2 := congrArg PreTilt.untilt h
    rw [map_mul, (untilt_eq_zero_iff (x := 0)).2 rfl] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (untilt_eq_zero_iff.1 h3)
    · exact Or.inr (untilt_eq_zero_iff.1 h3)⟩
  have : Nontrivial (PreTilt (ball C) l) :=
    CharP.nontrivial_of_char_ne_one (v := l) (Fact.out : l.Prime).ne_one
  exact NoZeroDivisors.to_isDomain _

theorem norm_seq_pow (x : PreTilt (ball C) l) (n : ℕ) :
    ‖((seq x n : ball C) : C)‖ ^ l ^ n = ‖((PreTilt.untilt x : ball C) : C)‖ := by
  rw [← seq_pow x n, ← norm_pow]; rfl

theorem preTilt_dvd_of_norm_untilt_le {f g : PreTilt (ball C) l} (hg : g ≠ 0)
    (h : ‖((PreTilt.untilt f : ball C) : C)‖ ≤ ‖((PreTilt.untilt g : ball C) : C)‖) :
    ∃ q, f = g * q := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hv : ∀ n, ((seq g n : ball C) : C) ≠ 0 := fun n hz => by
    apply untilt_ne_zero hg
    rw [← seq_pow g n]
    have : seq g n = 0 := Subtype.ext hz
    rw [this, zero_pow (pow_ne_zero n hl0)]
  have hq : ∀ n, ‖((seq f n : ball C) : C) / (seq g n : C)‖ ≤ 1 := fun n => by
    rw [norm_div, div_le_one (norm_pos_iff.2 (hv n))]
    have := h
    rw [← norm_seq_pow f n, ← norm_seq_pow g n] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero n hl0)).1 this
  let q : ℕ → ball C := fun n => ⟨_, hq n⟩
  have hqc : ∀ n, q (n + 1) ^ l = q n := fun n => by
    apply Subtype.ext
    change (((seq f (n+1) : ball C) : C) / (seq g (n+1) : C)) ^ l = ((seq f n : ball C) : C) / (seq g n : C)
    rw [div_pow, ← preTilt_seq_succ_pow f n, ← preTilt_seq_succ_pow g n]
    push_cast; rfl
  refine ⟨ofSeq q hqc, ?_⟩
  apply Perfection.ext
  intro n
  change PreTilt.coeff n f = PreTilt.coeff n (g * ofSeq q hqc)
  rw [map_mul, coeff_ofSeq, coeff_eq_mk_seq, coeff_eq_mk_seq, ← map_mul]
  congr 1
  apply Subtype.ext
  change ((seq f n : ball C) : C) = (seq g n : C) * ((seq f n : C) / (seq g n : C))
  field_simp [hv n]

end PadicSections.G.TiltConstruction
