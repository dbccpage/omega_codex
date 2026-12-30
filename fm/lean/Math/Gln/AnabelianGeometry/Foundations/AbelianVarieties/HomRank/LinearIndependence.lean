import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.FiniteGeneration

noncomputable section

open Classical

namespace PadicSections.G.HomMatrixIndependence

open Matrix PadicSections.G.HomRankSetup PadicSections.G.PadicNormPowBound

variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {n n' : Type} [Fintype n] [Fintype n']

theorem mat_nsmul (mat : A → Matrix n' n ℚ_[l]) (hmadd : ∀ u w, mat (u + w) = mat u + mat w)
    (m : ℕ) (x : A) : mat (m • x) = (m : ℚ_[l]) • mat x := by
  have hm0 : mat 0 = 0 := by
    have h := hmadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let f : A →+ Matrix n' n ℚ_[l] := AddMonoidHom.mk' mat hmadd
  have := map_nsmul f m x
  rw [Nat.cast_smul_eq_nsmul]
  exact this

theorem nsmul_mem {H : Set A} (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H) (m : ℕ) {x : A}
    (hx : x ∈ H) : m • x ∈ H := by
  induction m with
  | zero => rw [zero_smul]; exact hH.1
  | succ m ih => rw [succ_nsmul]; exact (hH.2 _ ih _ hx).1

theorem cl4 {p : ℕ} (hp : p.Prime) {Hm H : Set A} (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H)
    (hpe : ∀ u ∈ Hm, ∃ e : ℕ, p ^ e • u ∈ H)
    (mat : A → Matrix n' n ℚ_[l]) (hmadd : ∀ u w, mat (u + w) = mat u + mat w)
    {N : ℕ} (e : Fin N ≃ n' × n) (rr : sub0 H hH →+ (Fin N → ℤ_[l]))
    (hrr : ∀ v k, (rr v k : ℚ_[l]) = mat v (e k).1 (e k).2) (hfin : Module.Finite ℤ (sub0 H hH))
    (hyp : ∀ u, (∀ i, (l : ℤ_[l]) ∣ rr u i) → ∃ u', u = l • u')
    (htf : ∀ (m : ℤ) (u : sub0 H hH), m • u = 0 → m = 0 ∨ u = 0)
    (s : ℕ) (u : Fin s → A) (hu : ∀ i, u i ∈ Hm) (hind : LinearIndependent ℤ u) :
    LinearIndependent ℚ_[l] (fun i => mat (u i)) := by
  choose ee hee using fun i => hpe _ (hu i)
  set E := ∑ i, ee i
  have hvH : ∀ i, p ^ E • u i ∈ H := by
    intro i
    have hle : ee i ≤ E := Finset.single_le_sum (fun j _ => Nat.zero_le (ee j)) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact nsmul_mem hH _ (hee i)
  let v : Fin s → sub0 H hH := fun i => ⟨p ^ E • u i, hvH i⟩
  have hpE : ((p ^ E : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
  have hvind : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp (sub0 H hH).subtype.toIntLinearMap
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 : ∑ j, (g j * ((p ^ E : ℕ) : ℤ)) • u j = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, natCast_zsmul]
      rfl
    have := Fintype.linearIndependent_iff.1 hind _ h2 i
    exact (mul_eq_zero.1 this).resolve_right hpE
  have hD := PadicSections.G.HomBasisIndependence.indep rr hyp htf v hvind
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  set P : ℚ_[l] := ((p ^ E : ℕ) : ℚ_[l])
  have hP : P ≠ 0 := by simp only [P]; exact_mod_cast pow_ne_zero _ hp.ne_zero
  choose K hK using fun j => exists_pow_mul (l := l) (c j / P)
  set K0 := ∑ j, K j
  have hK0 : ∀ j, ‖(l : ℚ_[l]) ^ K0 * (c j / P)‖ ≤ 1 := by
    intro j
    have hle : K j ≤ K0 := Finset.single_le_sum (fun j _ => Nat.zero_le (K j)) (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, norm_mul]
    exact mul_le_one₀ (norm_pow_le _) (norm_nonneg _) (hK j)
  let g : Fin s → ℤ_[l] := fun j => ⟨(l : ℚ_[l]) ^ K0 * (c j / P), hK0 j⟩
  have hmv : ∀ j, mat (v j) = P • mat (u j) := fun j => mat_nsmul mat hmadd _ _
  have hg : ∑ j, g j • rr (v j) = 0 := by
    funext k
    rw [Finset.sum_apply, Pi.zero_apply]
    rw [← PadicInt.coe_eq_zero, PadicInt.coe_sum]
    have e1 : ∀ j, (((g j • rr (v j)) k : ℤ_[l]) : ℚ_[l]) =
        (l : ℚ_[l]) ^ K0 * (c j * mat (u j) (e k).1 (e k).2) := by
      intro j
      rw [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, hrr, hmv j, Matrix.smul_apply, smul_eq_mul]
      show (l : ℚ_[l]) ^ K0 * (c j / P) * (P * _) = _
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum]
    have e2 := congrFun (congrFun hc (e k).1) (e k).2
    rw [Matrix.zero_apply, Matrix.sum_apply] at e2
    simp only [Matrix.smul_apply, smul_eq_mul] at e2
    rw [e2, mul_zero]
  have hgi := hD g hg i
  have h2 : ((g i : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hgi]; rfl
  change (l : ℚ_[l]) ^ K0 * (c i / P) = 0 at h2
  have hl : (l : ℚ_[l]) ^ K0 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have := (mul_eq_zero.1 h2).resolve_left hl
  exact (div_eq_zero_iff.1 this).resolve_right hP

end PadicSections.G.HomMatrixIndependence
