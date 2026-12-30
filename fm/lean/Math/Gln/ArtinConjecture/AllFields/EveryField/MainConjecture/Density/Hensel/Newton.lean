import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Flag.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.ParallelDensity.HenselNewtonIteration
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open MvPowerSeries (X C constantCoeff pderiv)
variable {σ R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

theorem closed (J : Ideal S) {x : S} (h : ∀ e : ℕ, x ∈ J ⊔ maximalIdeal S ^ e) : x ∈ J := by
  have : IsHausdorff (maximalIdeal S) (S ⧸ J) := .of_le_jacobson _ _ (maximalIdeal_le_jacobson ⊥)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus this _ fun e => SModEq.zero.2 ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h e)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  simpa [Algebra.smul_def] using Submodule.smul_mem_smul hb (Submodule.mem_top (x := (1 : S ⧸ J)))

theorem adic_induction [Fintype σ] (E : MvPowerSeries σ R →+ S) (J : ℕ → Ideal S)
    (top : J 0 = ⊤) (const : ∀ c, E (C c) = 0) (step : ∀ e, (∀ g, E g ∈ J e) → ∀ i g, E (g * X i) ∈ J (e + 1)) :
    ∀ e g, E g ∈ J e := by
  intro e
  induction e with
  | zero => simp [top]
  | succ e ih =>
    intro g
    obtain ⟨u, hu, -⟩ := ArtinSoluble.Iwasawa.Adic.exists_decomp g
    rw [hu, map_add, const, zero_add, map_sum]
    exact Ideal.sum_mem _ fun i _ => step e ih i (u i)

theorem mem_right {I J : Ideal S} {x : S} (h : x ∈ I * J) : x ∈ J := (Ideal.mul_le.2 fun a _ _ hb => J.mul_mem_left a hb) h

variable [Algebra R S]

theorem map_C (v : MvPowerSeries σ R →ₐ[R] S) (c : R) : v (C c) = algebraMap R S c := by
  simpa [MvPowerSeries.algebraMap_apply] using v.commutes c

theorem map_X (z : MvPowerSeries σ R →ₐ[R] S) [IsLocalHom z] (i : σ) : z (X i) ∈ maximalIdeal S :=
  fun u => by
    have h : (0 : R) = 1 := by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using isUnit_of_map_unit z _ u
    simpa using congrArg (algebraMap R S) h

theorem isLocalHom_of [Fintype σ] (z v : MvPowerSeries σ R →ₐ[R] S) [IsLocalHom z] (h : ∀ i, v (X i) ∈ maximalIdeal S) :
    IsLocalHom v where
  map_nonunit g u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    by_contra n
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Iwasawa.Adic.exists_decomp g
    have a : v (C (constantCoeff g)) ∈ maximalIdeal S := by
      rw [map_C, ← map_C z]
      exact fun t => n (by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using isUnit_of_map_unit z _ t)
    have b : v g ∈ maximalIdeal S := by
      rw [hw, map_add, map_sum]
      exact add_mem a (Ideal.sum_mem _ fun i _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (h i))
    exact (mem_maximalIdeal _).1 b u

variable [Fintype σ] (v w : MvPowerSeries σ R →ₐ[R] S) (H : Ideal S)

theorem diff (hH : ∀ i, w (X i) - v (X i) ∈ H) (hv : ∀ i, v (X i) ∈ maximalIdeal S) (g : MvPowerSeries σ R) :
    w g - v g ∈ H := by
  refine closed H fun e => adic_induction (w.toLinearMap.toAddMonoidHom - v.toLinearMap.toAddMonoidHom)
    (fun e => H ⊔ maximalIdeal S ^ e) (by simp) (fun c => by simp [map_C]) (fun e ih i g => ?_) e g
  have := ih g
  simp only [AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply, map_mul] at this ⊢
  rw [show w g * w (X i) - v g * v (X i) = (w (X i) - v (X i)) * w g + v (X i) * (w g - v g) by ring]
  refine add_mem (Ideal.mem_sup_left (H.mul_mem_right _ (hH i))) ?_
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.1 this
  rw [← eq, mul_add, pow_succ']
  exact add_mem (Ideal.mem_sup_left (H.mul_mem_left _ ha)) (Ideal.mem_sup_right (Ideal.mul_mem_mul (hv i) hb))

theorem taylor (hH : ∀ i, w (X i) - v (X i) ∈ H) (hv : ∀ i, v (X i) ∈ maximalIdeal S) (g : MvPowerSeries σ R) :
    w g - v g - ∑ i, v (CompatibilityTheory.MvPowerSeries.pderiv R i g) * (w (X i) - v (X i)) ∈ H * H := by
  classical
  let E : MvPowerSeries σ R →+ S :=
    AddMonoidHom.mk' (fun g => w g - v g - ∑ i, v (CompatibilityTheory.MvPowerSeries.pderiv R i g) * (w (X i) - v (X i))) fun a b => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  refine closed (H * H) fun e => adic_induction E
    (fun e => H * H ⊔ maximalIdeal S ^ e) (by simp) (fun c => by simp [E, map_C]) (fun e ih i g => ?_) e g
  have key : E (g * X i) = v (X i) * E g + (w (X i) - v (X i)) * (w g - v g) := by
    have : ∀ j, v (CompatibilityTheory.MvPowerSeries.pderiv R j (g * X i)) * (w (X j) - v (X j)) =
        v (X i) * (v (CompatibilityTheory.MvPowerSeries.pderiv R j g) * (w (X j) - v (X j))) + (if j = i then v g * (w (X i) - v (X i)) else 0) := fun j => by
      rw [Derivation.leibniz, MvPowerSeries.pderiv_X, smul_eq_mul, smul_eq_mul]
      rcases eq_or_ne j i with rfl | ne
      · simp; ring
      · simp [ne, Ne.symm ne]; ring
    simp only [E, AddMonoidHom.mk'_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul]
    ring
  rw [key]
  refine add_mem ?_ (Ideal.mem_sup_left (Ideal.mul_mem_mul (hH i) (diff v w H hH hv g)))
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.1 (ih g)
  rw [← eq, mul_add, pow_succ']
  exact add_mem (Ideal.mem_sup_left ((H * H).mul_mem_left _ ha)) (Ideal.mem_sup_right (Ideal.mul_mem_mul (hv i) hb))

section
variable {κ : Type} [Fintype κ] [IsAdicComplete (maximalIdeal S) S]
variable (z : MvPowerSeries σ R →ₐ[R] S) [IsLocalHom z] (g : κ → MvPowerSeries σ R) (J : Matrix κ σ S) (P : Matrix σ κ S) (c : S)

theorem step [DecidableEq κ] (JP : J * P = c • 1) (hJ : ∀ k i, z (CompatibilityTheory.MvPowerSeries.pderiv R i (g k)) - J k i ∈ Ideal.span {c} * maximalIdeal S)
    (v : MvPowerSeries σ R →ₐ[R] S) (near : ∀ i, v (X i) - z (X i) ∈ Ideal.span {c} * maximalIdeal S) {e : ℕ}
    (res : ∀ k, v (g k) ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + 1)) :
    ∃ w : MvPowerSeries σ R →ₐ[R] S, (∀ i, w (X i) - z (X i) ∈ Ideal.span {c} * maximalIdeal S) ∧
      (∀ i, w (X i) - v (X i) ∈ maximalIdeal S ^ (e + 1)) ∧ ∀ k, w (g k) ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + 2) := by
  choose u hu hvu using fun k => Ideal.mem_span_singleton_mul.1 (res k)
  let h : σ → S := fun i => -∑ k, P i k * (c * u k)
  have hh : ∀ i, h i ∈ Ideal.span {c} * maximalIdeal S ^ (e + 1) := fun i =>
    neg_mem (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) (hu k)))
  have pm : maximalIdeal S ^ (e + 1) ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero e)
  have hv : ∀ i, v (X i) ∈ maximalIdeal S := fun i => by
    have a : v (X i) - z (X i) ∈ maximalIdeal S := mem_right (near i)
    have b := add_mem (map_X z i) a
    rwa [add_sub_cancel] at b
  obtain ⟨w, hw⟩ := exists_eval (R := R) (maximalIdeal S) (fun i => v (X i) + h i) fun i => add_mem (hv i) (pm (mem_right (hh i)))
  refine ⟨w, fun i => ?_, fun i => ?_, fun k => ?_⟩
  · rw [hw, show v (X i) + h i - z (X i) = (v (X i) - z (X i)) + h i by ring]
    exact add_mem (near i) (Ideal.mul_mono le_rfl pm (hh i))
  · rw [hw, add_sub_cancel_left]
    exact mem_right (hh i)
  have t := taylor v w (Ideal.span {c} * maximalIdeal S ^ (e + 1)) (fun i => by simpa [hw] using hh i) hv (g k)
  have d : ∀ i, v (CompatibilityTheory.MvPowerSeries.pderiv R i (g k)) - J k i ∈ Ideal.span {c} * maximalIdeal S := fun i => by
    simpa using add_mem (diff z v _ near (map_X z) (CompatibilityTheory.MvPowerSeries.pderiv R i (g k))) (hJ k i)
  have Jh : ∑ i, J k i * h i = -(c * c * u k) := by
    change J.mulVec (-P.mulVec fun l => c * u l) k = _
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, JP, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have CC : Ideal.span {c} * Ideal.span {c} = Ideal.span {c * c} := Ideal.span_singleton_mul_span_singleton c c
  have t' : w (g k) - v (g k) - ∑ i, v (CompatibilityTheory.MvPowerSeries.pderiv R i (g k)) * h i ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + 2) := by
    have le : (Ideal.span {c} * maximalIdeal S ^ (e + 1)) * (Ideal.span {c} * maximalIdeal S ^ (e + 1)) ≤ Ideal.span {c * c} * maximalIdeal S ^ (e + 2) := ?_
    · simpa [hw] using le t
    rw [mul_mul_mul_comm, CC, ← pow_add]
    exact Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right (by omega))
  have s : ∑ i, (v (CompatibilityTheory.MvPowerSeries.pderiv R i (g k)) - J k i) * h i ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + 2) := by
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [← CC, show e + 2 = 1 + (e + 1) by omega, pow_add, pow_one, ← mul_mul_mul_comm]
    exact Ideal.mul_mem_mul (d i) (hh i)
  convert add_mem t' s using 1
  simp only [sub_mul, Finset.sum_sub_distrib, Jh, ← hvu k]
  ring

theorem newton [DecidableEq κ] (JP : J * P = c • 1) (hJ : ∀ k i, z (CompatibilityTheory.MvPowerSeries.pderiv R i (g k)) - J k i ∈ Ideal.span {c} * maximalIdeal S)
    {e : ℕ} (res : ∀ k, z (g k) ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + 1)) :
    ∃ v : MvPowerSeries σ R →ₐ[R] S, IsLocalHom v ∧ (∀ k, v (g k) = 0) ∧ ∀ a, v a - z a ∈ maximalIdeal S ^ (e + 1) := by
  let T := fun (n : ℕ) => {v : MvPowerSeries σ R →ₐ[R] S // (∀ i, v (X i) - z (X i) ∈ Ideal.span {c} * maximalIdeal S) ∧
    ∀ k, v (g k) ∈ Ideal.span {c * c} * maximalIdeal S ^ (e + n + 1)}
  choose f h1 h2 h3 using fun n (v : T n) => step z g J P c JP hJ v.1 v.2.1 v.2.2
  let s : (n : ℕ) → T n := fun n => Nat.rec ⟨z, by simp, res⟩ (fun n v => ⟨f n v, h1 n v, h3 n v⟩) n
  have su : ∀ n i, (s (n + 1)).1 (X i) - (s n).1 (X i) ∈ maximalIdeal S ^ (e + n + 1) := fun n i => h2 n (s n) i
  have co : ∀ i m n, m ≤ n → (s m).1 (X i) - (s n).1 (X i) ∈ maximalIdeal S ^ (e + m + 1) := fun i m n le => by
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      have a : (s (n + 1)).1 (X i) - (s n).1 (X i) ∈ maximalIdeal S ^ (e + m + 1) := Ideal.pow_le_pow_right (show e + m + 1 ≤ e + n + 1 by omega) (su n i)
      simpa using sub_mem ih a
  choose L hL using fun i => ArtinSoluble.Iwasawa.Adic.exists_lim (maximalIdeal S) (fun n => (s n).1 (X i))
    fun m n le => Ideal.pow_le_pow_right (by omega) (co i m n le)
  have Lz : ∀ i, L i - z (X i) ∈ maximalIdeal S ^ (e + 1) := fun i => by
    have a : (s 0).1 (X i) - (s (e + 1)).1 (X i) ∈ maximalIdeal S ^ (e + 1) := co i 0 (e + 1) (Nat.zero_le _)
    have := sub_mem (neg_mem (hL i (e + 1))) a
    convert this using 1
    change _ = -((s (e + 1)).1 (X i) - L i) - (z (X i) - (s (e + 1)).1 (X i))
    ring
  have Lm : ∀ i, L i ∈ maximalIdeal S := fun i => by
    have a : L i - z (X i) ∈ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero e) (Lz i)
    have b := add_mem (map_X z i) a
    rwa [add_sub_cancel] at b
  obtain ⟨v, hv⟩ := exists_eval (R := R) (maximalIdeal S) L Lm
  refine ⟨v, isLocalHom_of z v fun i => hv i ▸ Lm i, fun k => ?_, diff z v _ (fun i => hv i ▸ Lz i) (map_X z)⟩
  refine ArtinSoluble.Iwasawa.Adic.eq_zero (maximalIdeal S) fun n => ?_
  have a := diff v (s n).1 (maximalIdeal S ^ n) (fun i => hv i ▸ hL i n) (fun i => hv i ▸ Lm i) (g k)
  have b : (s n).1 (g k) ∈ maximalIdeal S ^ n :=
    Ideal.pow_le_pow_right (by omega) (mem_right ((s n).2.2 k) : _ ∈ maximalIdeal S ^ (e + n + 1))
  have d := sub_mem b a
  rwa [sub_sub_cancel] at d

end

variable (z : MvPowerSeries σ R →ₐ[R] S) [IsLocalHom z]

theorem map_pow_mem [IsLocalRing R] (n : ℕ) (a : MvPowerSeries σ R) (h : a ∈ maximalIdeal (MvPowerSeries σ R) ^ n) : z a ∈ maximalIdeal S ^ n := by
  have le : (maximalIdeal (MvPowerSeries σ R)).map z ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.2 fun b hb u => (mem_maximalIdeal _).1 hb (isUnit_of_map_unit z _ u)
  have := Ideal.mem_map_of_mem z h
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono le n this

theorem pderiv_pow_mem [IsLocalRing R] (i : σ) : ∀ (n : ℕ) (a : MvPowerSeries σ R),
    a ∈ maximalIdeal (MvPowerSeries σ R) ^ (n + 1) → z (CompatibilityTheory.MvPowerSeries.pderiv R i a) ∈ maximalIdeal S ^ n
  | 0, _, _ => by simp
  | n + 1, a, h => by
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun x y hx hy => by simpa using add_mem hx hy
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pow_succ']
    refine add_mem ?_ (Ideal.mul_mem_mul (by simpa using map_pow_mem z 1 y (by simpa using hy)) (pderiv_pow_mem i n x hx))
    exact pow_succ' (maximalIdeal S) n ▸ Ideal.mul_mem_right _ _ (map_pow_mem z (n + 1) x hx)

end ArtinAllFields.EF.MC.ParallelDensity.HenselNewtonIteration
