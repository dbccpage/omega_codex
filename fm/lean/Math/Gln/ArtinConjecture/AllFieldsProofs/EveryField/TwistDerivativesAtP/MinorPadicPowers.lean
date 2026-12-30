import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.AdicMembership
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem minor_zpow {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B)) (u : AdjoinRoot Q)
    (hu : u - 1 ∈ Ideal.span {AdjoinRoot.root Q} ⊔ (maximalIdeal B).map (algebraMap B (AdjoinRoot Q))) :
    ∃ P : Multiplicative ℤ_[p] →* AdjoinRoot Q, P (Multiplicative.ofAdd 1) = u ∧
      ∀ (j : Fin (AdjoinRoot.powerBasis' d.monic).dim) (e : ℕ) (t : Multiplicative ℤ_[p]), ∀ᶠ t' in nhds t,
        (AdjoinRoot.powerBasis' d.monic).basis.repr (P t') j - (AdjoinRoot.powerBasis' d.monic).basis.repr (P t) j ∈ maximalIdeal B ^ e := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hAC : IsAdicComplete (maximalIdeal B) (AdjoinRoot Q) :=
    tw_isAdicComplete (AdjoinRoot.powerBasis' d.monic).basis (maximalIdeal B)
  set M : Ideal (AdjoinRoot Q) := (maximalIdeal B).map (algebraMap B (AdjoinRoot Q)) with hM
  set c := Q.natDegree + 1 with hc
  have hpB : (p : B) ∈ maximalIdeal B := tw_p_mem p B PComplete.out
  have hpK : ((p : ℕ) : AdjoinRoot Q) ∈ Ideal.span {AdjoinRoot.root Q} ⊔ M := by
    apply Ideal.mem_sup_right
    have h0 := Ideal.mem_map_of_mem (algebraMap B (AdjoinRoot Q)) hpB
    rwa [map_natCast] at h0
  have hKM : ∀ n, (Ideal.span {AdjoinRoot.root Q} ⊔ M) ^ (c * n) ≤ M ^ n := by
    intro n
    rw [pow_mul]
    exact Ideal.pow_right_mono (tw_K_pow_le d) n
  have hsm : ∀ n (x : AdjoinRoot Q), x ∈ M ^ n ↔
      x ∈ (maximalIdeal B ^ n) • (⊤ : Submodule B (AdjoinRoot Q)) := by
    intro n x
    rw [Ideal.smul_top_eq_map, Ideal.map_pow, Submodule.restrictScalars_mem]
  have hR : ∀ (n m m' : ℕ) (a : ℤ_[p]), (m : ZMod (p ^ (c * n))) = PadicInt.toZModPow (c * n) a →
      (m' : ZMod (p ^ (c * n))) = PadicInt.toZModPow (c * n) a → u ^ m - u ^ m' ∈ M ^ n := by
    intro n m m' a h h'
    have hmm : m ≡ m' [MOD p ^ (c * n)] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h.trans h'.symm)
    exact hKM n (Ideal.pow_le_pow_right (Nat.le_succ _) (tw_pow_sub_pow hp hpK hu _ hmm))
  have hdown : ∀ (k k' : ℕ) (m : ℕ) (a : ℤ_[p]), k' ≤ k → (m : ZMod (p ^ k)) = PadicInt.toZModPow k a →
      (m : ZMod (p ^ k')) = PadicInt.toZModPow k' a := by
    intro k k' m a hk h
    rw [← PadicInt.zmod_cast_comp_toZModPow k' k hk, RingHom.comp_apply, ← h, map_natCast]
  have hN : ∀ (a : ℤ_[p]) (n : ℕ), (((PadicInt.toZModPow (c * n) a).val : ℕ) : ZMod (p ^ (c * n))) =
      PadicInt.toZModPow (c * n) a := fun a n => ZMod.natCast_zmod_val _
  have hlim : ∀ a : ℤ_[p], ∃ L : AdjoinRoot Q, ∀ (n m : ℕ),
      (m : ZMod (p ^ (c * n))) = PadicInt.toZModPow (c * n) a → u ^ m - L ∈ M ^ n := by
    intro a
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal B)
      (fun n => u ^ (PadicInt.toZModPow (c * n) a).val) (by
        intro m n hmn
        rw [SModEq.sub_mem, ← hsm]
        exact hR m _ _ a (hN a m) (hdown _ _ _ a (Nat.mul_le_mul_left c hmn) (hN a n)))
    refine ⟨L, fun n m hm => ?_⟩
    have h1 := (hsm n _).mpr (SModEq.sub_mem.mp (hL n))
    have h2 := hR n m _ a hm (hN a n)
    have e : u ^ m - L = (u ^ m - u ^ (PadicInt.toZModPow (c * n) a).val) +
        (u ^ (PadicInt.toZModPow (c * n) a).val - L) := by ring
    rw [e]
    exact Ideal.add_mem _ h2 h1
  choose L hL using hlim
  have haus : ∀ x : AdjoinRoot Q, (∀ n, x ∈ M ^ n) → x = 0 := by
    intro x hx
    exact IsHausdorff.haus' (I := maximalIdeal B) x (fun n => by
      rw [SModEq.sub_mem, sub_zero, ← hsm]
      exact hx n)
  refine ⟨{ toFun := fun t => L (Multiplicative.toAdd t), map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · show L 0 = 1
    have h := haus (1 - L 0) (fun n => by
      have h1 := hL 0 n 0 (by rw [Nat.cast_zero, map_zero])
      rwa [pow_zero] at h1)
    exact (sub_eq_zero.mp h).symm
  · intro s t
    show L (Multiplicative.toAdd s + Multiplicative.toAdd t) =
      L (Multiplicative.toAdd s) * L (Multiplicative.toAdd t)
    generalize Multiplicative.toAdd s = a
    generalize Multiplicative.toAdd t = b
    have h := haus (L a * L b - L (a + b)) (fun n => by
      have h1 := hL (a + b) n ((PadicInt.toZModPow (c * n) a).val + (PadicInt.toZModPow (c * n) b).val)
        (by rw [Nat.cast_add, hN, hN, map_add])
      have h2 := hL a n _ (hN a n)
      have h3 := hL b n _ (hN b n)
      have e : L a * L b - L (a + b) =
          (u ^ ((PadicInt.toZModPow (c * n) a).val + (PadicInt.toZModPow (c * n) b).val) - L (a + b)) -
          u ^ (PadicInt.toZModPow (c * n) a).val * (u ^ (PadicInt.toZModPow (c * n) b).val - L b) -
          (u ^ (PadicInt.toZModPow (c * n) a).val - L a) * L b := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ h3)) (Ideal.mul_mem_right _ _ h2))
    exact (sub_eq_zero.mp h).symm
  · show L 1 = u
    have h := haus (u - L 1) (fun n => by
      have h1 := hL 1 n 1 (by rw [Nat.cast_one, map_one])
      rwa [pow_one] at h1)
    exact (sub_eq_zero.mp h).symm
  · intro j e t
    have hU : {x : ℤ_[p] | PadicInt.toZModPow (c * e) x =
        PadicInt.toZModPow (c * e) (Multiplicative.toAdd t)} ∈ nhds (Multiplicative.toAdd t) := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ (-((c * e : ℕ) : ℤ)) := zpow_pos (by exact_mod_cast hp.pos) _
      filter_upwards [Metric.ball_mem_nhds _ hpos] with x hx
      have hx' : x - Multiplicative.toAdd t ∈ Ideal.span {(p : ℤ_[p]) ^ (c * e)} := by
        rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact hx.le
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hx'
      exact hx'
    filter_upwards [continuous_toAdd.continuousAt.preimage_mem_nhds hU] with t' ht'
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have h1 := hL (Multiplicative.toAdd t') e _ ((hN _ e).trans ht'.symm)
    have h2 := hL (Multiplicative.toAdd t) e _ (hN _ e)
    have h3 : L (Multiplicative.toAdd t') - L (Multiplicative.toAdd t) ∈ M ^ e := by
      have ee : L (Multiplicative.toAdd t') - L (Multiplicative.toAdd t) =
          (u ^ (PadicInt.toZModPow (c * e) (Multiplicative.toAdd t)).val - L (Multiplicative.toAdd t)) -
          (u ^ (PadicInt.toZModPow (c * e) (Multiplicative.toAdd t)).val - L (Multiplicative.toAdd t')) := by ring
      rw [ee]
      exact Ideal.sub_mem _ h2 h1
    rw [hsm, tw_mem_smul_top_iff (AdjoinRoot.powerBasis' d.monic).basis] at h3
    simpa using h3 j

end ArtinAllFieldsProofs.KuranishiAtP
