import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Polynomial Filter MvPowerSeries
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s q : ℕ} {z : OE E}

section
variable {S : Type} [CommRing S] (Q : Ideal S)
def EntriesInIdeal₂ (M : Matrix (Fin a) (Fin a) S) : Prop := ∀ i j, M i j ∈ Q
variable {Q}
lemma EntriesInIdeal₂.mul_l {A : Matrix (Fin a) (Fin a) S} (h : EntriesInIdeal₂ Q A) (B : Matrix (Fin a) (Fin a) S) : EntriesInIdeal₂ Q (B * A) :=
  fun i j => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Q.mul_mem_left _ (h k j)
lemma EntriesInIdeal₂.mul_r {A : Matrix (Fin a) (Fin a) S} (h : EntriesInIdeal₂ Q A) (B : Matrix (Fin a) (Fin a) S) : EntriesInIdeal₂ Q (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Q.mul_mem_right _ (h i k)
lemma EntriesInIdeal₂.sub {A B : Matrix (Fin a) (Fin a) S} (h : EntriesInIdeal₂ Q A) (h' : EntriesInIdeal₂ Q B) : EntriesInIdeal₂ Q (A - B) :=
  fun i j => by rw [Matrix.sub_apply]; exact Q.sub_mem (h i j) (h' i j)
end

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (fd : FiniteDimensional ℚ_[l] E)
  (U : IsUniversalTameLiftingPair q z R Φ σ) (m : Fin s → ℕ) (hn : ∑ j, m j = a) (c : Fin s → OE E) (hc : IsRegularTameRootsOfUnity q c)
include fd U hn hc

theorem dim : (a ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ))) := by
  classical
  set S := mvPowerSeriesCompleteLocal fd (Fin a × Fin a)
  let π0 : Fin a → Fin s := fun i => (e0 m hn i).1
  let w : Matrix (Fin a) (Fin a) S.R := fun i j => if π0 i ≠ π0 j then (X (i, j) : S.R) else 0
  let z' : Matrix (Fin a) (Fin a) S.R := fun i j => if π0 i = π0 j then (X (i, j) : S.R) else 0
  let DS : Matrix (Fin a) (Fin a) S.R := Matrix.diagonal fun i => algebraMap (OE E) S.R (c (π0 i))
  let ZS : Matrix (Fin a) (Fin a) S.R := Matrix.scalar (Fin a) (algebraMap (OE E) S.R z)
  have Xm : ∀ i, (X i : S.R) ∈ maximalIdeal S.R := fun i => X_max fd i
  have w1 : ∀ i j, π0 i ≠ π0 j → w i j = X (i, j) := fun i j e => if_pos e
  have w0 : ∀ i j, π0 i = π0 j → w i j = 0 := fun i j e => if_neg (not_not.2 e)
  have z1 : ∀ i j, π0 i = π0 j → z' i j = X (i, j) := fun i j e => if_pos e
  have z0 : ∀ i j, π0 i ≠ π0 j → z' i j = 0 := fun i j e => if_neg e
  have wm : ∀ i j, w i j ∈ maximalIdeal S.R := fun i j => by
    by_cases e : π0 i = π0 j
    · rw [w0 i j e]; exact zero_mem _
    · rw [w1 i j e]; exact Xm _
  have zm : ∀ i j, z' i j ∈ maximalIdeal S.R := fun i j => by
    by_cases e : π0 i = π0 j
    · rw [z1 i j e]; exact Xm _
    · rw [z0 i j e]; exact zero_mem _
  obtain ⟨Y, hY⟩ := GL_lift S (1 + w) 1 fun i j => by
    rw [Matrix.add_apply, map_add, (ker_residueMap S ▸ wm i j : w i j ∈ RingHom.ker (rr S))]
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  have Y1 : Y.val * Y⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have Y2 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set σS := Y.val * DS * Y⁻¹.val
  set ΦS := Y.val * (ZS + z') * Y⁻¹.val
  have eZ : ∀ M : Matrix (Fin a) (Fin a) S.R, ZS * M = M * ZS := fun M =>
    Matrix.scalar_commute _ (fun _ => Commute.all _ _) M
  have DSq : DS ^ q = DS := by
    simp only [DS, Matrix.diagonal_pow]
    congr 1; funext i; rw [Pi.pow_apply, ← map_pow, (hc.2 _).1]
  have cz : (ZS + z') * DS = DS * (ZS + z') := by
    ext i j
    simp only [DS, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases e : π0 i = π0 j
    · rw [e, mul_comm]
    · have ij : i ≠ j := fun h => e (h ▸ rfl)
      simp [ZS, z0 i j e, ij]
  have eΦ : ΦS - ZS = Y.val * z' * Y⁻¹.val := by
    simp only [ΦS, Matrix.mul_add, Matrix.add_mul]
    rw [← eZ, Matrix.mul_assoc ZS, Y1, Matrix.mul_one]
    abel
  have eσ : σS - 1 = Y.val * (DS - 1) * Y⁻¹.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Y1]
  have MD : EntriesInIdeal₂ (maximalIdeal S.R) (DS - 1) := fun i j => by
    by_cases e : i = j
    · subst e
      simp only [DS, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← map_one (algebraMap (OE E) S.R), ← map_sub]
      exact S.lam _ (mem_lam.1 (hc.2 _).2)
    · simp [DS, e]
  have T : IsTameLiftingPair q z S ΦS σS := by
    refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
    · have zq : EntriesInIdeal₂ (maximalIdeal S.R) z' := zm
      have := (zq.mul_l Y.val).mul_r Y⁻¹.val
      rw [← eΦ] at this; exact this i j
    · have := (MD.mul_l Y.val).mul_r Y⁻¹.val
      rw [← eσ] at this; exact this i j
    · rw [conj_pow Y2, DSq]
      simp only [ΦS, σS, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y⁻¹.val Y.val, Y2, Matrix.one_mul, ← Matrix.mul_assoc (ZS + z'), cz,
        ← Matrix.mul_assoc Y⁻¹.val Y.val, Y2, Matrix.one_mul, Matrix.mul_assoc DS]
  obtain ⟨fS, hf, -⟩ := U.2 S ΦS σS T
  have dom : IsDomain (MvPowerSeries (Fin a × Fin a) (OE E)) := NoZeroDivisors.to_isDomain _
  have dom' : IsDomain S.R := dom
  have hvan : PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ)) ≤ RingHom.ker (fS : R.R →+* S.R) := by
    intro r hr
    by_contra hne
    have hl : (l : S.R) ∉ (⊥ : Ideal S.R) := by
      rw [Ideal.mem_bot]
      intro e
      obtain ⟨y0, -⟩ := pt_ex fd (σ := Fin a × Fin a) (fun _ => 0) (by simp)
      have h1 := map_natCast y0 l
      have h2 : y0 (l : MvPowerSeries (Fin a × Fin a) (OE E)) = 0 := by
        rw [show ((l : MvPowerSeries (Fin a × Fin a) (OE E))) = 0 from e, map_zero]
      exact l_ne (h1.symm.trans h2)
    obtain ⟨y, -, hy⟩ := (dens l E S fd).1 ⊥ Ideal.isPrime_bot hl (fS r) hne
    have inV' : y.comp fS ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ) := by
      refine (inV m c _).2 ?_
      have e0 : σ.map (y.comp fS) = σS.map y := by rw [AlgHom.coe_comp, ← Matrix.map_map, hf.2]
      rw [e0]
      have e1 : σS.map y = (Y.val.map y) * (DS.map y) * (Y⁻¹.val.map y) := by
        simp only [σS, Matrix.map_mul]
      have e2 : DS.map y = BlockScalarDiagonal₂ m hn fun j => (c j : Ql l) := by
        simp only [DS, BlockScalarDiagonal₂, Matrix.diagonal_map (map_zero y), AlgHom.commutes]; rfl
      rw [e1, e2]
      let u : GL (Fin a) (Ql l) := ⟨Y.val.map y, Y⁻¹.val.map y,
        by rw [← Matrix.map_mul, Y1, Matrix.map_one _ (map_zero y) (map_one y)],
        by rw [← Matrix.map_mul, Y2, Matrix.map_one _ (map_zero y) (map_one y)]⟩
      have := jordanTypeEquations_conj₃ m hn (c := fun j => (c j : Ql l)) (fun i j e => hc.1 (Subtype.ext e)) u
      exact this
    have h3 : r ∈ ⨅ (_ : y.comp fS ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues m c R σ)), RingHom.ker (y.comp fS) :=
      (Submodule.mem_iInf _).1 hr (y.comp fS)
    exact hy ((Submodule.mem_iInf _).1 h3 inV')
  let cc : S.R →+* OE E := constantCoeff (σ := Fin a × Fin a) (R := OE E)
  have ccX : ∀ i, cc (X i : S.R) = 0 := fun i => constantCoeff_X i
  have ccw : cc.mapMatrix w = 0 := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases e : π0 i = π0 j
    · simp [w0 i j e]
    · simp [w1 i j e, ccX]
  have ccz : cc.mapMatrix z' = 0 := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases e : π0 i = π0 j
    · simp [z1 i j e, ccX]
    · simp [z0 i j e]
  have ccY : cc.mapMatrix Y.val = 1 := by rw [hY, map_add, map_one, ccw, add_zero]
  have ccY' : cc.mapMatrix Y⁻¹.val = 1 := by
    have := congrArg cc.mapMatrix Y1
    rwa [map_mul, map_one, ccY, one_mul] at this
  have key := card_add_one_le_krullDim fd R (fS : R.R →ₐ[OE E] MvPowerSeries (Fin a × Fin a) (OE E)) hvan
    fun Qi hQp hQle hQ => by
      let Q' : Ideal S.R := Qi
      have mem_of : ∀ M : Matrix (Fin a) (Fin a) S.R, cc.mapMatrix M = 0 →
          (∀ i j, ∃ r, fS r = M i j) → EntriesInIdeal₂ Q' M := fun M hM hr i j => by
        obtain ⟨r, hr⟩ := hr i j
        rw [← hr]; refine hQ r (mem_variablesIdeal_iff_constantCoeff.2 ?_)
        show cc (fS r) = 0
        rw [hr]; have := congrFun₂ hM i j; simpa using this
      have mσ : EntriesInIdeal₂ Q' (σS - DS) := mem_of _ (by
          show cc.mapMatrix (Y.val * DS * Y⁻¹.val - DS) = 0
          rw [map_sub, map_mul, map_mul, ccY, ccY', one_mul, mul_one, sub_self])
        fun i j => ⟨σ i j - algebraMap (OE E) R.R (if i = j then c (π0 i) else 0), by
          rw [map_sub, AlgHom.commutes, ← hf.2]
          by_cases e : i = j
          · subst e; simp [DS]
          · simp [DS, e]⟩
      have mΦ : EntriesInIdeal₂ Q' (ΦS - ZS) := mem_of _ (by
          rw [eΦ, map_mul, map_mul, ccY, ccY', ccz, mul_zero, zero_mul])
        fun i j => ⟨Φ i j - algebraMap (OE E) R.R (if i = j then z else 0), by
          rw [map_sub, AlgHom.commutes, ← hf.1]
          by_cases e : i = j
          · subst e; simp [ZS]
          · simp [ZS, e]⟩
      have A1 : (σS - DS) * Y.val = w * DS - DS * w := by
        rw [Matrix.sub_mul]; simp only [σS, Matrix.mul_assoc]; rw [Y2, Matrix.mul_one, hY]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
      have mw : EntriesInIdeal₂ Q' w := fun i j => by
        by_cases e : π0 i = π0 j
        · rw [w0 i j e]; exact zero_mem _
        · have := (mσ.mul_r Y.val) i j
          rw [A1, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (w i j),
            ← mul_sub, ← map_sub] at this
          refine (hQp.mem_or_mem this).resolve_right fun h => ?_
          have := mem_variablesIdeal_iff_constantCoeff.1 (hQle h)
          change constantCoeff (C (c (π0 j) - c (π0 i)) : MvPowerSeries (Fin a × Fin a) (OE E)) = 0 at this
          rw [constantCoeff_C] at this
          exact e (hc.1 (sub_eq_zero.1 this)).symm
      have A2 : (ΦS - ZS) * Y.val = Y.val * z' := by rw [eΦ, Matrix.mul_assoc, Y2, Matrix.mul_one]
      have mYz : EntriesInIdeal₂ Q' (Y.val * z') := A2 ▸ mΦ.mul_r Y.val
      have mz : EntriesInIdeal₂ Q' z' := by
        have : z' = Y.val * z' - w * z' := by rw [hY, Matrix.add_mul, Matrix.one_mul]; abel
        rw [this]; exact mYz.sub (mw.mul_r z')
      refine xx_le_iff_X_mem.2 fun p => ?_
      obtain ⟨i, j⟩ := p
      by_cases e : π0 i = π0 j
      · have := mz i j; rw [z1 i j e] at this; exact this
      · have := mw i j; rw [w1 i j e] at this; exact this
  have ca : Nat.card (Fin a × Fin a) = a ^ 2 := by simp [Nat.card_eq_fintype_card, sq]
  rw [ca] at key; exact key

omit fd U hn hc in
theorem _root_.TameTaylorWilesSystems.chi : T.Chi := by
  intro l a s q _ E z n R Φ σ h c hc
  have fd := h.fd
  exact ⟨irr fd h.univ n h.hn c hc, dim fd h.univ n h.hn c hc⟩
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

lemma unit_nat (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) : IsUnit (e : A.R) := by
  by_contra c
  have m1 : (e : A.R) ∈ maximalIdeal A.R := c
  have cop : Nat.Coprime e l := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he))
  have h := Nat.gcd_eq_gcd_ab e l
  rw [cop] at h
  have : (1 : A.R) = (e : A.R) * (e.gcdA l : A.R) + (l : A.R) * (e.gcdB l : A.R) := by
    have := congrArg (Int.cast : ℤ → A.R) h; push_cast at this; exact this
  refine (maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ m1) (Ideal.mul_mem_right _ _ (l_mem A))

lemma pow_l_sub (A : CompleteNoetherianLocalAlgebra E) {v : A.R} (h : v - 1 ∈ maximalIdeal A.R) (k : ℕ) :
    v ^ l ^ k - 1 ∈ maximalIdeal A.R ^ (k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    set x := v ^ l ^ k
    have hx : x - 1 ∈ maximalIdeal A.R := Ideal.pow_le_self (by omega) ih
    have s : ∑ i ∈ Finset.range l, x ^ i ∈ maximalIdeal A.R := by
      have : ∑ i ∈ Finset.range l, x ^ i = ∑ i ∈ Finset.range l, (x ^ i - 1) + (l : A.R) := by simp
      rw [this]
      refine add_mem (Ideal.sum_mem _ fun i _ => ?_) (l_mem A)
      have := Ideal.mul_mem_right (∑ j ∈ Finset.range i, x ^ j) _ hx
      rwa [mul_comm, geom_sum_mul] at this
    rw [show v ^ l ^ (k + 1) = x ^ l by rw [pow_succ, pow_mul], ← geom_sum_mul, mul_comm,
      pow_succ (maximalIdeal A.R)]
    exact Ideal.mul_mem_mul ih s

lemma one_of_pow (A : CompleteNoetherianLocalAlgebra E) {v : A.R} (h : v - 1 ∈ maximalIdeal A.R) {m : ℕ} (hm : v ^ m = 1)
    (hl : ¬ l ∣ m) : v = 1 := by
  have := A.complete
  refine haus_eq (I := maximalIdeal A.R) fun k => ?_
  rcases k with _ | k
  · simp
  have cop : Nat.Coprime m (l ^ (k + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl))
  have l1 : 1 < l ^ (k + 1) := Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop l1
  have e1 : m * a = 1 + l ^ (k + 1) * (m * a / l ^ (k + 1)) := by
    have := Nat.div_add_mod (m * a) (l ^ (k + 1)); rw [ha] at this; omega
  have e2 : v * (v ^ l ^ (k + 1)) ^ (m * a / l ^ (k + 1)) = 1 := by
    rw [← pow_mul, ← pow_succ', add_comm, ← e1, pow_mul, hm, one_pow]
  have p := pow_l_sub A h (k + 1)
  have p2 : (v ^ l ^ (k + 1)) ^ (m * a / l ^ (k + 1)) - 1 ∈ maximalIdeal A.R ^ (k + 1) := by
    have p' := Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + 1 + 1) p
    have := congrArg (· ^ (m * a / l ^ (k + 1))) (Ideal.Quotient.eq.2 p')
    simp only [← map_pow, one_pow] at this
    exact Ideal.Quotient.eq.1 this
  have : v - 1 = v * (1 - (v ^ l ^ (k + 1)) ^ (m * a / l ^ (k + 1))) := by rw [mul_sub, e2]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (by rw [← neg_sub]; exact neg_mem p2)

lemma eq_one_of_pow_eq_one_of_congr_one (A : CompleteNoetherianLocalAlgebra E) {v : GL (Fin n) A.R} (h : Cong (maximalIdeal A.R) v 1) {m : ℕ}
    (hm : v ^ m = 1) (hl : ¬ l ∣ m) : v = 1 := by
  refine cong_haus A fun k => ?_
  have cop : Nat.Coprime m (l ^ (k + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl))
  have l1 : 1 < l ^ (k + 1) := Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop l1
  have e1 : m * a = 1 + l ^ (k + 1) * (m * a / l ^ (k + 1)) := by
    have := Nat.div_add_mod (m * a) (l ^ (k + 1)); rw [ha] at this; omega
  have e2 : v * (v ^ l ^ (k + 1)) ^ (m * a / l ^ (k + 1)) = 1 := by
    rw [← pow_mul, ← pow_succ', add_comm, ← e1, pow_mul, hm, one_pow]
  have p := (cong_pow_prime_pow_one (l_mem A) h (k + 1)).mono (Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + 1 + 1))
  rw [cong_mk] at p ⊢
  have e3 := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.R ^ (k + 1)))) e2
  rw [map_mul, map_pow, p, map_one, one_pow, mul_one] at e3
  rw [e3, map_one]

lemma teich (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) (a : A.R) (ha : a ^ e - 1 ∈ maximalIdeal A.R) :
    ∃ t : A.R, t ^ e = 1 ∧ t - a ∈ maximalIdeal A.R := by
  have := A.complete
  have e0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  have au : IsUnit a := by
    by_contra c
    have := sub_mem (Ideal.pow_mem_of_mem _ (show a ∈ maximalIdeal A.R from c) e (Nat.pos_of_ne_zero e0)) ha
    rw [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal A.R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨t, ht, hta⟩ := HenselianRing.is_henselian (I := maximalIdeal A.R) (X ^ e - C 1)
    (monic_X_pow_sub_C _ e0) a (by simpa using ha) (by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
      exact ((unit_nat A he).mul (au.pow _)).map _)
  refine ⟨t, ?_, hta⟩
  have := ht.eq_zero
  simpa [sub_eq_zero] using this

lemma teichmuller_unique₂ (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) {t t' : A.R} (h : t ^ e = 1) (h' : t' ^ e = 1)
    (d : t - t' ∈ maximalIdeal A.R) : t = t' := by
  have e0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  have ti : t * t ^ (e - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero e0), h]
  have v1 : t' * t ^ (e - 1) - 1 ∈ maximalIdeal A.R := by
    rw [← ti, ← sub_mul]; exact Ideal.mul_mem_right _ _ (by rw [← neg_sub]; exact neg_mem d)
  have v2 : (t' * t ^ (e - 1)) ^ e = 1 := by rw [mul_pow, h', one_mul, ← pow_mul, mul_comm (e - 1), pow_mul, h, one_pow]
  have := one_of_pow A v1 v2 he
  calc t = t * (t' * t ^ (e - 1)) := by rw [this, mul_one]
    _ = t' * (t * t ^ (e - 1)) := by ring
    _ = t' := by rw [ti, mul_one]

lemma cong_pow {B : Type} [CommRing B] {I : Ideal B} {u v : GL (Fin n) B} (h : Cong I u v) (k : ℕ) :
    Cong I (u ^ k) (v ^ k) := by
  rw [cong_mk] at h ⊢; rw [map_pow, map_pow, h]

lemma exists_teichmuller_part_GL (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) (u : GL (Fin n) A.R)
    (hu : Cong (maximalIdeal A.R) (u ^ e) 1) : ∃ a : GL (Fin n) A.R, a ^ e = 1 ∧
      ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) a (u ^ (l ^ Nat.totient e) ^ N) := by
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => he (h ▸ dvd_zero l)
  have cop : Nat.Coprime l e := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 he
  set φ := Nat.totient e
  have φ1 : 1 ≤ φ := Nat.totient_pos.2 e0
  have md : e ∣ l ^ φ - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)).1
    (Nat.ModEq.pow_totient cop).symm
  obtain ⟨d, hd⟩ := md
  have key : ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) ((u ^ e) ^ (l ^ φ) ^ N) 1 := fun N => by
    have := cong_pow_prime_pow_one (l_mem A) hu (φ * N)
    rw [show l ^ (φ * N) = (l ^ φ) ^ N from pow_mul l φ N] at this
    exact this.mono (Ideal.pow_le_pow_right (show N + 1 ≤ φ * N + 1 by nlinarith))
  obtain ⟨a, ha⟩ := GL_lim A (fun N => u ^ (l ^ φ) ^ N) fun N => by
    have e1 : u ^ (l ^ φ) ^ (N + 1) = u ^ (l ^ φ) ^ N * ((u ^ e) ^ (l ^ φ) ^ N) ^ d := by
      have q1 : l ^ φ = 1 + e * d := by
        have := Nat.one_le_pow φ l (Fact.out : l.Prime).pos; omega
      have ex : (l ^ φ) ^ (N + 1) = (l ^ φ) ^ N + e * (l ^ φ) ^ N * d := by
        rw [pow_succ, q1]; ring
      rw [ex, pow_add, pow_mul, pow_mul]
    rw [e1]
    have := (cong_pow (key N) d).symm
    rw [one_pow] at this
    simpa using (Cong.mul (show Cong _ (u ^ (l ^ φ) ^ N) (u ^ (l ^ φ) ^ N) from fun _ _ => by simp) this)
  refine ⟨a, cong_haus A fun N => ?_, ha⟩
  have := (cong_pow (ha N) e).trans (by rw [← pow_mul, mul_comm, pow_mul]; exact key N)
  exact this

lemma eq_of_forall_MQ_maximalIdeal_pow (A : CompleteNoetherianLocalAlgebra E) {M M' : Matrix (Fin n) (Fin n) A.R}
    (h : ∀ N, EntriesInIdeal₂ (maximalIdeal A.R ^ (N + 1)) (M - M')) : M = M' := by
  have := A.complete
  ext i j; exact haus_eq (I := maximalIdeal A.R) fun N => by
    rcases N with _ | N
    · simp
    · simpa using h N i j

lemma teichmuller_part_intertwines (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} {u u' a a' : GL (Fin n) A.R} {Y : Matrix (Fin n) (Fin n) A.R}
    (hY : Y * u.val = u'.val * Y)
    (ha : ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) a (u ^ (l ^ Nat.totient e) ^ N))
    (ha' : ∀ N, Cong (maximalIdeal A.R ^ (N + 1)) a' (u' ^ (l ^ Nat.totient e) ^ N)) :
    Y * a.val = a'.val * Y := by
  refine eq_of_forall_MQ_maximalIdeal_pow A fun N => ?_
  have p : ∀ k : ℕ, Y * (u ^ k).val = (u' ^ k).val * Y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Units.val_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hY,
        ← Matrix.mul_assoc, pow_succ, Units.val_mul]
  have m1 : EntriesInIdeal₂ (maximalIdeal A.R ^ (N + 1)) (a.val - (u ^ (l ^ Nat.totient e) ^ N).val) :=
    fun i j => ha N i j
  have m2 : EntriesInIdeal₂ (maximalIdeal A.R ^ (N + 1)) (a'.val - (u' ^ (l ^ Nat.totient e) ^ N).val) :=
    fun i j => ha' N i j
  have : Y * a.val - a'.val * Y = Y * (a.val - (u ^ (l ^ Nat.totient e) ^ N).val) -
      (a'.val - (u' ^ (l ^ Nat.totient e) ^ N).val) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, p]; abel
  rw [this]; exact (m1.mul_l Y).sub (m2.mul_r Y)

lemma ord_kl {x : kl l} (hx : x ≠ 0) (hf : Set.Finite (Set.range fun k : ℕ => x ^ k)) :
    0 < orderOf x ∧ ¬ l ∣ orderOf x := by
  obtain ⟨a, b, ab, e⟩ := hf.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => x ^ k) (fun k => Set.mem_range_self k)
  have h1 : x ^ (b - a) = 1 := by
    have : x ^ a * x ^ (b - a) = x ^ a * 1 := by rw [← pow_add, Nat.add_sub_cancel' ab.le, mul_one]; exact e.symm
    exact mul_left_cancel₀ (pow_ne_zero _ hx) this
  have o0 : 0 < orderOf x := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, by omega, h1⟩)
  refine ⟨o0, fun d => ?_⟩
  obtain ⟨c, hc⟩ := d
  have y1 : (x ^ c) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hc, pow_orderOf_eq_one]
  have y2 : (x ^ c - 1) ^ l = 0 := by rw [sub_pow_char, y1, one_pow, sub_self]
  have y3 : x ^ c = 1 := sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 y2)
  have := orderOf_le_of_pow_eq_one (by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; rw [mul_zero] at hc; omega
    · exact h) y3
  have l2 := (Fact.out : l.Prime).two_le
  nlinarith

lemma exists_e (fd : FiniteDimensional ℚ_[l] E) : ∃ e, 0 < e ∧ ¬ l ∣ e ∧
    ∀ x ∈ (rs E).range, x ≠ 0 → x ^ e = 1 := by
  classical
  have fin : (((rs E).range : Set (kl l))).Finite := by
    have := (oEx l E fd).1; exact Set.toFinite _
  let S := fin.toFinset.filter (· ≠ 0)
  have hS : ∀ x ∈ S, 0 < orderOf x ∧ ¬ l ∣ orderOf x := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    refine ord_kl h2 (fin.subset ?_)
    rintro _ ⟨k, rfl⟩; exact Subring.pow_mem _ ((Set.Finite.mem_toFinset _).1 h1) k
  refine ⟨∏ x ∈ S, orderOf x, Finset.prod_pos fun x hx => (hS x hx).1, fun d => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨x, hx, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime Fact.out) _).1 d
    exact (hS x hx).2 hd
  · have : x ∈ S := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hx, h0⟩
    exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ this)
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

structure InducedCharacterData (E : Cf l) (k k' : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (X : GL (Fin n) (kl l))
    (ψ : Fin n → G → (kl l)ˣ) : Prop where
  K : Away l k P
  fd : FiniteDimensional ℚ_[l] E
  le : k ≤ k'
  fd' : FiniteDimensional ℚ k'
  n0 : 0 < n
  nrm : ∀ g ∈ loc k P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P
  idx : (loc k' P).relIndex (loc k P) = n
  EntryMemRange : ∀ i j, X.val i j ∈ (rs E).range
  conjEqDiagonal : ∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g
  dist : ∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g
  tr : ∀ i j, ∃ g ∈ loc k P, (cj X ρb g).val i j ≠ 0
  ov : Over E (loc k P) ρb

variable {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)} {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

lemma InducedCharacterData.sub (D : InducedCharacterData E k k' P ρb X ψ) : loc k' P ≤ loc k P :=
  fun _ h => ⟨h.1, Gal_anti D.le h.2⟩
lemma InducedCharacterData.K' (D : InducedCharacterData E k k' P ρb X ψ) : Away l k' P := ⟨D.fd', D.K.2.1, D.K.2.2⟩
lemma InducedCharacterData.hom (D : InducedCharacterData E k k' P ρb X ψ) : IsHom (loc k P) (cj X ρb) := fun a ha b hb => by
  simp only [cj, D.ov.1 a ha b hb]; group

def InducedCharacterData.i0 (D : InducedCharacterData E k k' P ρb X ψ) : Fin n := ⟨0, D.n0⟩

noncomputable def InducedCharacterData.gr (D : InducedCharacterData E k k' P ρb X ψ) (i : Fin n) : G := by
  classical exact if i = D.i0 then 1 else Classical.choose (D.tr i D.i0)
lemma InducedCharacterData.gr_mem (D : InducedCharacterData E k k' P ρb X ψ) (i : Fin n) : D.gr i ∈ loc k P := by
  classical
  unfold InducedCharacterData.gr; split_ifs
  · exact one_mem _
  · exact (Classical.choose_spec (D.tr i D.i0)).1
lemma InducedCharacterData.gr_ne (D : InducedCharacterData E k k' P ρb X ψ) (i : Fin n) : (cj X ρb (D.gr i)).val i D.i0 ≠ 0 := by
  classical
  unfold InducedCharacterData.gr; split_ifs with h
  · subst h; simp [cj, D.ov.1.one]
  · exact (Classical.choose_spec (D.tr i D.i0)).2
lemma InducedCharacterData.gr0 (D : InducedCharacterData E k k' P ρb X ψ) : D.gr D.i0 = 1 := by classical simp [InducedCharacterData.gr]

lemma conj_rel (D : InducedCharacterData E k k' P ρb X ψ) {g h : G} (hg : g ∈ loc k P) (hh : h ∈ loc k' P) (i j : Fin n) :
    (cj X ρb g).val i j * (ψ j h : kl l) = (ψ i (g * h * g⁻¹) : kl l) * (cj X ρb g).val i j := by
  have e1 := D.hom g hg h (D.sub hh)
  have e2 := D.hom (g * h * g⁻¹) (D.sub (D.nrm g hg h hh)) g hg
  rw [show g * h * g⁻¹ * g = g * h by group, D.conjEqDiagonal _ (D.nrm g hg h hh)] at e2
  rw [D.conjEqDiagonal h hh] at e1
  have := congrArg (fun u : GL (Fin n) (kl l) => u.val i j) (e1.symm.trans e2)
  simp only [Units.val_mul, TensorProductLifting.dg, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  exact this

lemma column_nonzero_row_unique (D : InducedCharacterData E k k' P ρb X ψ) {g : G} (hg : g ∈ loc k P) {i i' j : Fin n}
    (h1 : (cj X ρb g).val i j ≠ 0) (h2 : (cj X ρb g).val i' j ≠ 0) : i = i' := by
  by_contra c
  obtain ⟨σ, hσ, ne⟩ := D.dist i i' c
  have m : g⁻¹ * σ * g⁻¹⁻¹ ∈ loc k' P := D.nrm _ (inv_mem hg) _ (mem_loc_of_mem_inertia hσ)
  have a1 := conj_rel D hg m i j
  have a2 := conj_rel D hg m i' j
  rw [show g * (g⁻¹ * σ * g⁻¹⁻¹) * g⁻¹ = σ by group] at a1 a2
  have b1 := mul_left_cancel₀ h1 (a1.trans (mul_comm _ _))
  have b2 := mul_left_cancel₀ h2 (a2.trans (mul_comm _ _))
  exact ne (Units.ext (b1.symm.trans b2))

lemma base_column_entry_eq_zero (D : InducedCharacterData E k k' P ρb X ψ) (i m : Fin n) (hm : m ≠ i) : (cj X ρb (D.gr i)).val m D.i0 = 0 := by
  by_contra c; exact hm (column_nonzero_row_unique D (D.gr_mem i) c (D.gr_ne i))

lemma cos_inj (D : InducedCharacterData E k k' P ρb X ψ) {i m : Fin n} (h : (D.gr i)⁻¹ * D.gr m ∈ loc k' P) : i = m := by
  have e := D.hom _ (D.gr_mem i) _ (D.sub h)
  rw [mul_inv_cancel_left, D.conjEqDiagonal _ h] at e
  have : (cj X ρb (D.gr m)).val i D.i0 ≠ 0 := by
    rw [e, Units.val_mul]; simp only [TensorProductLifting.dg, Matrix.mul_diagonal]
    exact mul_ne_zero (D.gr_ne i) (Units.ne_zero _)
  exact column_nonzero_row_unique D (D.gr_mem m) this (D.gr_ne m)

lemma cos_ex (D : InducedCharacterData E k k' P ρb X ψ) {g : G} (hg : g ∈ loc k P) : ∃ i, (D.gr i)⁻¹ * g ∈ loc k' P := by
  let f : Fin n → ↥(loc k P) ⧸ (loc k' P).subgroupOf (loc k P) := fun i =>
    QuotientGroup.mk (s := (loc k' P).subgroupOf (loc k P)) ⟨D.gr i, D.gr_mem i⟩
  have inj : Function.Injective f := fun i m e => cos_inj D (by
    have := QuotientGroup.eq.1 e
    simpa [Subgroup.mem_subgroupOf] using this)
  have fin : Finite (↥(loc k P) ⧸ (loc k' P).subgroupOf (loc k P)) :=
    Nat.finite_of_card_ne_zero (by
      have := D.idx; rw [Subgroup.relIndex, Subgroup.index] at this; rw [this]; exact D.n0.ne')
  have b := inj.bijective_of_nat_card_le (by
    have := D.idx; rw [Subgroup.relIndex, Subgroup.index] at this; rw [this, Nat.card_fin])
  obtain ⟨i, hi⟩ := b.2 (⟨g, hg⟩ : ↥(loc k P))
  refine ⟨i, ?_⟩
  have := QuotientGroup.eq.1 hi
  simpa [Subgroup.mem_subgroupOf] using this

lemma coset_index_unique (D : InducedCharacterData E k k' P ρb X ψ) {g : G} {i m : Fin n} (h : (D.gr i)⁻¹ * g ∈ loc k' P)
    (h' : (D.gr m)⁻¹ * g ∈ loc k' P) : i = m :=
  cos_inj D (by simpa [mul_assoc] using mul_mem h (inv_mem h'))

open Classical in
lemma induced (D : InducedCharacterData E k k' P ρb X ψ) {B : Type} [CommRing B] (M : Rep n B) (hM : IsHom (loc k P) M)
    (χ : G → Bˣ) (C : Fin n → Bˣ)
    (h1 : ∀ h ∈ loc k' P, ∀ m, (M h).val m D.i0 = if m = D.i0 then (χ h : B) else 0)
    (h2 : ∀ j m, (M (D.gr j)).val m D.i0 = if m = j then (C j : B) else 0) :
    ∀ g ∈ loc k P, ∀ i j, (M g).val i j = if (D.gr i)⁻¹ * g * D.gr j ∈ loc k' P then
      (C i : B) * (χ ((D.gr i)⁻¹ * g * D.gr j) : B) * ((C j)⁻¹ : Bˣ) else 0 := by
  classical
  intro g hg i j
  obtain ⟨i', hi'⟩ := cos_ex D (mul_mem hg (D.gr_mem j))
  set u := (D.gr i')⁻¹ * (g * D.gr j)
  have e : M g * M (D.gr j) = M (D.gr i') * M u := by
    rw [← hM _ hg _ (D.gr_mem j), ← hM _ (D.gr_mem i') _ (D.sub hi'), mul_inv_cancel_left]
  have L1 : ((M g).val * (M (D.gr j)).val) i D.i0 = (M g).val i j * (C j : B) := by
    rw [Matrix.mul_apply]; simp [h2]
  have L2 : ((M (D.gr i')).val * (M u).val) i D.i0 = (if i = i' then (C i' : B) else 0) * (χ u : B) := by
    rw [Matrix.mul_apply]; simp [h1 _ hi', h2]
  have key : (M g).val i j * (C j : B) = if i = i' then (C i' : B) * (χ u : B) else 0 := by
    have := congrArg (fun v : GL (Fin n) B => v.val i D.i0) e
    simp only [Units.val_mul] at this
    rw [← L1, this, L2]; split_ifs <;> simp
  by_cases c : i = i'
  · subst c
    rw [if_pos (by simpa [mul_assoc] using hi')]
    have : (M g).val i j = (M g).val i j * (C j : B) * ((C j)⁻¹ : Bˣ) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [this, key, if_pos rfl, show (D.gr i)⁻¹ * g * D.gr j = u by simp [u, mul_assoc]]
  · rw [if_neg (fun h => c (coset_index_unique D (g := g * D.gr j) (by simpa [mul_assoc] using h) hi'))]
    rw [if_neg c] at key
    have := congrArg (· * ((C j)⁻¹ : Bˣ).val) key
    simpa [mul_assoc] using this
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

lemma InducedCharacterData.psi_hom (D : InducedCharacterData E k k' P ρb X ψ) (i : Fin n) : IsHom (loc k' P) (ψ i) := fun a ha b hb => by
  have := D.hom a (D.sub ha) b (D.sub hb)
  rw [D.conjEqDiagonal _ ha, D.conjEqDiagonal _ hb, D.conjEqDiagonal _ (mul_mem ha hb)] at this
  have := congrArg (fun u : GL (Fin n) (kl l) => u.val i i) this
  simp only [TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact Units.ext (by simpa using this)

lemma InducedCharacterData.sm (D : InducedCharacterData E k k' P ρb X ψ) : Sm (loc k P) (cj X ρb) :=
  D.ov.2.1.imp fun _ h => ⟨h.1, fun g a b => by simp [cj, h.2 g a b]⟩

lemma InducedCharacterData.exists_e (D : InducedCharacterData E k k' P ρb X ψ) : ∃ e, 0 < e ∧ ¬ l ∣ e ∧
    ∀ σ ∈ Ine P ⊓ Gal k', ∀ i, (ψ i σ) ^ e = 1 := by
  classical
  have fin := (finite_image_of_sm_of_isHom D.sm D.hom).subset (Set.image_mono (fun _ h => D.sub h) : cj X ρb '' (loc k' P : Set G) ⊆ _)
  set S : Set (kl l) := ⋃ i : Fin n, (fun M : GL (Fin n) (kl l) => M.val i i) '' (cj X ρb '' loc k' P)
  have Sf : S.Finite := Set.finite_iUnion fun i => fin.image _
  have mem : ∀ σ ∈ Ine P ⊓ Gal k', ∀ i, ((ψ i σ : (kl l)ˣ) : kl l) ∈ S := fun σ hσ i =>
    Set.mem_iUnion.2 ⟨i, _, ⟨σ, mem_loc_of_mem_inertia hσ, rfl⟩, by simp [D.conjEqDiagonal _ (mem_loc_of_mem_inertia hσ), TensorProductLifting.dg]⟩
  let T := Sf.toFinset.filter (· ≠ 0)
  have hT : ∀ x ∈ T, 0 < orderOf x ∧ ¬ l ∣ orderOf x := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Set.Finite.mem_toFinset _).1 h1)
    obtain ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩ := hi
    refine ord_kl h2 (fin.image (fun M : GL (Fin n) (kl l) => M.val i i) |>.subset ?_)
    rintro _ ⟨m, rfl⟩
    refine ⟨_, ⟨σ ^ m, pow_mem hσ m, rfl⟩, ?_⟩
    simp only [D.conjEqDiagonal _ hσ, D.conjEqDiagonal _ (pow_mem hσ m)]
    have := (D.psi_hom i).pow hσ m
    simp [TensorProductLifting.dg, this]
  refine ⟨∏ x ∈ T, orderOf x, Finset.prod_pos fun x hx => (hT x hx).1, fun d => ?_, fun σ hσ i => ?_⟩
  · obtain ⟨x, hx, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime Fact.out) _).1 d
    exact (hT x hx).2 hd
  · have : ((ψ i σ : (kl l)ˣ) : kl l) ∈ T :=
      Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (mem σ hσ i), Units.ne_zero _⟩
    exact Units.ext (by
      simpa using orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem (fun x => orderOf x) this))

def LiftP (A : CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb) (ρb' : Rep n (kl l)) (r : Rep n A.R) : Prop :=
  IsHom (loc k P) r ∧ Cont (loc k P) (maximalIdeal A.R) r ∧ ∀ g ∈ loc k P, map (rr A) (r g) = ρb' g

lemma diagonalRep_val {A : Type} [CommRing A] (χ : Fin n → G → Aˣ) (g : G) :
    (TensorProductLifting.dg χ g).val = Matrix.diagonal fun j => (χ j g : A) := rfl
lemma val_dg_pow_eq_diagonal {A : Type} [CommRing A] (χ : Fin n → G → Aˣ) (g : G) (m : ℕ) :
    ((TensorProductLifting.dg χ g) ^ m).val = Matrix.diagonal fun j => ((χ j g : A) ^ m) := by
  rw [Units.val_pow_eq_pow_val, diagonalRep_val, Matrix.diagonal_pow]; rfl

lemma InducedCharacterData.psi_conj (D : InducedCharacterData E k k' P ρb X ψ) {σ τ : G} (hσ : σ ∈ loc k' P) (hτ : τ ∈ loc k' P) (i : Fin n) :
    ψ i (σ * τ * σ⁻¹) = ψ i τ := by
  rw [D.psi_hom i _ (mul_mem hσ hτ) _ (inv_mem hσ), D.psi_hom i _ hσ _ hτ, AutomorphyLiftingStatement.IsHom.inv (D.psi_hom i) hσ,
    mul_comm (ψ i σ) (ψ i τ), mul_assoc, mul_inv_cancel, mul_one]

lemma InducedCharacterData.diagonalRep_conj (D : InducedCharacterData E k k' P ρb X ψ) {σ τ : G} (hσ : σ ∈ loc k' P) (hτ : τ ∈ loc k' P) :
    TensorProductLifting.dg ψ (σ * τ * σ⁻¹) = TensorProductLifting.dg ψ τ := Units.ext (by rw [diagonalRep_val, diagonalRep_val]; simp [D.psi_conj hσ hτ])

lemma conj_inertia_mem_localGroup {σ τ : G} (hσ : σ ∈ Ine P ⊓ Gal k') (hτ : τ ∈ Ine P ⊓ Gal k') :
    σ * τ * σ⁻¹ ∈ loc k' P := mem_loc_of_mem_inertia (cI (mem_loc_of_mem_inertia hσ) hτ)

lemma alpha (D : InducedCharacterData E k k' P ρb X ψ) (A : CompleteNoetherianLocalAlgebra E) {r : Rep n A.R} (hr : LiftP A k P (cj X ρb) r)
    {e : ℕ} (he : ¬ l ∣ e) (hψ : ∀ σ ∈ Ine P ⊓ Gal k', ∀ i, (ψ i σ) ^ e = 1) :
    ∃ α : G → GL (Fin n) A.R, ∀ σ ∈ Ine P ⊓ Gal k', α σ ^ e = 1 ∧ Cong (maximalIdeal A.R) (α σ) (r σ) ∧
      (∀ h ∈ loc k' P, (r h).val * (α σ).val = (α σ).val * (r h).val) ∧
      ∀ τ ∈ Ine P ⊓ Gal k', α σ * α τ = α τ * α σ := by
  obtain ⟨h1, h2, h3⟩ := hr
  have rI : ∀ σ ∈ loc k' P, map (rr A) (r σ) = TensorProductLifting.dg ψ σ := fun σ hσ => by
    rw [h3 _ (D.sub hσ), D.conjEqDiagonal _ hσ]
  have ce : ∀ σ ∈ Ine P ⊓ Gal k', Cong (maximalIdeal A.R) (r σ ^ e) 1 := fun σ hσ => by
    rw [congr_iff_map_residue_eq, map_pow, rI σ (mem_loc_of_mem_inertia hσ), map_one]
    refine Units.ext ?_
    rw [val_dg_pow_eq_diagonal, Units.val_one]
    ext i j; by_cases c : i = j
    · subst c; simp [← Units.val_pow_eq_pow_val, hψ σ hσ i]
    · simp [c]
  have := fun σ (hσ : σ ∈ Ine P ⊓ Gal k') => exists_teichmuller_part_GL A he (r σ) (ce σ hσ)
  choose! α a1 a2 using this
  have hI : IsHom (Ine P ⊓ Gal k') r := h1.mono fun _ h => D.sub (mem_loc_of_mem_inertia h)
  have cI : Cont (Ine P ⊓ Gal k') (maximalIdeal A.R) r := rep_continuous_mono h2 fun _ h => D.sub (mem_loc_of_mem_inertia h)
  have comm : ∀ σ ∈ Ine P ⊓ Gal k', ∀ τ ∈ Ine P ⊓ Gal k', r σ * r τ = r τ * r σ := fun σ hσ τ hτ => by
    have := conj_eq_pow_of_map_rr_conj_eq_pow D.K' hI cI (mem_loc_of_mem_inertia hσ) (a := 1) (fun x => by simpa using mem_Ine.1 hσ.1 x) hτ (by
      rw [rI _ (conj_inertia_mem_localGroup hσ hτ), pow_one, rI τ (mem_loc_of_mem_inertia hτ), D.diagonalRep_conj (mem_loc_of_mem_inertia hσ) (mem_loc_of_mem_inertia hτ)])
    rw [pow_one, h1 _ (D.sub (mul_mem (mem_loc_of_mem_inertia hσ) (mem_loc_of_mem_inertia hτ))) _ (D.sub (inv_mem (mem_loc_of_mem_inertia hσ))),
      h1 _ (D.sub (mem_loc_of_mem_inertia hσ)) _ (D.sub (mem_loc_of_mem_inertia hτ)), AutomorphyLiftingStatement.IsHom.inv h1 (D.sub (mem_loc_of_mem_inertia hσ))] at this
    calc r σ * r τ = r σ * r τ * (r σ)⁻¹ * r σ := by group
      _ = r τ * r σ := by rw [this]
  have cong0 : ∀ σ ∈ Ine P ⊓ Gal k', Cong (maximalIdeal A.R) (α σ) (r σ) := fun σ hσ => by
    simpa using a2 σ hσ 0
  have arc : ∀ σ ∈ Ine P ⊓ Gal k', ∀ τ ∈ Ine P ⊓ Gal k', (r τ).val * (α σ).val = (α σ).val * (r τ).val :=
    fun σ hσ τ hτ => teichmuller_part_intertwines A (Y := (r τ).val) (by rw [← Units.val_mul, ← Units.val_mul, comm τ hτ σ hσ])
      (a2 σ hσ) (a2 σ hσ)
  have aac : ∀ σ ∈ Ine P ⊓ Gal k', ∀ τ ∈ Ine P ⊓ Gal k', α σ * α τ = α τ * α σ := fun σ hσ τ hτ =>
    Units.ext (teichmuller_part_intertwines A (Y := (α σ).val) (arc σ hσ τ hτ).symm (a2 τ hτ) (a2 τ hτ))
  refine ⟨α, fun σ hσ => ⟨a1 σ hσ, cong0 σ hσ, fun h hh => ?_, fun τ hτ => aac σ hσ τ hτ⟩⟩
  have m : h * σ * h⁻¹ ∈ Ine P ⊓ Gal k' := TameTaylorWilesSystems.TameRingComponents.cI hh hσ
  have c1 : (r h).val * (α σ).val = (α (h * σ * h⁻¹)).val * (r h).val :=
    teichmuller_part_intertwines A (Y := (r h).val) (u := r σ) (u' := r (h * σ * h⁻¹)) (by
      rw [← Units.val_mul, ← Units.val_mul, ← h1 _ (D.sub hh) _ (D.sub (mem_loc_of_mem_inertia hσ)),
        ← h1 _ (D.sub (mem_loc_of_mem_inertia m)) _ (D.sub hh)]; congr 2; group) (a2 σ hσ) (a2 _ m)
  have c2 : α (h * σ * h⁻¹) = α σ := by
    have v1 : Cong (maximalIdeal A.R) (α (h * σ * h⁻¹) * (α σ)⁻¹) 1 := by
      rw [congr_iff_map_residue_eq, map_mul, map_inv, (congr_iff_map_residue_eq.1 (cong0 _ m)), (congr_iff_map_residue_eq.1 (cong0 σ hσ)), rI _ (mem_loc_of_mem_inertia m),
        rI _ (mem_loc_of_mem_inertia hσ), D.diagonalRep_conj hh (mem_loc_of_mem_inertia hσ), mul_inv_cancel, map_one]
    have v2 : (α (h * σ * h⁻¹) * (α σ)⁻¹) ^ e = 1 := by
      rw [Commute.mul_pow (Commute.inv_right (aac _ m σ hσ)), a1 _ m, inv_pow, a1 σ hσ, inv_one, one_mul]
    exact mul_inv_eq_one.1 (eq_one_of_pow_eq_one_of_congr_one A v1 v2 he)
  rw [c1, c2]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

section
variable {M : Type} [Ring M]
lemma comm_lprod (L : List M) (Z : M) (h : ∀ x ∈ L, Commute Z x) : Commute Z L.prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.prod_cons]
    exact (h x (by simp)).mul_right (ih fun y hy => h y (by simp [hy]))
lemma idem_lprod (L : List M) (h1 : ∀ x ∈ L, IsIdempotentElem x) (h2 : ∀ x ∈ L, ∀ y ∈ L, Commute x y) :
    IsIdempotentElem L.prod := by
  induction L with
  | nil => exact IsIdempotentElem.one
  | cons x L ih =>
    rw [List.prod_cons]
    refine IsIdempotentElem.mul_of_commute ?_ (h1 x (by simp)) (ih (fun y hy => h1 y (by simp [hy]))
      fun y hy z hz => h2 y (by simp [hy]) z (by simp [hz]))
    exact comm_lprod L x fun y hy => h2 x (by simp) y (by simp [hy])
end

lemma diag_lprod {B : Type} [CommRing B] (L : List (Fin n → B)) :
    (L.map Matrix.diagonal).prod = Matrix.diagonal fun m => (L.map fun d => d m).prod := by
  induction L with
  | nil => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  | cons d L ih => simp [List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

lemma EntriesInIdeal₂.mul_mul {B : Type} [CommRing B] {I J : Ideal B} {x y : Matrix (Fin n) (Fin n) B} (h : EntriesInIdeal₂ I x)
    (h' : EntriesInIdeal₂ J y) : EntriesInIdeal₂ (I * J) (x * y) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)

lemma idem_zero (A : CompleteNoetherianLocalAlgebra E) {x : Matrix (Fin n) (Fin n) A.R} (h : IsIdempotentElem x)
    (h0 : EntriesInIdeal₂ (maximalIdeal A.R) x) : x = 0 := by
  have p : ∀ N, EntriesInIdeal₂ (maximalIdeal A.R ^ (2 ^ N)) x := fun N => by
    induction N with
    | zero => simpa using h0
    | succ N ih =>
      have := ih.mul_mul ih
      rw [h.eq, ← pow_add, ← two_mul, ← pow_succ'] at this; exact this
  refine eq_of_forall_MQ_maximalIdeal_pow A fun N i j => ?_
  rw [sub_zero]
  exact Ideal.pow_le_pow_right (Nat.lt_two_pow_self (n := N + 1)).le (p (N + 1) i j)

lemma diag_sum {B : Type} [CommRing B] (s : Finset ℕ) (f : ℕ → Fin n → B) :
    ∑ k ∈ s, Matrix.diagonal (f k) = Matrix.diagonal (∑ k ∈ s, f k) :=
  (map_sum (Matrix.diagonalAddMonoidHom (Fin n) B) f s).symm

lemma map_scalar {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (x : B) :
    φ.mapMatrix (Matrix.scalar (Fin n) x) = Matrix.scalar (Fin n) (φ x) := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

open Classical in
lemma proj (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) (a : GL (Fin n) A.R) (ha : a ^ e = 1) {t : A.R}
    (ht : t ^ e = 1) (d : Fin n → kl l) (hd : (rr A).mapMatrix a.val = Matrix.diagonal d) (i : Fin n)
    (hti : rr A t = d i) : ∃ Pm : Matrix (Fin n) (Fin n) A.R, IsIdempotentElem Pm ∧
      (∀ Z, Z * a.val = a.val * Z → Commute Z Pm) ∧
      (rr A).mapMatrix Pm = Matrix.diagonal fun m => if d m = d i then 1 else 0 := by
  have e0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  obtain ⟨c, hc⟩ := unit_nat A he
  set β := Matrix.scalar (Fin n) (t ^ (e - 1)) * a.val
  have sc : ∀ x : A.R, ∀ M : Matrix (Fin n) (Fin n) A.R, Commute (Matrix.scalar (Fin n) x) M :=
    fun x M => Matrix.scalar_commute x (fun _ => Commute.all _ _) M
  have βe : β ^ e = 1 := by
    rw [(sc _ _).mul_pow, ← map_pow, ← pow_mul, mul_comm (e - 1), pow_mul, ht, one_pow, map_one, one_mul,
      ← Units.val_pow_eq_pow_val, ha, Units.val_one]
  set S := ∑ k ∈ Finset.range e, β ^ k
  have βS : β * S = S := by
    have h1 := Finset.sum_range_succ (fun k => β ^ k) e
    have h2 := Finset.sum_range_succ' (fun k => β ^ k) e
    rw [Finset.mul_sum]
    simp only [← pow_succ'] 
    rw [h1, βe, pow_zero] at h2
    exact (add_right_cancel h2).symm
  have pS : ∀ k, β ^ k * S = S := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, βS, ih]
  have SS : S * S = (e : A.R) • S := by
    rw [Finset.sum_mul]; simp only [pS, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  set x : A.R := ((c⁻¹ : A.Rˣ) : A.R)
  have xe : x * (e : A.R) = 1 := by rw [← hc]; exact Units.inv_mul c
  refine ⟨x • S, ?_, fun Z hZ => ?_, ?_⟩
  · show x • S * (x • S) = x • S
    rw [smul_mul_smul_comm, SS, smul_smul, mul_assoc, xe, mul_one]
  · have zβ : Commute Z β := by
      refine ((sc _ Z).symm).mul_right ?_
      exact hZ
    exact (Commute.sum_right _ _ _ fun k _ => zβ.pow_right k).smul_right x
  · have mβ : (rr A).mapMatrix β = Matrix.diagonal fun m => rr A t ^ (e - 1) * d m := by
      rw [map_mul, map_scalar, hd, map_pow]
      ext p q; by_cases h : p = q
      · subst h; simp
      · simp [h]
    have dme : ∀ m, d m ^ e = 1 := fun m => by
      have := congrArg (fun u : GL (Fin n) A.R => (rr A).mapMatrix u.val) ha
      simp only [Units.val_pow_eq_pow_val, map_pow, hd, Units.val_one, map_one, Matrix.diagonal_pow] at this
      have := congrFun₂ this m m
      simpa using this
    have xr : rr A x * (e : kl l) = 1 := by rw [← map_natCast (rr A), ← map_mul, xe, map_one]
    rw [Matrix.smul_eq_diagonal_mul, map_mul, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
      map_sum]
    simp only [map_pow, mβ, Matrix.diagonal_pow]
    rw [diag_sum, Matrix.diagonal_mul_diagonal]
    congr 1; funext m
    simp only [Finset.sum_apply, Pi.pow_apply]
    have di0 : d i ≠ 0 := fun h => by have := dme i; rw [h, zero_pow e0] at this; exact zero_ne_one this
    by_cases c1 : d m = d i
    · rw [if_pos c1, c1, hti, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero e0), dme i]
      simp [xr]
    · rw [if_neg c1]
      have ζ1 : (rr A t) ^ (e - 1) * d m ≠ 1 := fun h => c1 (by
        have h2 : (d i) ^ (e - 1) * d i = 1 := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero e0), dme i]
        rw [hti] at h
        exact mul_left_cancel₀ (pow_ne_zero _ di0) (h.trans h2.symm))
      rw [geom_sum_eq ζ1, mul_pow, ← pow_mul, hti, mul_comm (e - 1), pow_mul, dme i, one_pow, one_mul, dme m,
        sub_self, zero_div, mul_zero]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

lemma rr_entry_of_map_eq {A : CompleteNoetherianLocalAlgebra E} {u : GL (Fin n) A.R} {v : GL (Fin n) (kl l)} (h : map (rr A) u = v)
    (i j : Fin n) : rr A (u.val i j) = v.val i j := by rw [← h]; rfl
lemma rr_mapMatrix_of_map_eq {A : CompleteNoetherianLocalAlgebra E} {u : GL (Fin n) A.R} {v : GL (Fin n) (kl l)} (h : map (rr A) u = v) :
    (rr A).mapMatrix u.val = v.val := by rw [← h]; rfl

lemma diag_lprod' {B ι : Type} [CommRing B] (L : List ι) (q : ι → Fin n → B) :
    (L.map fun j => Matrix.diagonal (q j)).prod = Matrix.diagonal fun m => (L.map fun j => q j m).prod := by
  induction L with
  | nil => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  | cons d L ih => simp [List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

open Classical in
lemma exists_commuting_orthogonal_idempotents (D : InducedCharacterData E k k' P ρb X ψ) (A : CompleteNoetherianLocalAlgebra E) {r : Rep n A.R} (hr : LiftP A k P (cj X ρb) r) :
    ∃ Em : Fin n → Matrix (Fin n) (Fin n) A.R, (∀ i, IsIdempotentElem (Em i)) ∧
      (∀ i m, i ≠ m → Em i * Em m = 0) ∧ (∀ i, ∀ h ∈ loc k' P, Commute (r h).val (Em i)) ∧
      ∀ i, (rr A).mapMatrix (Em i) = Matrix.diagonal fun m => if m = i then 1 else 0 := by
  obtain ⟨e, e0, he, hψ⟩ := D.exists_e
  obtain ⟨α, hα⟩ := alpha D A hr he hψ
  have rI : ∀ σ ∈ loc k' P, map (rr A) (r σ) = TensorProductLifting.dg ψ σ := fun σ hσ => by
    rw [hr.2.2 _ (D.sub hσ), D.conjEqDiagonal _ hσ]
  have Pex : ∀ σ ∈ Ine P ⊓ Gal k', ∀ i : Fin n, ∃ Pm : Matrix (Fin n) (Fin n) A.R, IsIdempotentElem Pm ∧
      (∀ Z, Z * (α σ).val = (α σ).val * Z → Commute Z Pm) ∧
      (rr A).mapMatrix Pm = Matrix.diagonal fun m => if ψ m σ = ψ i σ then 1 else 0 := fun σ hσ i => by
    obtain ⟨a1, a2, -, -⟩ := hα σ hσ
    have ha : ((r σ).val i i) ^ e - 1 ∈ maximalIdeal A.R := by
      rw [← ker_residueMap, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
      rw [rr_entry_of_map_eq (rI σ (mem_loc_of_mem_inertia hσ)), diagonalRep_val, Matrix.diagonal_apply_eq, ← Units.val_pow_eq_pow_val,
        hψ σ hσ i, Units.val_one]
    obtain ⟨t, ht, hta⟩ := teich A he _ ha
    have ma : (rr A).mapMatrix (α σ).val = Matrix.diagonal fun m => (ψ m σ : kl l) := by
      rw [rr_mapMatrix_of_map_eq ((congr_iff_map_residue_eq.1 a2).trans (rI σ (mem_loc_of_mem_inertia hσ))), diagonalRep_val]
    have rt : rr A t = (ψ i σ : kl l) := by
      rw [← sub_add_cancel t ((r σ).val i i), map_add, (ker_residueMap A ▸ hta : _ ∈ RingHom.ker (rr A)), zero_add,
        rr_entry_of_map_eq (rI σ (mem_loc_of_mem_inertia hσ)), diagonalRep_val, Matrix.diagonal_apply_eq]
    obtain ⟨Pm, p1, p2, p3⟩ := proj A he (α σ) a1 ht _ ma i rt
    refine ⟨Pm, p1, p2, ?_⟩
    rw [p3]; congr 1; funext m; congr 1; exact propext ⟨fun h => Units.ext h, fun h => congrArg _ h⟩
  choose! Pm hP1 hP2 hP3 using Pex
  choose σp hσp hσne using D.dist
  let Q : Fin n → Fin n → Matrix (Fin n) (Fin n) A.R := fun i j =>
    if h : j = i then 1 else Pm (σp i j (Ne.symm h)) i
  let good : Matrix (Fin n) (Fin n) A.R → Prop := fun x => x = 1 ∨ ∃ σ ∈ Ine P ⊓ Gal k', ∃ i, x = Pm σ i
  have gQ : ∀ i j, good (Q i j) := fun i j => by
    by_cases h : j = i
    · left; simp [Q, h]
    · right; exact ⟨_, hσp i j (Ne.symm h), i, by simp [Q, h]⟩
  have gI : ∀ x, good x → IsIdempotentElem x := by
    rintro x (rfl | ⟨σ, hσ, i, rfl⟩)
    · exact IsIdempotentElem.one
    · exact hP1 σ hσ i
  have αP : ∀ σ ∈ Ine P ⊓ Gal k', ∀ x, good x → Commute (α σ).val x := by
    rintro σ hσ x (rfl | ⟨σ', hσ', i', rfl⟩)
    · exact Commute.one_right _
    · refine hP2 σ' hσ' i' _ ?_
      have := congrArg Units.val ((hα σ hσ).2.2.2 σ' hσ')
      simpa only [Units.val_mul] using this
  have gC : ∀ x y, good x → good y → Commute x y := by
    rintro x y (rfl | ⟨σ, hσ, i, rfl⟩) hy
    · exact Commute.one_left _
    · exact (hP2 σ hσ i y (αP σ hσ y hy).eq.symm).symm
  have gR : ∀ h ∈ loc k' P, ∀ x, good x → Commute (r h).val x := by
    rintro h hh x (rfl | ⟨σ, hσ, i, rfl⟩)
    · exact Commute.one_right _
    · exact hP2 σ hσ i _ ((hα σ hσ).2.2.1 h hh)
  let Em : Fin n → Matrix (Fin n) (Fin n) A.R := fun i => ((List.finRange n).map (Q i)).prod
  have mem : ∀ i, ∀ x ∈ (List.finRange n).map (Q i), good x := fun i x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact gQ i j
  have EI : ∀ i, IsIdempotentElem (Em i) := fun i =>
    idem_lprod _ (fun x hx => gI x (mem i x hx)) fun x hx y hy => gC x y (mem i x hx) (mem i y hy)
  have EC : ∀ i m, Commute (Em i) (Em m) := fun i m =>
    comm_lprod _ _ fun y hy => (comm_lprod _ _ fun x hx => gC y x (mem m y hy) (mem i x hx)).symm
  have ER : ∀ i, ∀ h ∈ loc k' P, Commute (r h).val (Em i) := fun i h hh =>
    comm_lprod _ _ fun x hx => gR h hh x (mem i x hx)
  have Ered : ∀ i, (rr A).mapMatrix (Em i) = Matrix.diagonal fun m => if m = i then 1 else 0 := fun i => by
    let q : Fin n → Fin n → kl l := fun j m =>
      if h : j = i then 1 else if ψ m (σp i j (Ne.symm h)) = ψ i (σp i j (Ne.symm h)) then 1 else 0
    have e1 : ∀ j, (rr A).mapMatrix (Q i j) = Matrix.diagonal (q j) := fun j => by
      by_cases h : j = i
      · simp only [Q, q, h, dite_true, map_one]; rfl
      · simp only [Q, q, h, dite_false]; exact hP3 _ (hσp i j (Ne.symm h)) i
    rw [map_list_prod, List.map_map, show (⇑(rr A).mapMatrix ∘ Q i) = fun j => Matrix.diagonal (q j) from
      funext e1, diag_lprod']
    congr 1; funext m
    by_cases hm : m = i
    · rw [if_pos hm]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      subst hm; by_cases h : j = m
      · simp only [q, dif_pos h]
      · simp only [q, dif_neg h, if_true]
    · rw [if_neg hm]
      refine List.prod_eq_zero (List.mem_map.2 ⟨m, List.mem_finRange m, ?_⟩)
      simp only [q, dif_neg hm]
      rw [if_neg fun e => hσne i m (Ne.symm hm) e.symm]
  refine ⟨Em, EI, fun i m hne => ?_, fun i h hh => ER i h hh, Ered⟩
  refine idem_zero A (IsIdempotentElem.mul_of_commute (EC i m) (EI i) (EI m)) fun a b => ?_
  rw [← ker_residueMap]
  have z : (rr A).mapMatrix (Em i * Em m) = 0 := by
    rw [map_mul, Ered, Ered, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext p
    by_cases h : p = i
    · subst h; simp [hne]
    · simp [h]
  exact congrFun₂ z a b

open Classical in
lemma exists_diagonalizing_congr_one (D : InducedCharacterData E k k' P ρb X ψ) (A : CompleteNoetherianLocalAlgebra E) {r : Rep n A.R} (hr : LiftP A k P (cj X ρb) r) :
    ∃ W : GL (Fin n) A.R, Cong (maximalIdeal A.R) W 1 ∧ (∀ i, W.val i i = 1) ∧
      ∀ h ∈ loc k' P, ∀ a b, a ≠ b → (W⁻¹ * r h * W).val a b = 0 := by
  obtain ⟨Em, EI, EE, ER, Ered⟩ := exists_commuting_orthogonal_idempotents D A hr
  let Wm : Matrix (Fin n) (Fin n) A.R := Matrix.of fun a b => Em b a b
  have rW : ∀ a b, rr A (Wm a b) = (1 : GL (Fin n) (kl l)).val a b := fun a b => by
    have := congrFun₂ (Ered b) a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    simp only [Wm, Matrix.of_apply, this, Units.val_one, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : a = b <;> simp [h]
  obtain ⟨W0, hW0⟩ := GL_lift A Wm 1 rW
  let Δ : Fin n → Matrix (Fin n) (Fin n) A.R := fun i => Matrix.diagonal fun m => if m = i then 1 else 0
  have key : ∀ i, Em i * W0.val = W0.val * Δ i := fun i => by
    rw [hW0]; ext a b
    have L : (Em i * Wm) a b = (Em i * Em b) a b := by simp only [Matrix.mul_apply, Wm, Matrix.of_apply]
    have R : (Wm * Δ i) a b = Em b a b * (if b = i then 1 else 0) := by
      simp only [Δ, Matrix.mul_diagonal, Wm, Matrix.of_apply]
    rw [L, R]
    by_cases h : b = i
    · subst h; rw [(EI b).eq, if_pos rfl, mul_one]
    · rw [EE i b (Ne.symm h), if_neg h, mul_zero, Matrix.zero_apply]
  have W1 : W0⁻¹.val * W0.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have W2 : W0.val * W0⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have eΔ : ∀ i, Δ i = W0⁻¹.val * Em i * W0.val := fun i => by
    rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, W1, Matrix.one_mul]
  have Zd : ∀ h ∈ loc k' P, ∀ a b, a ≠ b → (W0⁻¹.val * (r h).val * W0.val) a b = 0 := fun h hh a b hab => by
    set Z := W0⁻¹.val * (r h).val * W0.val
    have c : Z * Δ a = Δ a * Z := by
      rw [eΔ]; simp only [Z, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W0.val W0⁻¹.val, W2, Matrix.one_mul, ← Matrix.mul_assoc (r h).val,
        (ER a h hh).eq, Matrix.mul_assoc, ← Matrix.mul_assoc W0.val W0⁻¹.val, W2, Matrix.one_mul]
    have := congrFun₂ c a b
    simp only [Δ, Matrix.mul_diagonal, Matrix.diagonal_mul, if_true, one_mul, if_neg (Ne.symm hab), mul_zero] at this
    exact this.symm
  have du : ∀ i, IsUnit (W0.val i i) := fun i => by
    by_contra c
    have : rr A (W0.val i i) = 0 := (RingHom.mem_ker).1 ((ker_residueMap A).symm ▸ c)
    rw [hW0, rW, Units.val_one, Matrix.one_apply_eq] at this
    exact one_ne_zero this
  let u : Fin n → A.Rˣ := fun i => (du i).unit
  let Dg : GL (Fin n) A.R := TensorProductLifting.dg (fun i _ => (u i)⁻¹) 1
  refine ⟨W0 * Dg, ?_, fun i => ?_, fun h hh a b hab => ?_⟩
  · rw [congr_iff_map_residue_eq, map_mul, map_one]
    have m1 : map (rr A) W0 = 1 := Units.ext (by ext a b; exact (congrArg (rr A) (congrFun₂ hW0 a b)).trans (rW a b))
    rw [m1, one_mul]
    refine Units.ext ?_
    ext a b; by_cases h : a = b
    · subst h
      have : rr A (W0.val a a) = 1 := by rw [hW0, rW]; simp
      simp [Dg, diagonalRep_val, Matrix.one_apply, u, map, map_units_inv, this]
    · simp [Dg, diagonalRep_val, Matrix.one_apply, h, map]
  · simp [Dg, diagonalRep_val, Matrix.mul_diagonal, u]
  · have : (W0 * Dg)⁻¹ * r h * (W0 * Dg) = Dg⁻¹ * (W0⁻¹ * r h * W0) * Dg := by group
    rw [this]
    have e1 : (Dg⁻¹).val = Matrix.diagonal fun j => ((((u j)⁻¹)⁻¹ : A.Rˣ) : A.R) := rfl
    have gen : ∀ Z : Matrix (Fin n) (Fin n) A.R, ((Dg⁻¹).val * Z * Dg.val) a b =
        (((u a)⁻¹⁻¹ : A.Rˣ) : A.R) * Z a b * (((u b)⁻¹ : A.Rˣ) : A.R) := fun Z => by
      rw [e1, diagonalRep_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have z : ((W0⁻¹ * r h * W0 : GL (Fin n) A.R) : Matrix (Fin n) (Fin n) A.R) a b = 0 := by
      have := Zd h hh a b hab; rwa [← Units.val_mul, ← Units.val_mul] at this
    rw [Units.val_mul, Units.val_mul, gen, z, mul_zero, zero_mul]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

structure InducedCharacterChoices (D : InducedCharacterData E k k' P ρb X ψ) where
  X0 : GL (Fin n) (OE E)
  hX0 : map (rs E) X0 = X
  T0 : G → (OE E)ˣ
  T0h : IsHom (loc k' P) T0
  T0s : Sm (loc k' P) T0
  T0r : ∀ h ∈ loc k' P, rs E (T0 h : OE E) = (ψ D.i0 h : kl l)
  T0e : ∃ e, ¬ l ∣ e ∧ ∀ h ∈ loc k' P, (T0 h : OE E) ^ e = 1
  ct : Fin n → (OE E)ˣ
  ctr : ∀ i, rs E (ct i : OE E) = (cj X ρb (D.gr i)).val i D.i0
  ct0 : ct D.i0 = 1
  φ' : G
  τ' : G
  hφ : IsFrob k' P φ'
  hτ : GeneratesProLInertia l k' P τ'

lemma rr_integersCompleteLocal_eq_rs (fd : FiniteDimensional ℚ_[l] E) (o : OE E) : rr (integersCompleteLocal E fd) o = rs E o := by
  exact residueMap_algebraMap₃ (integersCompleteLocal E fd) o

lemma mat_range {M N : Matrix (Fin n) (Fin n) (kl l)} (h : ∀ i j, M i j ∈ (rs E).range)
    (h' : ∀ i j, N i j ∈ (rs E).range) : ∀ i j, (M * N) i j ∈ (rs E).range := fun i j => by
  rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h i k) (h' k j)

lemma InducedCharacterData.exists_lift_matrix (D : InducedCharacterData E k k' P ρb X ψ) : ∃ X0 : GL (Fin n) (OE E), map (rs E) X0 = X := by
  choose o ho using D.EntryMemRange
  obtain ⟨X0, hX0⟩ := GL_lift (integersCompleteLocal E D.fd) (n := n) (fun i j => o i j) X fun i j => by
    rw [rr_integersCompleteLocal_eq_rs]; exact ho i j
  refine ⟨X0, Units.ext ?_⟩
  ext i j; change rs E (X0.val i j) = _; rw [hX0]; exact ho i j

lemma InducedCharacterData.residual_entry_mem_range (D : InducedCharacterData E k k' P ρb X ψ) {g : G} (hg : g ∈ loc k P) (i j : Fin n) :
    (cj X ρb g).val i j ∈ (rs E).range := by
  obtain ⟨X0, hX0⟩ := D.exists_lift_matrix
  have h1 : ∀ i j, X.val i j ∈ (rs E).range := D.EntryMemRange
  have h2 : ∀ i j, (X⁻¹).val i j ∈ (rs E).range := fun i j => ⟨(X0⁻¹).val i j, by
    have := congrArg (fun u : GL (Fin n) (kl l) => u.val i j) (congrArg (·⁻¹) hX0)
    simp only [← map_inv] at this; exact this⟩
  have h3 : ∀ i j, (ρb g).val i j ∈ (rs E).range := D.ov.2.2 g hg
  simp only [cj, Units.val_mul]
  exact mat_range (mat_range h1 h3) h2 i j

lemma InducedCharacterData.psi_range (D : InducedCharacterData E k k' P ρb X ψ) {h : G} (hh : h ∈ loc k' P) (i : Fin n) :
    (ψ i h : kl l) ∈ (rs E).range := by
  have := D.residual_entry_mem_range (D.sub hh) i i
  rwa [D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply_eq] at this

lemma mem_maximalIdeal_iff_residue_eq_zero₂ {o : OE E} : o ∈ maximalIdeal (OE E) ↔ rs E o = 0 := by rw [mem_lam, residue_eq_zero_iff_norm_lt_one₃]

lemma teichO (fd : FiniteDimensional ℚ_[l] E) {e : ℕ} (he : ¬ l ∣ e) (o : OE E) (ho : rs E o ^ e = 1) :
    ∃ u : (OE E)ˣ, (u : OE E) ^ e = 1 ∧ rs E u = rs E o := by
  have e0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  have m : (o ^ e - 1 : OE E) ∈ maximalIdeal (OE E) :=
    mem_maximalIdeal_iff_residue_eq_zero₂.2 (by rw [map_sub, map_pow, ho, map_one, sub_self])
  obtain ⟨t, ht, hto⟩ := teich (integersCompleteLocal E fd) he o m
  have ht' : (show OE E from t) ^ e = 1 := ht
  refine ⟨Units.ofPowEqOne (show OE E from t) e ht' e0, ht', ?_⟩
  have m2 : ((show OE E from t) - o) ∈ maximalIdeal (OE E) := hto
  have := mem_maximalIdeal_iff_residue_eq_zero₂.1 m2
  rw [map_sub, sub_eq_zero] at this; exact this

lemma teichmuller_unique_integers (fd : FiniteDimensional ℚ_[l] E) {e : ℕ} (he : ¬ l ∣ e) {t t' : OE E} (h : t ^ e = 1)
    (h' : t' ^ e = 1) (d : rs E t = rs E t') : t = t' :=
  have m : (t - t' : OE E) ∈ maximalIdeal (OE E) := mem_maximalIdeal_iff_residue_eq_zero₂.2 (by rw [map_sub, d, sub_self])
  teichmuller_unique₂ (integersCompleteLocal E fd) he h h' m

lemma InducedCharacterData.exists_teichmuller_lift_char (D : InducedCharacterData E k k' P ρb X ψ) : ∃ T0 : G → (OE E)ˣ, IsHom (loc k' P) T0 ∧ Sm (loc k' P) T0 ∧
    (∀ h ∈ loc k' P, rs E (T0 h : OE E) = (ψ D.i0 h : kl l)) ∧
    ∃ e, ¬ l ∣ e ∧ ∀ h ∈ loc k' P, (T0 h : OE E) ^ e = 1 := by
  classical
  obtain ⟨e, e0, he, hx⟩ := _root_.TameTaylorWilesSystems.TameRingComponents.exists_e (E := E) D.fd
  have ex : ∀ x ∈ (rs E).range, x ≠ 0 → ∃ u : (OE E)ˣ, (u : OE E) ^ e = 1 ∧ rs E u = x := fun x hx0 hne => by
    obtain ⟨o, rfl⟩ := hx0
    exact teichO D.fd he o (hx _ ⟨o, rfl⟩ hne)
  have uq : ∀ u v : (OE E)ˣ, (u : OE E) ^ e = 1 → (v : OE E) ^ e = 1 → rs E u = rs E v → u = v :=
    fun u v hu hv h => Units.ext (teichmuller_unique_integers D.fd he hu hv h)
  have := fun h (hh : h ∈ loc k' P) => ex _ (D.psi_range hh D.i0) (Units.ne_zero _)
  choose! T0 h1 h2 using this
  refine ⟨T0, fun a ha b hb => ?_, ?_, h2, e, he, h1⟩
  · refine uq _ _ (h1 _ (mul_mem ha hb)) (by rw [Units.val_mul, mul_pow, h1 a ha, h1 b hb, one_mul]) ?_
    rw [h2 _ (mul_mem ha hb), Units.val_mul, map_mul, h2 a ha, h2 b hb, D.psi_hom D.i0 a ha b hb, Units.val_mul]
  · obtain ⟨N, fN, hN⟩ := D.ov.2.1
    refine ⟨N, fN, fun g hg hgN => uq _ _ (h1 g hg) (by simp) ?_⟩
    rw [h2 g hg, Units.val_one, map_one]
    have := D.conjEqDiagonal g hg
    rw [cj, hN g (D.sub hg) hgN, mul_one, mul_inv_cancel] at this
    have := congrArg (fun u : GL (Fin n) (kl l) => u.val D.i0 D.i0) this
    simp only [Units.val_one, Matrix.one_apply_eq, diagonalRep_val, Matrix.diagonal_apply_eq] at this
    exact this.symm

lemma InducedCharacterData.exists_unit_lifts (D : InducedCharacterData E k k' P ρb X ψ) : ∃ ct : Fin n → (OE E)ˣ,
    (∀ i, rs E (ct i : OE E) = (cj X ρb (D.gr i)).val i D.i0) ∧ ct D.i0 = 1 := by
  classical
  have ex : ∀ i, ∃ u : (OE E)ˣ, rs E u = (cj X ρb (D.gr i)).val i D.i0 := fun i => by
    obtain ⟨o, ho⟩ := D.residual_entry_mem_range (D.gr_mem i) i D.i0
    have : IsUnit o := unit_iff.2 fun h => D.gr_ne i (by rw [← ho]; exact residue_eq_zero_iff_norm_lt_one₃.2 h)
    exact ⟨this.unit, ho⟩
  choose u hu using ex
  refine ⟨fun i => if i = D.i0 then 1 else u i, fun i => ?_, by simp⟩
  by_cases h : i = D.i0
  · subst h; simp [D.gr0, cj, D.ov.1.one]
  · simp [h, hu i]

lemma InducedCharacterChoices.ex (D : InducedCharacterData E k k' P ρb X ψ) : Nonempty (InducedCharacterChoices D) := by
  obtain ⟨X0, hX0⟩ := D.exists_lift_matrix
  obtain ⟨T0, a, b, c, c'⟩ := D.exists_teichmuller_lift_char
  obtain ⟨ct, d, e⟩ := D.exists_unit_lifts
  have := D.fd'
  have := nf k'
  have := D.K.2.1
  obtain ⟨φ', hφ⟩ := exists_frob k' P
  obtain ⟨τ', hτ⟩ := exists_inertia_generator D.K'
  exact ⟨⟨X0, hX0, T0, a, b, c, c', ct, d, e, φ', τ', hφ, hτ⟩⟩
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

noncomputable def Cv {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E) (T : Matrix (Fin n) (Fin n) A.R)
    (i : Fin n) : A.R := by
  classical exact algebraMap (OE E) A.R (F.ct i) * (if i = D.i0 then 1 else 1 + T i i)

open Classical in
noncomputable def inducedMatrix₂ {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E) (a : G → A.R)
    (T : Matrix (Fin n) (Fin n) A.R) (g : G) : Matrix (Fin n) (Fin n) A.R := fun i j =>
  if (D.gr i)⁻¹ * g * D.gr j ∈ loc k' P then
    Cv F A T i * a ((D.gr i)⁻¹ * g * D.gr j) * Ring.inverse (Cv F A T j) else 0

variable {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E)

lemma isUnit_Cv_of_mem_maximalIdeal {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) (i : Fin n) :
    IsUnit (Cv F A T i) := by
  classical
  refine ((F.ct i).isUnit.map _).mul ?_
  split_ifs
  · exact isUnit_one
  · refine (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + T i i) (b := -T i i) (by ring)).resolve_right
      fun h => (maximalIdeal.isMaximal A.R).ne_top ?_
    exact (Ideal.eq_top_of_isUnit_mem _ (neg_mem (hT i i)) h)

open Classical in
lemma inducedMatrix_mul {a : G → A.R} (ha : ∀ x ∈ loc k' P, ∀ y ∈ loc k' P, a (x * y) = a x * a y)
    {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) {g g' : G} (hg : g ∈ loc k P)
    (hg' : g' ∈ loc k P) : inducedMatrix₂ F A a T (g * g') = inducedMatrix₂ F A a T g * inducedMatrix₂ F A a T g' := by
  ext i j
  obtain ⟨k0, hk0⟩ := cos_ex D (mul_mem hg' (D.gr_mem j))
  rw [Matrix.mul_apply, Finset.sum_eq_single k0]
  · have hu : (D.gr k0)⁻¹ * g' * D.gr j ∈ loc k' P := by simpa [mul_assoc] using hk0
    have ew : (D.gr i)⁻¹ * (g * g') * D.gr j = ((D.gr i)⁻¹ * g * D.gr k0) * ((D.gr k0)⁻¹ * g' * D.gr j) := by
      group
    simp only [inducedMatrix₂, if_pos hu]
    by_cases hv : (D.gr i)⁻¹ * g * D.gr k0 ∈ loc k' P
    · rw [if_pos hv, ew, if_pos (mul_mem hv hu), ha _ hv _ hu]
      have := Ring.inverse_mul_cancel _ (isUnit_Cv_of_mem_maximalIdeal F A hT k0)
      calc Cv F A T i * (a ((D.gr i)⁻¹ * g * D.gr k0) * a ((D.gr k0)⁻¹ * g' * D.gr j)) *
          Ring.inverse (Cv F A T j) = Cv F A T i * a ((D.gr i)⁻¹ * g * D.gr k0) *
            (Ring.inverse (Cv F A T k0) * Cv F A T k0) * a ((D.gr k0)⁻¹ * g' * D.gr j) *
            Ring.inverse (Cv F A T j) := by rw [this]; ring
        _ = _ := by ring
    · rw [if_neg hv, zero_mul, ew, if_neg fun h => hv (by
        have := mul_mem h (inv_mem hu)
        rwa [mul_inv_cancel_right] at this)]
  · intro b _ hb
    rw [show inducedMatrix₂ F A a T g' b j = 0 from if_neg fun h => hb (coset_index_unique D (g := g' * D.gr j)
      (by simpa [mul_assoc] using h) hk0), mul_zero]
  · simp

open Classical in
lemma inducedMatrix_one {a : G → A.R} (ha : a 1 = 1) {T : Matrix (Fin n) (Fin n) A.R}
    (hT : ∀ i j, T i j ∈ maximalIdeal A.R) : inducedMatrix₂ F A a T 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [inducedMatrix₂, ha, Ring.mul_inverse_cancel _ (isUnit_Cv_of_mem_maximalIdeal F A hT i)]
  · rw [Matrix.one_apply_ne h]
    exact if_neg fun c => h (cos_inj D (by simpa using c))

open Classical in
lemma residual_entry_eq_induced (g : G) (hg : g ∈ loc k P) (i j : Fin n) : (cj X ρb g).val i j =
    if (D.gr i)⁻¹ * g * D.gr j ∈ loc k' P then rs E (F.ct i : OE E) * (ψ D.i0 ((D.gr i)⁻¹ * g * D.gr j) : kl l) *
      (rs E (F.ct j : OE E))⁻¹ else 0 := by
  classical
  have c0 : ∀ j, rs E (F.ct j : OE E) ≠ 0 := fun j => by rw [F.ctr]; exact D.gr_ne j
  have := induced D (cj X ρb) D.hom (ψ D.i0) (fun j => Units.mk0 _ (c0 j))
    (fun h hh m => by rw [D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply]; split_ifs <;> simp_all)
    (fun j m => by
      by_cases hm : m = j
      · subst hm; simp [F.ctr]
      · rw [if_neg hm, base_column_entry_eq_zero D j m hm]) g hg i j
  rw [this]; split_ifs <;> simp

lemma residue_ringInverse {x : A.R} (hx : IsUnit x) : rr A (Ring.inverse x) = (rr A x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit, map_units_inv]

open Classical in
lemma inducedMatrix_residue {a : G → A.R} (ha : ∀ h ∈ loc k' P, rr A (a h) = (ψ D.i0 h : kl l))
    {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) {g : G} (hg : g ∈ loc k P) :
    (rr A).mapMatrix (inducedMatrix₂ F A a T g) = (cj X ρb g).val := by
  have rC : ∀ i, rr A (Cv F A T i) = rs E (F.ct i : OE E) := fun i => by
    have : rr A (if i = D.i0 then 1 else 1 + T i i) = 1 := by
      split_ifs
      · exact map_one _
      · rw [map_add, map_one, (ker_residueMap A ▸ hT i i : T i i ∈ RingHom.ker (rr A)), add_zero]
    simp only [Cv, map_mul, this, mul_one, residueMap_algebraMap₃]
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, residual_entry_eq_induced F g hg]
  simp only [inducedMatrix₂]
  split_ifs with h
  · rw [map_mul, map_mul, residue_ringInverse A (isUnit_Cv_of_mem_maximalIdeal F A hT j), rC, rC, ha _ h]
  · exact map_zero _

open Classical in
lemma inducedMatrix_smooth {a : G → A.R} (hs : ∀ N, ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ h ∈ loc k' P, h ∈ Gal K →
      a h - 1 ∈ maximalIdeal A.R ^ N) {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R)
    (N : ℕ) : ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ g ∈ loc k P, g ∈ Gal K →
      EntriesInIdeal₂ (maximalIdeal A.R ^ N) (inducedMatrix₂ F A a T g - 1) := by
  obtain ⟨K1, f1, h1⟩ := hs N
  have := D.fd'
  obtain ⟨M, fM, lM, nM⟩ := exists_normal (K1 ⊔ k')
  refine ⟨M, fM, fun g hg hgM => ?_⟩
  have gK : ∀ i, (D.gr i)⁻¹ * g * D.gr i ∈ loc k' P ∧ (D.gr i)⁻¹ * g * D.gr i ∈ Gal K1 := fun i => by
    have m1 := nM (D.gr i)⁻¹ g hgM
    rw [inv_inv] at m1
    exact ⟨⟨(Dec P).mul_mem ((Dec P).mul_mem ((Dec P).inv_mem (D.gr_mem i).1) hg.1) (D.gr_mem i).1,
      Gal_anti (le_sup_right.trans lM) m1⟩, Gal_anti (le_sup_left.trans lM) m1⟩
  intro i j
  rw [Matrix.sub_apply]
  by_cases h : i = j
  · subst h
    simp only [inducedMatrix₂, if_pos (gK i).1, Matrix.one_apply_eq]
    have e : Cv F A T i * a ((D.gr i)⁻¹ * g * D.gr i) * Ring.inverse (Cv F A T i) - 1 =
        (a ((D.gr i)⁻¹ * g * D.gr i) - 1) * (Cv F A T i * Ring.inverse (Cv F A T i)) := by
      rw [mul_comm (Cv F A T i), mul_assoc, Ring.mul_inverse_cancel _ (isUnit_Cv_of_mem_maximalIdeal F A hT i)]; ring
    rw [e]; exact Ideal.mul_mem_right _ _ (h1 _ (gK i).1 (gK i).2)
  · rw [Matrix.one_apply_ne h, sub_zero]
    simp only [inducedMatrix₂]
    rw [if_neg fun c => h (cos_inj D (by
      have := mul_mem (inv_mem (gK i).1) c
      rwa [show ((D.gr i)⁻¹ * g * D.gr i)⁻¹ * ((D.gr i)⁻¹ * g * D.gr j) = (D.gr i)⁻¹ * D.gr j by group] at this))]
    exact zero_mem _

lemma exists_induced_lift {a : G → A.R} (hm : ∀ x ∈ loc k' P, ∀ y ∈ loc k' P, a (x * y) = a x * a y) (h1 : a 1 = 1)
    (hr : ∀ h ∈ loc k' P, rr A (a h) = (ψ D.i0 h : kl l))
    (hs : ∀ N, ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ h ∈ loc k' P, h ∈ Gal K → a h - 1 ∈ maximalIdeal A.R ^ N)
    {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) :
    ∃ r : Rep n A.R, (∀ g ∈ loc k P, (r g).val = inducedMatrix₂ F A a T g) ∧ LiftP A k P (cj X ρb) r := by
  classical
  have u : ∀ g ∈ loc k P, ∃ v : GL (Fin n) A.R, v.val = inducedMatrix₂ F A a T g := fun g hg => by
    have e1 : inducedMatrix₂ F A a T g * inducedMatrix₂ F A a T g⁻¹ = 1 := by
      rw [← inducedMatrix_mul F A hm hT hg (inv_mem hg), mul_inv_cancel, inducedMatrix_one F A h1 hT]
    have e2 : inducedMatrix₂ F A a T g⁻¹ * inducedMatrix₂ F A a T g = 1 := by
      rw [← inducedMatrix_mul F A hm hT (inv_mem hg) hg, inv_mul_cancel, inducedMatrix_one F A h1 hT]
    exact ⟨⟨_, _, e1, e2⟩, rfl⟩
  choose! r hr' using u
  refine ⟨r, hr', fun x hx y hy => Units.ext (by rw [Units.val_mul, hr' _ (mul_mem hx hy), hr' x hx, hr' y hy,
    inducedMatrix_mul F A hm hT hx hy]), continuous_iff_smooth_mod_pow.2 fun N => ?_, fun g hg => Units.ext ?_⟩
  · obtain ⟨K, fK, hK⟩ := inducedMatrix_smooth F A hs hT N
    refine ⟨K, fK, fun g hg hgK => ?_⟩
    have : Cong (maximalIdeal A.R ^ N) (r g) 1 := fun i j => by
      have := hK g hg hgK i j; rwa [← hr' g hg] at this
    simpa [push] using (cong_mk.1 this)
  · rw [← rr_mapMatrix_of_map_eq (A := A) (u := r g) rfl, hr' g hg, inducedMatrix_residue F A hr hT hg]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

noncomputable def offT {B : Type} [CommRing B] (T : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  fun i j => by classical exact if i = j then 0 else T i j
def c1v {B : Type} [CommRing B] (χ : Rep 1 B) (g : G) : B := (χ g).val 0 0
noncomputable def av {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E) (χ : Rep 1 A.R) (g : G) : A.R :=
  algebraMap (OE E) A.R (F.T0 g) * c1v χ g
noncomputable def X0A {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E) : GL (Fin n) A.R :=
  map (algebraMap (OE E) A.R) F.X0

def Rel {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D) (A : CompleteNoetherianLocalAlgebra E) (T : Matrix (Fin n) (Fin n) A.R) (ζ : A.R)
    (ρ : Rep n A.R) : Prop :=
  (∀ i j, T i j ∈ maximalIdeal A.R) ∧ ∃ χ : Rep 1 A.R, IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ ∧
    c1v χ F.φ' = 1 + T D.i0 D.i0 ∧ c1v χ F.τ' = ζ ∧
    ∀ g ∈ loc k P, (cj (X0A F A) ρ g).val * (1 + offT T) = (1 + offT T) * inducedMatrix₂ F A (av F A χ) T g

variable {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

lemma trivialCharacter_definedOver : Over E (loc k' P) (fun _ => (1 : GL (Fin 1) (kl l))) :=
  ⟨fun _ _ _ _ => (mul_one _).symm, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, fun g _ i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩⟩

lemma gl_one_ext₂ {B : Type} [CommRing B] {u v : GL (Fin 1) B} (h : u.val 0 0 = v.val 0 0) : u = v :=
  Units.ext (by ext i j; fin_cases i; fin_cases j; exact h)

lemma characterValue_mul {B : Type} [CommRing B] (χ : Rep 1 B) {H : Subgroup G} (h : IsHom H χ) {x y : G} (hx : x ∈ H)
    (hy : y ∈ H) : c1v χ (x * y) = c1v χ x * c1v χ y := by
  simp [c1v, h x hx y hy, Matrix.mul_apply]

lemma map_residue_conjugatorLift (A : CompleteNoetherianLocalAlgebra E) : map (rr A) (X0A F A) = X := by
  refine Units.ext ?_; ext i j
  have h2 : (map (rs E) F.X0).val i j = X.val i j := congrArg (fun u : GL (Fin n) (kl l) => u.val i j) F.hX0
  exact (residueMap_algebraMap₃ A _).trans h2

lemma lift_conj_of_isLift {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R} (h : IsLift E (loc k P) ρb (maximalIdeal A.R) ρ) :
    LiftP A k P (cj X ρb) (cj (X0A F A) ρ) := by
  obtain ⟨a, b, c⟩ := lift_iff.1 h
  refine ⟨fun x hx y hy => by simp only [cj, a x hx y hy]; group, fun N => ?_, fun g hg => ?_⟩
  · obtain ⟨U, hU, hU'⟩ := b N
    refine ⟨U, hU, fun g hg hgH => ?_⟩
    have : Cong (maximalIdeal A.R ^ N) (ρ g) 1 := hU' g hg hgH
    have := (Cong.mul (Cong.mul (show Cong _ (X0A F A) (X0A F A) from fun _ _ => by simp) this)
      (show Cong _ (X0A F A)⁻¹ (X0A F A)⁻¹ from fun _ _ => by simp))
    intro i j; rw [Matrix.sub_apply]
    have := this i j
    rwa [mul_one, mul_inv_cancel] at this
  · simp only [cj, map_mul, map_inv, map_residue_conjugatorLift, c g hg]

lemma W_ex (A : CompleteNoetherianLocalAlgebra E) {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) :
    ∃ W : GL (Fin n) A.R, W.val = 1 + offT T ∧ map (rr A) W = 1 := by
  classical
  have h : ∀ i j, rr A ((1 + offT T) i j) = (1 : GL (Fin n) (kl l)).val i j := fun i j => by
    by_cases e : i = j
    · subst e; simp [offT]
    · have : rr A (T i j) = 0 := RingHom.mem_ker.1 (ker_residueMap A ▸ hT i j)
      simp [offT, e, Matrix.one_apply_ne e, this]
  obtain ⟨W, hW⟩ := GL_lift A _ 1 h
  exact ⟨W, hW, Units.ext (by ext i j; rw [← h i j, ← hW]; rfl)⟩

lemma chi_ex (A : CompleteNoetherianLocalAlgebra E) {t ζ : A.R} (ht : t ∈ maximalIdeal A.R) (hζ : ζ - 1 ∈ maximalIdeal A.R)
    (hq : ζ ^ residueFieldCard₃ k' P = ζ) : ∃ χ : Rep 1 A.R, IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ ∧
      c1v χ F.φ' = 1 + t ∧ c1v χ F.τ' = ζ := by
  have T := (tameGal l 1 E k' P D.K' D.fd).2 F.φ' F.τ' F.hφ F.hτ (fun _ => 1) 1 (trivialCharacter_definedOver) (fun _ _ => rfl)
    (by simp) A
  obtain ⟨χ, h1, h2, h3⟩ := T.2 (Matrix.scalar (Fin 1) (1 + t)) (Matrix.scalar (Fin 1) ζ)
    (by rw [← map_pow, hq]; exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _))
    (fun i j => by fin_cases i; fin_cases j; simpa using ht) (fun i j => by fin_cases i; fin_cases j; simpa using hζ)
  exact ⟨χ, h1, by simp [c1v, h2], by simp [c1v, h3]⟩

lemma inducingCharacter_spec (A : CompleteNoetherianLocalAlgebra E) {χ : Rep 1 A.R} (hχ : IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ) :
    (∀ x ∈ loc k' P, ∀ y ∈ loc k' P, av F A χ (x * y) = av F A χ x * av F A χ y) ∧ av F A χ 1 = 1 ∧
    (∀ h ∈ loc k' P, rr A (av F A χ h) = (ψ D.i0 h : kl l)) ∧
    ∀ N, ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ h ∈ loc k' P, h ∈ Gal K → av F A χ h - 1 ∈ maximalIdeal A.R ^ N := by
  obtain ⟨a, b, c⟩ := lift_iff.1 hχ
  have r1 : ∀ h ∈ loc k' P, rr A (c1v χ h) = 1 := fun h hh => by
    have := rr_entry_of_map_eq (c h hh) 0 0; simpa [c1v] using this
  refine ⟨fun x hx y hy => ?_, ?_, fun h hh => ?_, fun N => ?_⟩
  · simp only [av, F.T0h x hx y hy, Units.val_mul, map_mul, characterValue_mul χ a hx hy]; ring
  · simp [av, AutomorphyLiftingStatement.IsHom.one F.T0h, c1v, AutomorphyLiftingStatement.IsHom.one a]
  · rw [av, map_mul, residueMap_algebraMap₃, F.T0r h hh, r1 h hh, mul_one]
  · obtain ⟨K1, f1, h1⟩ := F.T0s
    obtain ⟨K2, f2, h2⟩ := continuous_iff_smooth_mod_pow.1 b N
    refine ⟨K1 ⊔ K2, fd_sup f1 f2, fun h hh hK => ?_⟩
    rw [av, h1 h hh (Gal_sup_le_left hK), Units.val_one, map_one, one_mul]
    have := h2 h hh (Gal_sup_le_right hK)
    have := (cong_mk (u := χ h) (v := 1)).2 (by simpa [push] using this) 0 0
    simpa [c1v] using this

lemma P1 (A : CompleteNoetherianLocalAlgebra E) {T : Matrix (Fin n) (Fin n) A.R} (hT : ∀ i j, T i j ∈ maximalIdeal A.R) {ζ : A.R}
    (hζ : ζ - 1 ∈ maximalIdeal A.R) (hq : ζ ^ residueFieldCard₃ k' P = ζ) :
    ∃ ρ : Rep n A.R, IsLift E (loc k P) ρb (maximalIdeal A.R) ρ ∧ Rel F A T ζ ρ := by
  obtain ⟨χ, hχ, c1, c2⟩ := chi_ex F A (hT D.i0 D.i0) hζ hq
  obtain ⟨m1, m2, m3, m4⟩ := inducingCharacter_spec F A hχ
  obtain ⟨r, hr1, hr2⟩ := exists_induced_lift F A m1 m2 m3 m4 hT
  obtain ⟨W, hW, hWr⟩ := W_ex A hT
  set Y := (X0A F A)⁻¹ * W
  refine ⟨cj Y r, lift_iff.2 ⟨fun x hx y hy => by simp only [cj, hr2.1 x hx y hy]; group, fun N => ?_,
    fun g hg => ?_⟩, hT, χ, hχ, c1, c2, fun g hg => ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hr2.2.1 N
    refine ⟨U, hU, fun g hg hgH i j => ?_⟩
    have : Cong (maximalIdeal A.R ^ N) (r g) 1 := hU' g hg hgH
    have := (Cong.mul (Cong.mul (show Cong _ Y Y from fun _ _ => by simp) this)
      (show Cong _ Y⁻¹ Y⁻¹ from fun _ _ => by simp)) i j
    rw [mul_one, mul_inv_cancel] at this
    rw [Matrix.sub_apply]; exact this
  · simp only [cj, Y, map_mul, map_inv, map_residue_conjugatorLift, hWr, hr2.2.2 g hg]; group
  · rw [← hW, ← hr1 g hg, ← Units.val_mul, ← Units.val_mul]; congr 1
    simp only [cj, Y]; group
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ} {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

lemma map_ringInverse₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {x : A} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  have : f ↑u = ↑(Units.map f.toMonoidHom u) := rfl
  rw [Ring.inverse_unit, this, Ring.inverse_unit, ← MonoidHom.map_inv]; rfl

open Classical in
lemma inducedMatrix_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (a : G → A.R) {T : Matrix (Fin n) (Fin n) A.R}
    (hT : ∀ i j, T i j ∈ maximalIdeal A.R) (g : G) :
    (f : A.R →+* B.R).mapMatrix (inducedMatrix₂ F A a T g) = inducedMatrix₂ F B (fun x => f (a x)) (T.map f) g := by
  have hC : ∀ i, f (Cv F A T i) = Cv F B (T.map f) i := fun i => by
    simp only [Cv, map_mul, AlgHom.commutes, Matrix.map_apply]; split_ifs <;> simp
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, inducedMatrix₂]
  split_ifs
  · rw [map_mul, map_mul]
    erw [map_ringInverse₂ (f : A.R →+* B.R) (isUnit_Cv_of_mem_maximalIdeal F A hT j)]
    simp only [RingHom.coe_coe, hC]
  · exact map_zero _

open Classical in
lemma inducedMatrix_congr (A : CompleteNoetherianLocalAlgebra E) {a a' : G → A.R} (h : ∀ x ∈ loc k' P, a x = a' x) (T : Matrix (Fin n) (Fin n) A.R)
    (g : G) : inducedMatrix₂ F A a T g = inducedMatrix₂ F A a' T g := by
  ext i j; simp only [inducedMatrix₂]; split_ifs with c
  · rw [h _ c]
  · rfl

lemma mapMatrix_one_add_offDiag {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (T : Matrix (Fin n) (Fin n) A) :
    f.mapMatrix (1 + offT T) = 1 + offT (T.map f) := by
  classical
  ext i j; by_cases h : i = j
  · subst h; simp [offT]
  · simp [offT, h]

lemma rel_map {A B : CompleteNoetherianLocalAlgebra E} {T : Matrix (Fin n) (Fin n) A.R} {ζ : A.R} {ρ : Rep n A.R} (h : Rel F A T ζ ρ)
    (f : A.R →ₐ[OE E] B.R) : Rel F B (T.map f) (f ζ) (push (f : A.R →+* B.R) ρ) := by
  obtain ⟨hT, χ, hχ, c1, c2, c3⟩ := h
  refine ⟨fun i j => map_max f (hT i j), push (f : A.R →+* B.R) χ,
    lift_push hχ f fun r hr => map_max f hr, ?_, ?_, fun g hg => ?_⟩
  · have := congrArg f c1; simpa [c1v, push_val] using this
  · have := congrArg f c2; simpa [c1v, push_val] using this
  · have := congrArg (f : A.R →+* B.R).mapMatrix (c3 g hg)
    rw [map_mul, map_mul, mapMatrix_one_add_offDiag, inducedMatrix_map F f _ hT] at this
    have hX : map (f : A.R →+* B.R) (X0A F A) = X0A F B := by
      refine Units.ext ?_; ext i j; simp [X0A]
    have e1 : (f : A.R →+* B.R).mapMatrix (cj (X0A F A) ρ g).val = (cj (X0A F B) (push (f : A.R →+* B.R) ρ) g).val := by
      simp only [cj, push, ← hX, ← map_inv, ← map_mul]; rfl
    have e3 : inducedMatrix₂ F B (fun x => f (av F A χ x)) (T.map f) g =
        inducedMatrix₂ F B (av F B (push (f : A.R →+* B.R) χ)) (T.map f) g := by
      congr 1; funext x; simp [av, c1v, push_val]
    rw [e1, e3] at this; exact this

lemma character_eq_of_eq_at_generators (A : CompleteNoetherianLocalAlgebra E) {χ χ2 : Rep 1 A.R} (h1 : IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ)
    (h2 : IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ2) (e1 : c1v χ F.φ' = c1v χ2 F.φ')
    (e2 : c1v χ F.τ' = c1v χ2 F.τ') : ∀ g ∈ loc k' P, χ g = χ2 g :=
  ((tameGal l 1 E k' P D.K' D.fd).2 F.φ' F.τ' F.hφ F.hτ (fun _ => 1) 1 trivialCharacter_definedOver (fun _ _ => rfl) (by simp) A).1
    χ h1 |>.2.2.2 χ2 h2 (gl_one_ext₂ e1) (gl_one_ext₂ e2)

lemma P3 (A : CompleteNoetherianLocalAlgebra E) {T : Matrix (Fin n) (Fin n) A.R} {ζ : A.R} {ρ ρ2 : Rep n A.R} (h : Rel F A T ζ ρ)
    (h2 : Rel F A T ζ ρ2) : ∀ g ∈ loc k P, ρ g = ρ2 g := by
  obtain ⟨hT, χ, hχ, c1, c2, c3⟩ := h
  obtain ⟨-, χ2, hχ2, d1, d2, d3⟩ := h2
  have e := character_eq_of_eq_at_generators F A hχ hχ2 (c1.trans d1.symm) (c2.trans d2.symm)
  obtain ⟨W, hW, -⟩ := W_ex A hT
  intro g hg
  have q : (cj (X0A F A) ρ g).val * W.val = (cj (X0A F A) ρ2 g).val * W.val := by
    rw [hW, c3 g hg, d3 g hg, inducedMatrix_congr F A (a' := av F A χ2) (fun x hx => by simp only [av, c1v, e x hx]) T g]
  have q2 : cj (X0A F A) ρ g = cj (X0A F A) ρ2 g :=
    mul_right_cancel (b := W) (Units.ext (by rw [Units.val_mul, Units.val_mul, q]))
  simp only [cj] at q2
  exact mul_left_cancel (mul_right_cancel q2)

open Classical in
lemma inducedMatrix_apply_of_mem (A : CompleteNoetherianLocalAlgebra E) (a : G → A.R) {T : Matrix (Fin n) (Fin n) A.R}
    (hT : ∀ i j, T i j ∈ maximalIdeal A.R) {h : G} (hh : h ∈ loc k' P) (i j : Fin n) :
    inducedMatrix₂ F A a T h i j = if i = j then a ((D.gr i)⁻¹ * h * D.gr i) else 0 := by
  have m : ∀ i, (D.gr i)⁻¹ * h * D.gr i ∈ loc k' P := fun i => by
    have := D.nrm _ (inv_mem (D.gr_mem i)) _ hh; rwa [inv_inv] at this
  by_cases e : i = j
  · subst e
    simp only [inducedMatrix₂, if_pos (m i), if_true]
    rw [mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_Cv_of_mem_maximalIdeal F A hT i), one_mul]
  · simp only [inducedMatrix₂, if_neg e]
    rw [if_neg fun c => e (cos_inj D (by
      have := mul_mem (inv_mem (m i)) c
      rwa [show ((D.gr i)⁻¹ * h * D.gr i)⁻¹ * ((D.gr i)⁻¹ * h * D.gr j) = (D.gr i)⁻¹ * D.gr j by group] at this))]

include F in
lemma psi_gr {h : G} (hh : h ∈ loc k' P) (a : Fin n) : ψ D.i0 ((D.gr a)⁻¹ * h * D.gr a) = ψ a h := by
  have m : (D.gr a)⁻¹ * h * D.gr a ∈ loc k' P := by
    have := D.nrm _ (inv_mem (D.gr_mem a)) _ hh; rwa [inv_inv] at this
  have := residual_entry_eq_induced F h (D.sub hh) a a
  rw [D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply_eq, if_pos m] at this
  have c0 : rs E (F.ct a : OE E) ≠ 0 := by rw [F.ctr]; exact D.gr_ne a
  refine Units.ext ?_
  rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ c0, one_mul]
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ} {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

lemma isUnit_of_residue_ne_zero₃ (A : CompleteNoetherianLocalAlgebra E) {x : A.R} (h : rr A x ≠ 0) : IsUnit x := by
  by_contra c
  exact h (RingHom.mem_ker.1 ((ker_residueMap A).symm ▸ (show x ∈ maximalIdeal A.R from c)))

open Classical in
lemma P4 (A : CompleteNoetherianLocalAlgebra E) {T T' : Matrix (Fin n) (Fin n) A.R} {ζ ζ' : A.R} {ρ : Rep n A.R} (h : Rel F A T ζ ρ)
    (h' : Rel F A T' ζ' ρ) : T = T' ∧ ζ = ζ' := by
  obtain ⟨hT, χ, hχ, c1, c2, c3⟩ := h
  obtain ⟨hT', χ', hχ', d1, d2, d3⟩ := h'
  obtain ⟨W, hW, -⟩ := W_ex A hT
  obtain ⟨W', hW', -⟩ := W_ex A hT'
  obtain ⟨-, -, r1, -⟩ := inducingCharacter_spec F A hχ
  obtain ⟨-, -, r1', -⟩ := inducingCharacter_spec F A hχ'
  have u1 : W⁻¹.val * W.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have u2 : W.val * W⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have MZ : ∀ g ∈ loc k P, inducedMatrix₂ F A (av F A χ) T g * (W⁻¹.val * W'.val) =
      (W⁻¹.val * W'.val) * inducedMatrix₂ F A (av F A χ') T' g := fun g hg => by
    have e1 := c3 g hg
    have e2 := d3 g hg
    rw [← hW] at e1; rw [← hW'] at e2
    have key : W.val * (inducedMatrix₂ F A (av F A χ) T g * (W⁻¹.val * W'.val)) =
        W.val * ((W⁻¹.val * W'.val) * inducedMatrix₂ F A (av F A χ') T' g) := by
      rw [← Matrix.mul_assoc, ← e1, Matrix.mul_assoc, ← Matrix.mul_assoc W.val, u2, Matrix.one_mul, e2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, u2, Matrix.one_mul]
    have := congrArg (W⁻¹.val * ·) key
    simp only [← Matrix.mul_assoc, u1, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have Zoff : ∀ a b, a ≠ b → (W⁻¹.val * W'.val) a b = 0 := fun a b hab => by
    obtain ⟨σ, hσ, ne⟩ := D.dist a b hab
    have hs := mem_loc_of_mem_inertia hσ
    have m : ∀ c, (D.gr c)⁻¹ * σ * D.gr c ∈ loc k' P := fun c => by
      have := D.nrm _ (inv_mem (D.gr_mem c)) _ hs; rwa [inv_inv] at this
    have := congrFun₂ (MZ σ (D.sub hs)) a b
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => by
        rw [inducedMatrix_apply_of_mem F A _ hT hs, if_neg (Ne.symm hc), zero_mul]) (by simp),
      Finset.sum_eq_single b (fun c _ hc => by rw [inducedMatrix_apply_of_mem F A _ hT' hs, if_neg hc, mul_zero]) (by simp),
      inducedMatrix_apply_of_mem F A _ hT hs, inducedMatrix_apply_of_mem F A _ hT' hs, if_pos rfl, if_pos rfl] at this
    have u : IsUnit (av F A χ ((D.gr a)⁻¹ * σ * D.gr a) - av F A χ' ((D.gr b)⁻¹ * σ * D.gr b)) := by
      refine isUnit_of_residue_ne_zero₃ A ?_
      rw [map_sub, r1 _ (m a), r1' _ (m b), psi_gr F hs, psi_gr F hs, sub_ne_zero]
      exact fun e => ne (Units.ext e)
    have h0 : (av F A χ ((D.gr a)⁻¹ * σ * D.gr a) - av F A χ' ((D.gr b)⁻¹ * σ * D.gr b)) *
        (W⁻¹.val * W'.val) a b = 0 := by rw [sub_mul, this]; ring
    exact (u.mul_right_eq_zero).1 h0
  have WW : W'.val = W.val * (W⁻¹.val * W'.val) := by rw [← Matrix.mul_assoc, u2, Matrix.one_mul]
  have Zd : ∀ b, (W⁻¹.val * W'.val) b b = 1 := fun b => by
    have := congrFun₂ WW b b
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun c _ hc => by rw [Zoff c b hc, mul_zero]) (by simp)] at this
    have w1 : W.val b b = 1 := by rw [hW]; simp [offT]
    have w2 : W'.val b b = 1 := by rw [hW']; simp [offT]
    rw [w1, w2, one_mul] at this; exact this.symm
  have Z1 : W⁻¹.val * W'.val = 1 := by
    ext a b; by_cases h : a = b
    · subst h; rw [Zd, Matrix.one_apply_eq]
    · rw [Zoff a b h, Matrix.one_apply_ne h]
  have eW : W'.val = W.val := by rw [WW, Z1, Matrix.mul_one]
  have eM : ∀ g ∈ loc k P, inducedMatrix₂ F A (av F A χ) T g = inducedMatrix₂ F A (av F A χ') T' g := fun g hg => by
    have := MZ g hg; rwa [Z1, Matrix.mul_one, Matrix.one_mul] at this
  have eA : ∀ h ∈ loc k' P, c1v χ h = c1v χ' h := fun h hh => by
    have := congrFun₂ (eM h (D.sub hh)) D.i0 D.i0
    rw [inducedMatrix_apply_of_mem F A _ hT hh, inducedMatrix_apply_of_mem F A _ hT' hh, if_pos rfl, if_pos rfl, D.gr0] at this
    simp only [inv_one, one_mul, mul_one, av] at this
    exact (((F.T0 h).isUnit.map (algebraMap (OE E) A.R)).mul_right_inj).1 this
  have hφ := frob_loc D.fd' D.K.2.1 F.hφ
  have hτ := mem_loc_of_mem_inertia F.hτ.1
  have eC : ∀ i, Cv F A T i = Cv F A T' i := fun i => by
    have := congrFun₂ (eM (D.gr i) (D.gr_mem i)) i D.i0
    simp only [inducedMatrix₂, D.gr0, mul_one, inv_mul_cancel, one_mem, if_true] at this
    have c0 : ∀ T : Matrix (Fin n) (Fin n) A.R, Cv F A T D.i0 = 1 := fun T => by simp [Cv, F.ct0]
    have a1 : ∀ χ : Rep 1 A.R, IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ → av F A χ 1 = 1 :=
      fun χ hχ => (inducingCharacter_spec F A hχ).2.1
    rwa [c0, c0, a1 χ hχ, a1 χ' hχ', Ring.inverse_one, mul_one, mul_one, mul_one, mul_one] at this
  refine ⟨?_, by rw [← c2, ← d2, eA _ hτ]⟩
  ext i j
  by_cases e : i = j
  · subst e
    by_cases e0 : i = D.i0
    · subst e0
      have := c1.symm.trans ((eA _ hφ).trans d1)
      exact add_left_cancel this
    · have := eC i
      simp only [Cv, if_neg e0] at this
      exact add_left_cancel (((F.ct i).isUnit.map (algebraMap (OE E) A.R)).mul_right_inj.1 this)
  · have := congrFun₂ eW i j
    rw [hW, hW'] at this
    simpa [offT, e] using this.symm
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ} {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

include F in
lemma col_zero (A : CompleteNoetherianLocalAlgebra E) {M : Rep n A.R} (hM : IsHom (loc k P) M)
    (hr : ∀ g ∈ loc k P, map (rr A) (M g) = cj X ρb g)
    (hd : ∀ h ∈ loc k' P, ∀ a b, a ≠ b → (M h).val a b = 0) (j m : Fin n) (hmj : m ≠ j) :
    (M (D.gr j)).val m D.i0 = 0 := by
  obtain ⟨σ, hσ, ne⟩ := D.dist m j hmj
  have hs := mem_loc_of_mem_inertia hσ
  have hh : (D.gr j)⁻¹ * σ * D.gr j ∈ loc k' P := by
    have := D.nrm _ (inv_mem (D.gr_mem j)) _ hs; rwa [inv_inv] at this
  have e : M (D.gr j) * M ((D.gr j)⁻¹ * σ * D.gr j) = M σ * M (D.gr j) := by
    rw [← hM _ (D.gr_mem j) _ (D.sub hh), ← hM _ (D.sub hs) _ (D.gr_mem j)]; congr 1; group
  have := congrArg (fun u : GL (Fin n) A.R => u.val m D.i0) e
  simp only [Units.val_mul, Matrix.mul_apply] at this
  rw [Finset.sum_eq_single D.i0 (fun c _ hc => by rw [hd _ hh c D.i0 hc, mul_zero]) (by simp),
    Finset.sum_eq_single m (fun c _ hc => by rw [hd _ hs m c (Ne.symm hc), zero_mul]) (by simp)] at this
  have u : IsUnit ((M ((D.gr j)⁻¹ * σ * D.gr j)).val D.i0 D.i0 - (M σ).val m m) := by
    refine isUnit_of_residue_ne_zero₃ A ?_
    rw [map_sub, rr_entry_of_map_eq (hr _ (D.sub hh)), rr_entry_of_map_eq (hr _ (D.sub hs)), D.conjEqDiagonal _ hh, D.conjEqDiagonal _ hs, diagonalRep_val, diagonalRep_val,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, psi_gr F hs, sub_ne_zero]
    exact fun e => ne (Units.ext e.symm)
  have h0 : ((M ((D.gr j)⁻¹ * σ * D.gr j)).val D.i0 D.i0 - (M σ).val m m) * (M (D.gr j)).val m D.i0 = 0 := by
    rw [sub_mul, mul_comm, this]; ring
  exact (u.mul_right_eq_zero).1 h0

lemma rep_continuous_conj {A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {r : Rep n A.R} (h : Cont H (maximalIdeal A.R) r) (Y : GL (Fin n) A.R) :
    Cont H (maximalIdeal A.R) (cj Y r) := fun N => by
  obtain ⟨U, hU, hU'⟩ := h N
  refine ⟨U, hU, fun g hg hgH i j => ?_⟩
  have : Cong (maximalIdeal A.R ^ N) (r g) 1 := hU' g hg hgH
  have := (Cong.mul (Cong.mul (show Cong _ Y Y from fun _ _ => by simp) this)
    (show Cong _ Y⁻¹ Y⁻¹ from fun _ _ => by simp)) i j
  rw [mul_one, mul_inv_cancel] at this
  rw [Matrix.sub_apply]; exact this

open Classical in
lemma chi_of (A : CompleteNoetherianLocalAlgebra E) {M : Rep n A.R} (hM : IsHom (loc k P) M) (hc : Cont (loc k P) (maximalIdeal A.R) M)
    (hr : ∀ g ∈ loc k P, map (rr A) (M g) = cj X ρb g)
    (hd : ∀ h ∈ loc k' P, ∀ a b, a ≠ b → (M h).val a b = 0) :
    ∃ χ : Rep 1 A.R, IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ ∧
      ∀ h ∈ loc k' P, av F A χ h = (M h).val D.i0 D.i0 := by
  have ua : ∀ h ∈ loc k' P, IsUnit ((M h).val D.i0 D.i0) := fun h hh => isUnit_of_residue_ne_zero₃ A (by
    rw [rr_entry_of_map_eq (hr h (D.sub hh)), D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply_eq]; exact Units.ne_zero _)
  let ug : G → A.Rˣ := fun g => if hg : g ∈ loc k' P then
    (ua g hg).unit * (Units.map (algebraMap (OE E) A.R).toMonoidHom (F.T0 g))⁻¹ else 1
  let χ : Rep 1 A.R := fun g => Units.map (Matrix.scalar (Fin 1) : A.R →+* Matrix (Fin 1) (Fin 1) A.R).toMonoidHom (ug g)
  have hv : ∀ g, c1v χ g = (ug g : A.R) := fun g => by
    show (Matrix.scalar (Fin 1) ((ug g : A.R))) 0 0 = _; simp
  have cχ : ∀ h ∈ loc k' P, c1v χ h * algebraMap (OE E) A.R (F.T0 h) = (M h).val D.i0 D.i0 := fun h hh => by
    rw [hv]; simp only [ug, dif_pos hh, Units.val_mul, IsUnit.unit_spec]
    rw [mul_assoc, show (((Units.map (algebraMap (OE E) A.R).toMonoidHom (F.T0 h))⁻¹ : A.Rˣ) : A.R) *
      algebraMap (OE E) A.R (F.T0 h : OE E) = 1 from Units.inv_mul _, mul_one]
  have mul00 : ∀ x ∈ loc k' P, ∀ y ∈ loc k' P, (M (x * y)).val D.i0 D.i0 = (M x).val D.i0 D.i0 * (M y).val D.i0 D.i0 :=
    fun x hx y hy => by
      rw [hM x (D.sub hx) y (D.sub hy), Units.val_mul, Matrix.mul_apply,
        Finset.sum_eq_single D.i0 (fun c _ hc => by rw [hd x hx _ _ (Ne.symm hc), zero_mul]) (by simp)]
  have ugm : ∀ x ∈ loc k' P, ∀ y ∈ loc k' P, ug (x * y) = ug x * ug y := fun x hx y hy => by
    refine Units.ext ?_
    simp only [ug, dif_pos (mul_mem hx hy), dif_pos hx, dif_pos hy, Units.val_mul, IsUnit.unit_spec,
      mul00 x hx y hy, F.T0h x hx y hy, map_mul, mul_inv, Units.val_mul]
    ring
  refine ⟨χ, lift_iff.2 ⟨fun x hx y hy => by simp only [χ, ugm x hx y hy, map_mul], continuous_iff_smooth_mod_pow.2 fun N => ?_,
    fun h hh => gl_one_ext₂ ?_⟩, fun h hh => by rw [av, mul_comm, cχ h hh]⟩
  · obtain ⟨K1, f1, h1⟩ := F.T0s
    obtain ⟨K2, f2, h2⟩ := continuous_iff_smooth_mod_pow.1 hc N
    refine ⟨K1 ⊔ K2, fd_sup f1 f2, fun g hg hK => ?_⟩
    have c2 : Cong (maximalIdeal A.R ^ N) (M g) 1 := cong_mk.2 (by simpa [push] using h2 g (D.sub hg) (Gal_sup_le_right hK))
    have u1 : (ug g : A.R) - 1 ∈ maximalIdeal A.R ^ N := by
      simp only [ug, dif_pos hg, Units.val_mul, IsUnit.unit_spec, h1 g hg (Gal_sup_le_left hK), map_one, inv_one,
        Units.val_one, mul_one]
      simpa using c2 D.i0 D.i0
    have : Cong (maximalIdeal A.R ^ N) (χ g) 1 := fun i j => by
      fin_cases i; fin_cases j; simpa [χ] using u1
    simpa [push] using cong_mk.1 this
  · show rr A (c1v χ h) = 1
    have e1 := congrArg (rr A) (cχ h hh)
    rw [map_mul, residueMap_algebraMap₃, F.T0r h hh, rr_entry_of_map_eq (hr h (D.sub hh)), D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply_eq] at e1
    exact mul_right_cancel₀ (Units.ne_zero _) (e1.trans (one_mul _).symm)

lemma pow_apply_fin_one₄ {B : Type} [CommRing B] (M : Matrix (Fin 1) (Fin 1) B) (q : ℕ) : (M ^ q) 0 0 = M 0 0 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

lemma chi_rel (A : CompleteNoetherianLocalAlgebra E) {χ : Rep 1 A.R} (hχ : IsLift E (loc k' P) (fun _ => 1) (maximalIdeal A.R) χ) :
    c1v χ F.τ' ^ residueFieldCard₃ k' P = c1v χ F.τ' ∧ c1v χ F.τ' - 1 ∈ maximalIdeal A.R := by
  obtain ⟨r1, -, r3, -⟩ := ((tameGal l 1 E k' P D.K' D.fd).2 F.φ' F.τ' F.hφ F.hτ (fun _ => 1) 1 trivialCharacter_definedOver
    (fun _ _ => rfl) (by simp) A).1 χ hχ
  refine ⟨?_, by have := r3 0 0; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this⟩
  have := congrFun₂ r1 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, pow_apply_fin_one₄] at this
  have u : IsUnit ((χ F.φ').val 0 0) := by
    have e := congrFun₂ (χ F.φ').val_inv 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at e
    exact IsUnit.of_mul_eq_one _ e
  exact (u.mul_left_cancel (this.trans (mul_comm _ _))).symm
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ} {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

open Classical in
lemma P2 (A : CompleteNoetherianLocalAlgebra E) {ρ : Rep n A.R} (hρ : IsLift E (loc k P) ρb (maximalIdeal A.R) ρ) :
    ∃ (T : Matrix (Fin n) (Fin n) A.R) (ζ : A.R), Rel F A T ζ ρ ∧ ζ - 1 ∈ maximalIdeal A.R ∧
      ζ ^ residueFieldCard₃ k' P = ζ := by
  have hr := lift_conj_of_isLift F hρ
  obtain ⟨W, hW1, hWd, hWo⟩ := exists_diagonalizing_congr_one D A hr
  set r := cj (X0A F A) ρ
  let M : Rep n A.R := cj W⁻¹ r
  have eM : ∀ g, (M g).val = W⁻¹.val * (r g).val * W.val := fun g => by
    simp only [M, cj, inv_inv, Units.val_mul]
  have hM : IsHom (loc k P) M := fun x hx y hy => by simp only [M, cj, hr.1 x hx y hy]; group
  have hc := rep_continuous_conj hr.2.1 W⁻¹
  have mW : map (rr A) W = 1 := by rw [← map_one (map (rr A))]; exact congr_iff_map_residue_eq.1 hW1
  have hMr : ∀ g ∈ loc k P, map (rr A) (M g) = cj X ρb g := fun g hg => by
    simp only [M, cj, map_mul, map_inv, mW, hr.2.2 g hg, inv_one, one_mul, mul_one, inv_inv]
  have hd : ∀ h ∈ loc k' P, ∀ a b, a ≠ b → (M h).val a b = 0 := fun h hh a b hab => by
    have := hWo h hh a b hab
    have e : M h = W⁻¹ * r h * W := by simp only [M, cj, inv_inv]
    rw [e]; exact this
  obtain ⟨χ, hχ, hav⟩ := chi_of F A hM hc hMr hd
  have uC : ∀ j, IsUnit ((M (D.gr j)).val j D.i0) := fun j => isUnit_of_residue_ne_zero₃ A (by
    rw [rr_entry_of_map_eq (hMr _ (D.gr_mem j))]; exact D.gr_ne j)
  have ua : ∀ h ∈ loc k' P, IsUnit ((M h).val D.i0 D.i0) := fun h hh => isUnit_of_residue_ne_zero₃ A (by
    rw [rr_entry_of_map_eq (hMr h (D.sub hh)), D.conjEqDiagonal _ hh, diagonalRep_val, Matrix.diagonal_apply_eq]; exact Units.ne_zero _)
  let Cu : Fin n → A.Rˣ := fun j => (uC j).unit
  let χu : G → A.Rˣ := fun h => if hh : h ∈ loc k' P then (ua h hh).unit else 1
  let T : Matrix (Fin n) (Fin n) A.R := Matrix.of fun i j => if i = j then
    (if i = D.i0 then c1v χ F.φ' - 1 else (M (D.gr i)).val i D.i0 * algebraMap (OE E) A.R
      ((F.ct i)⁻¹ : (OE E)ˣ) - 1) else W.val i j
  obtain ⟨z1, z2⟩ := chi_rel F A hχ
  have hφ := frob_loc D.fd' D.K.2.1 F.hφ
  have rc : rr A (c1v χ F.φ') = 1 := by
    have := rr_entry_of_map_eq ((lift_iff.1 hχ).2.2 _ hφ) 0 0; simpa [c1v] using this
  have Td0 : T D.i0 D.i0 = c1v χ F.φ' - 1 := by simp [T]
  have Tdi : ∀ i, i ≠ D.i0 → T i i = (M (D.gr i)).val i D.i0 * algebraMap (OE E) A.R
      ((F.ct i)⁻¹ : (OE E)ˣ) - 1 := fun i h => by simp [T, h]
  have To : ∀ i j, i ≠ j → T i j = W.val i j := fun i j h => by simp [T, h]
  have ctu : ∀ i, rr A (algebraMap (OE E) A.R (F.ct i : OE E)) * rr A (algebraMap (OE E) A.R
      ((F.ct i)⁻¹ : (OE E)ˣ)) = 1 := fun i => by
    rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  have hT : ∀ i j, T i j ∈ maximalIdeal A.R := fun i j => by
    rw [← ker_residueMap, RingHom.mem_ker]
    by_cases e : i = j
    · subst e
      by_cases e0 : i = D.i0
      · subst e0; rw [Td0, map_sub, rc, map_one, sub_self]
      · rw [Tdi i e0, map_sub, map_mul, rr_entry_of_map_eq (hMr _ (D.gr_mem i)), ← F.ctr, ← residueMap_algebraMap₃ A, ctu, map_one, sub_self]
    · have := hW1 i j
      rw [Units.val_one, Matrix.one_apply_ne e, sub_zero] at this
      rw [To i j e]; exact RingHom.mem_ker.1 ((ker_residueMap A).symm ▸ this)
  have eW : W.val = 1 + offT T := by
    ext i j; by_cases e : i = j
    · subst e; simp [offT, hWd]
    · simp [offT, e, To i j e]
  have CvC : ∀ i, Cv F A T i = (Cu i : A.R) := fun i => by
    by_cases e0 : i = D.i0
    · subst e0
      simp only [Cv, F.ct0, Units.val_one, map_one, one_mul, Cu, IsUnit.unit_spec, D.gr0,
        AutomorphyLiftingStatement.IsHom.one hM, Matrix.one_apply_eq, if_true]
    · simp only [Cv, if_neg e0, Tdi i e0, Cu, IsUnit.unit_spec, add_sub_cancel]
      rw [mul_comm, mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, mul_one]
  have ind := induced D M hM χu Cu (fun h hh m => by
      by_cases e : m = D.i0
      · subst e; simp [χu, dif_pos hh]
      · rw [if_neg e, hd h hh m D.i0 e])
    (fun j m => by
      by_cases e : m = j
      · subst e; simp [Cu]
      · rw [if_neg e, col_zero F A hM hMr hd j m e])
  refine ⟨T, c1v χ F.τ', ⟨hT, χ, hχ, by rw [Td0]; ring, rfl, fun g hg => ?_⟩, z2, z1⟩
  rw [← eW]
  have e1 : (cj (X0A F A) ρ g).val * W.val = W.val * (M g).val := by
    rw [eM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul W, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  rw [e1]; congr 1
  ext i j
  rw [ind g hg i j]; simp only [inducedMatrix₂]
  split_ifs with c
  · rw [CvC, CvC, hav _ c, Ring.inverse_unit]; simp [χu, dif_pos c]
  · rfl
end TameTaylorWilesSystems.TameRingComponents
end
