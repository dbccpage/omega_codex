import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.IteratedOperators

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing R] [Module R V]

def supportedInIcc (M : ℕ) (r : ℕ → R) : Prop := ∀ n, (n = 0 ∨ M < n) → r n = 0

theorem exists_uniform_shift_of_supportedInIcc (U : ℕ → Submodule k V) (hU : Antitone U)
    (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j)
    (M : ℕ) (r : ℕ → R) (hr : supportedInIcc M r) :
    ∃ m : ℕ, ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j := by
  choose mm hmm using hR
  refine ⟨∑ n ∈ Finset.range (M + 1), mm (r n), fun n j v hv => ?_⟩
  by_cases hn : n = 0 ∨ M < n
  · rw [hr n hn, zero_smul]; exact zero_mem _
  · have hle : mm (r n) ≤ ∑ n ∈ Finset.range (M + 1), mm (r n) :=
      Finset.single_le_sum (f := fun n => mm (r n)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    exact hmm (r n) j v (hU (by omega) hv)

theorem smulPowLinearMap_mem (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (M : ℕ) (r : ℕ → R)
    (hr : supportedInIcc M r) (m : ℕ) (hm : ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j)
    (n j j' : ℕ) (hj : j' + m ≤ 2 * j) (v : V) (hv : v ∈ U j) : smulPowLinearMap hc Φ r n v ∈ U j' := by
  rw [smulPowLinearMap_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hr 0 (Or.inl rfl), zero_smul]; exact zero_mem _
  · exact hm n j' _ (hU hj (iter_mem2 U hU Q Φ hΦ hQ n j hn v hv))

theorem le_comap_smulPowLinearMap (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (M : ℕ) (r : ℕ → R)
    (hr : supportedInIcc M r) (m : ℕ) (hm : ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j)
    (n j : ℕ) (hj : m ≤ j) : U j ≤ (U j).comap (smulPowLinearMap hc Φ r n) :=
  fun v hv => smulPowLinearMap_mem U hU Q Φ hΦ hQ hc M r hr m hm n j j (by omega) v hv

theorem smulPowQuotientMap_mk (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (M : ℕ) (r : ℕ → R)
    (hr : supportedInIcc M r) (m : ℕ) (hm : ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j)
    (n j : ℕ) (hj : m ≤ j) (v : V) :
    smulPowQuotientMap U hc Φ r j n (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (r n • (⇑Φ)^[n] v) :=
  smulPowQuotientMap_mk₂ U hc Φ r j n (le_comap_smulPowLinearMap U hU Q Φ hΦ hQ hc M r hr m hm n j hj) v

theorem truncatedDeterminant_congr {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (M : ℕ) (B B' : ℕ → Module.End k E) (h : ∀ n, 1 ≤ n → n ≤ M → B n = B' n) :
    truncatedDeterminant k E M B = truncatedDeterminant k E M B' := by
  have e : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B i)).map C =
      ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B' i)).map C :=
    Finset.sum_congr rfl fun n hn => by
      rw [h n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2]
  simp only [truncatedDeterminant, e]

theorem truncatedDeterminant_smulPowQuotientMap_eq (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (hLev : TruncatedDetQuotientLevel)
    (M : ℕ) (r : ℕ → R)
    (hr : supportedInIcc M r) (m : ℕ) (hm : ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j)
    (j : ℕ) (hj : m + 1 ≤ j) :
    truncatedDeterminant k (V ⧸ U j) M (smulPowQuotientMap U hc Φ r j) =
      truncatedDeterminant k (V ⧸ U (m + 1)) M (smulPowQuotientMap U hc Φ r (m + 1)) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih]
    refine hLev k V (U j) (U (j + 1)) (hU (Nat.le_succ j)) M (fun i => ⇑(smulPowLinearMap hc Φ r i))
      (smulPowQuotientMap U hc Φ r j) (smulPowQuotientMap U hc Φ r (j + 1)) ?_ ?_ ?_
    · intro i _ _ v hv
      exact smulPowLinearMap_mem U hU Q Φ hΦ hQ hc M r hr m hm i j (j + 1) (by omega) v hv
    · intro i v
      rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r hr m hm i j (by omega), smulPowLinearMap_apply]
    · intro i v
      rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r hr m hm i (j + 1) (by omega), smulPowLinearMap_apply]


def eventualTruncDet (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (Φ : V →ₗ[k] V) (M : ℕ)
    (r : ℕ → R) (P : k[X]) : Prop :=
  ∃ j0 : ℕ, ∀ j, j0 ≤ j → truncatedDeterminant k (V ⧸ U j) M (smulPowQuotientMap U hc Φ r j) = P

theorem exists_eventualTruncDet (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (hLev : TruncatedDetQuotientLevel)
    (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j)
    (M : ℕ) (r : ℕ → R) (hr : supportedInIcc M r) : ∃ P, eventualTruncDet U hc Φ M r P := by
  obtain ⟨m, hm⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M r hr
  exact ⟨_, m + 1, truncatedDeterminant_smulPowQuotientMap_eq U hU Q Φ hΦ hQ hc hLev M r hr m hm⟩

theorem eventualTruncDet_unique (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (Φ : V →ₗ[k] V) (M : ℕ)
    (r : ℕ → R) (P P' : k[X]) (h : eventualTruncDet U hc Φ M r P) (h' : eventualTruncDet U hc Φ M r P') :
    P = P' := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨j1, hj1⟩ := h'
  rw [← hj0 (max j0 j1) (le_max_left _ _), hj1 (max j0 j1) (le_max_right _ _)]

def truncTwistedMul (σ : R →+* R) (M : ℕ) (r r' : ℕ → R) : ℕ → R := fun n =>
  if 1 ≤ n ∧ n ≤ M then r n + r' n + ∑ a ∈ Finset.Ioo 0 n, r a * (⇑σ)^[a] (r' (n - a)) else 0

theorem supportedInIcc_truncTwistedMul (σ : R →+* R) (M : ℕ) (r r' : ℕ → R) :
    supportedInIcc M (truncTwistedMul σ M r r') := by
  intro n hn
  rw [truncTwistedMul, if_neg (by omega)]

theorem smulPowQuotientMap_truncTwistedMul (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (σ : R →+* R)
    (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) (M : ℕ) (r r' : ℕ → R)
    (hr : supportedInIcc M r) (hr' : supportedInIcc M r') (m : ℕ)
    (hm : ∀ n j, ∀ v ∈ U (j + m), r n • v ∈ U j) (hm' : ∀ n j, ∀ v ∈ U (j + m), r' n • v ∈ U j)
    (hm'' : ∀ n j, ∀ v ∈ U (j + m), truncTwistedMul σ M r r' n • v ∈ U j)
    (j : ℕ) (hj : m ≤ j) (n : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    smulPowQuotientMap U hc Φ (truncTwistedMul σ M r r') j n =
      operatorSeriesConvolution (smulPowQuotientMap U hc Φ r j) (smulPowQuotientMap U hc Φ r' j) n := by
  apply Submodule.linearMap_qext
  ext v
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, operatorSeriesConvolution, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply]
  have hs : ∀ a ∈ Finset.Ioo 0 n, smulPowQuotientMap U hc Φ r j a
      (smulPowQuotientMap U hc Φ r' j (n - a) (Submodule.Quotient.mk v)) =
      (U j).mkQ ((r a * (⇑σ)^[a] (r' (n - a))) • (⇑Φ)^[n] v) := by
    intro a ha
    have ha' := Finset.mem_Ioo.1 ha
    rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r' hr' m hm' _ j hj,
      smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r hr m hm _ j hj, iterate_smul_of_semilinear₂ Φ σ hσ,
      ← Function.iterate_add_apply, show a + (n - a) = n by omega, mul_smul, Submodule.mkQ_apply]
  rw [Finset.sum_congr rfl hs, ← map_sum, smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r hr m hm _ j hj,
    smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r' hr' m hm' _ j hj,
    smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M _ (supportedInIcc_truncTwistedMul σ M r r') m hm'' _ j hj,
    truncTwistedMul, if_pos ⟨hn1, hnM⟩, add_smul, add_smul, Finset.sum_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]

theorem eventualTruncDet_truncTwistedMul (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (σ : R →+* R)
    (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) (hMul : TruncatedDetMul)
    (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j)
    (M : ℕ) (r r' : ℕ → R) (hr : supportedInIcc M r) (hr' : supportedInIcc M r') (P P' : k[X])
    (h : eventualTruncDet U hc Φ M r P) (h' : eventualTruncDet U hc Φ M r' P') :
    eventualTruncDet U hc Φ M (truncTwistedMul σ M r r')
      (PowerSeries.trunc (M + 1) ((P * P' : k[X]) : PowerSeries k)) := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨j1, hj1⟩ := h'
  obtain ⟨m1, hm1⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M r hr
  obtain ⟨m2, hm2⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M r' hr'
  obtain ⟨m3, hm3⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M _ (supportedInIcc_truncTwistedMul σ M r r')
  have lift : ∀ (s : ℕ → R) (a : ℕ), (∀ n j, ∀ v ∈ U (j + a), s n • v ∈ U j) →
      ∀ b, a ≤ b → ∀ n j, ∀ v ∈ U (j + b), s n • v ∈ U j :=
    fun s a ha b hab n j v hv => ha n j v (hU (by omega) hv)
  refine ⟨max (max j0 j1) (m1 + m2 + m3), fun j hj => ?_⟩
  have e1 := lift r m1 hm1 (m1 + m2 + m3) (by omega)
  have e2 := lift r' m2 hm2 (m1 + m2 + m3) (by omega)
  have e3 := lift _ m3 hm3 (m1 + m2 + m3) (by omega)
  rw [truncatedDeterminant_congr M _ (operatorSeriesConvolution (smulPowQuotientMap U hc Φ r j) (smulPowQuotientMap U hc Φ r' j))
      (fun n hn1 hnM => smulPowQuotientMap_truncTwistedMul U hU Q Φ hΦ hQ hc σ hσ M r r' hr hr' _ e1 e2 e3 j
        (by omega) n hn1 hnM),
    hMul, hj0 j (by omega), hj1 j (by omega)]

theorem smulLinearMap_apply (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (r : R)
    (v : V) : smulLinearMap hc r v = r • v := rfl

def singleCoeffSeq (i : ℕ) (b : R) : ℕ → R := fun n => if n = i then b else 0

theorem supportedInIcc_singleCoeffSeq (M i : ℕ) (hi1 : 1 ≤ i) (hiM : i ≤ M) (b : R) :
    supportedInIcc M (singleCoeffSeq i b) := by
  intro n hn
  rw [singleCoeffSeq, if_neg (by omega)]

theorem eventualTruncDet_singleCoeffSeq_sylvester (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (σ : R →+* R)
    (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) (hSyl : TruncatedDetSylvester)
    (hLev : TruncatedDetQuotientLevel) (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j)
    (M i : ℕ) (hi1 : 1 ≤ i) (hiM : i ≤ M) (a y : R) (P : k[X])
    (h : eventualTruncDet U hc Φ M (singleCoeffSeq i (y * a)) P) :
    eventualTruncDet U hc Φ M (singleCoeffSeq i (a * (⇑σ)^[i] y)) P := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨my, hmy⟩ := hR y
  obtain ⟨ma, hma⟩ := hR a
  have n1 := supportedInIcc_singleCoeffSeq M i hi1 hiM (y * a)
  have n2 := supportedInIcc_singleCoeffSeq M i hi1 hiM (a * (⇑σ)^[i] y)
  obtain ⟨m1, hm1⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M _ n1
  obtain ⟨m2, hm2⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M _ n2
  refine ⟨j0 + my + ma + m1 + m2 + 1, fun j hj => ?_⟩
  have hX : U j ≤ (U (j + my)).comap ((smulLinearMap hc a).comp (Φ ^ i)) := by
    intro v hv
    rw [Submodule.mem_comap, LinearMap.comp_apply, smulLinearMap_apply, Module.End.pow_apply]
    exact hma (j + my) _ (hU (by omega) (iter_mem2 U hU Q Φ hΦ hQ i j hi1 v hv))
  have hY : U (j + my) ≤ (U j).comap (smulLinearMap hc y) := fun v hv => hmy j v hv
  let X := (U j).mapQ (U (j + my)) ((smulLinearMap hc a).comp (Φ ^ i)) hX
  let Y := (U (j + my)).mapQ (U j) (smulLinearMap hc y) hY
  have hS := hSyl k (V ⧸ U j) (V ⧸ U (j + my)) M i X Y
  have e1 : truncatedDeterminant k (V ⧸ U j) M (smulPowQuotientMap U hc Φ (singleCoeffSeq i (y * a)) j) =
      truncatedDeterminant k (V ⧸ U j) M (fun n => if n = i then Y ∘ₗ X else 0) := by
    refine truncatedDeterminant_congr M _ _ fun n _ _ => ?_
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M _ n1 m1 hm1 n j (by omega), singleCoeffSeq]
    by_cases hn : n = i
    · subst hn
      simp only [if_true, X, Y, LinearMap.comp_apply, Submodule.mapQ_apply, smulLinearMap_apply,
        Module.End.pow_apply, mul_smul]
    · simp only [if_neg hn, zero_smul, Submodule.Quotient.mk_zero, LinearMap.zero_apply]
  have e2 : truncatedDeterminant k (V ⧸ U (j + my)) M
        (smulPowQuotientMap U hc Φ (singleCoeffSeq i (a * (⇑σ)^[i] y)) (j + my)) =
      truncatedDeterminant k (V ⧸ U (j + my)) M (fun n => if n = i then X ∘ₗ Y else 0) := by
    refine truncatedDeterminant_congr M _ _ fun n _ _ => ?_
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M _ n2 m2 hm2 n (j + my) (by omega), singleCoeffSeq]
    by_cases hn : n = i
    · subst hn
      simp only [if_true, X, Y, LinearMap.comp_apply, Submodule.mapQ_apply, smulLinearMap_apply,
        Module.End.pow_apply, iterate_smul_of_semilinear₂ Φ σ hσ, mul_smul]
    · simp only [if_neg hn, zero_smul, Submodule.Quotient.mk_zero, LinearMap.zero_apply]
  rw [truncatedDeterminant_smulPowQuotientMap_eq U hU Q Φ hΦ hQ hc hLev M _ n2 m2 hm2 j (by omega),
    ← truncatedDeterminant_smulPowQuotientMap_eq U hU Q Φ hΦ hQ hc hLev M _ n2 m2 hm2 (j + my) (by omega), e2, ← hS, ← e1,
    hj0 j (by omega)]

theorem truncTwistedMul_lowest_coeff (σ : R →+* R) (M p : ℕ) (r r' : ℕ → R) (hr : ∀ n, n < p → r n = 0)
    (hr' : ∀ n, n < p → r' n = 0) :
    (∀ n, n < p → truncTwistedMul σ M r r' n = 0) ∧
      (1 ≤ p → p ≤ M → truncTwistedMul σ M r r' p = r p + r' p) := by
  have hs : ∀ n, n ≤ p → ∑ a ∈ Finset.Ioo 0 n, r a * (⇑σ)^[a] (r' (n - a)) = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [hr a (by have := Finset.mem_Ioo.1 ha; omega), zero_mul]
  refine ⟨fun n hn => ?_, fun h1 h2 => ?_⟩
  · rw [truncTwistedMul]
    split_ifs
    · rw [hr n hn, hr' n hn, hs n hn.le, add_zero, add_zero]
    · rfl
  · rw [truncTwistedMul, if_pos ⟨h1, h2⟩, hs p le_rfl, add_zero]

def twistedCommutatorFactor (σ : R →+* R) (M p : ℕ) (a y : R) : ℕ → R :=
  truncTwistedMul σ M (singleCoeffSeq p (-(a * (⇑σ)^[p] y))) (singleCoeffSeq p (y * a))

theorem singleCoeffSeq_eq_zero_of_lt (p : ℕ) (b : R) : ∀ n, n < p → singleCoeffSeq p b n = 0 := by
  intro n hn
  rw [singleCoeffSeq, if_neg (by omega)]

theorem eventualTruncDet_eq_one_step (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (σ : R →+* R)
    (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) (hMul : TruncatedDetMul)
    (hSyl : TruncatedDetSylvester) (hLev : TruncatedDetQuotientLevel)
    (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j)
    (M p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M)
    (hG : ∃ (n : ℕ) (x y : Fin n → R), ∑ j, x j * ((⇑σ)^[p] (y j) - y j) = 1)
    (IH : ∀ r : ℕ → R, supportedInIcc M r → (∀ n, n ≤ p → r n = 0) → eventualTruncDet U hc Φ M r 1)
    (r : ℕ → R) (hr : supportedInIcc M r) (hlow : ∀ n, n < p → r n = 0) :
    eventualTruncDet U hc Φ M r 1 := by
  have nF : ∀ a y : R, supportedInIcc M (twistedCommutatorFactor σ M p a y) := fun a y => supportedInIcc_truncTwistedMul σ M _ _
  have lF : ∀ a y : R, (∀ n, n < p → twistedCommutatorFactor σ M p a y n = 0) ∧
      twistedCommutatorFactor σ M p a y p = -(a * (⇑σ)^[p] y) + y * a := by
    intro a y
    have := truncTwistedMul_lowest_coeff σ M p _ _ (singleCoeffSeq_eq_zero_of_lt p (-(a * (⇑σ)^[p] y)))
      (singleCoeffSeq_eq_zero_of_lt p (y * a))
    refine ⟨this.1, ?_⟩
    rw [twistedCommutatorFactor, this.2 hp1 hpM, singleCoeffSeq, singleCoeffSeq, if_pos rfl, if_pos rfl]
  have F1 : ∀ a y : R, eventualTruncDet U hc Φ M (twistedCommutatorFactor σ M p a y) 1 := by
    intro a y
    have sn : ∀ b : R, supportedInIcc M (singleCoeffSeq p b) := fun b => supportedInIcc_singleCoeffSeq M p hp1 hpM b
    obtain ⟨P1, h1⟩ := exists_eventualTruncDet U hU Q Φ hΦ hQ hc hLev hR M _ (sn (-(a * (⇑σ)^[p] y)))
    obtain ⟨P2, h2⟩ := exists_eventualTruncDet U hU Q Φ hΦ hQ hc hLev hR M _ (sn (y * a))
    have h2' := eventualTruncDet_singleCoeffSeq_sylvester U hU Q Φ hΦ hQ hc σ hσ hSyl hLev hR M p hp1 hpM a y P2 h2
    have hA := eventualTruncDet_truncTwistedMul U hU Q Φ hΦ hQ hc σ hσ hMul hR M _ _ (sn _) (sn _) P1 P2 h1 h2
    have hB := eventualTruncDet_truncTwistedMul U hU Q Φ hΦ hQ hc σ hσ hMul hR M _ _ (sn _) (sn _) P1 P2 h1 h2'
    have lB := truncTwistedMul_lowest_coeff σ M p _ _ (singleCoeffSeq_eq_zero_of_lt p (-(a * (⇑σ)^[p] y)))
      (singleCoeffSeq_eq_zero_of_lt p (a * (⇑σ)^[p] y))
    have hB1 := IH _ (supportedInIcc_truncTwistedMul σ M _ _) (fun n hn => by
      rcases Nat.lt_or_ge n p with h | h
      · exact lB.1 n h
      · rw [show n = p by omega, lB.2 hp1 hpM, singleCoeffSeq, singleCoeffSeq, if_pos rfl, if_pos rfl,
          neg_add_cancel])
    have e := eventualTruncDet_unique U hc Φ M _ _ _ hB hB1
    rw [e] at hA
    exact hA
  have keep : ∀ (s : ℕ → R), supportedInIcc M s → ∀ (a y : R) (P : k[X]),
      eventualTruncDet U hc Φ M s P → eventualTruncDet U hc Φ M (truncTwistedMul σ M s (twistedCommutatorFactor σ M p a y)) P := by
    intro s hs a y P hP
    have h := eventualTruncDet_truncTwistedMul U hU Q Φ hΦ hQ hc σ hσ hMul hR M _ _ hs (nF a y) P 1 hP (F1 a y)
    obtain ⟨j0, hj0⟩ := hP
    rw [mul_one, ← hj0 j0 le_rfl] at h
    rw [← hj0 j0 le_rfl]
    unfold truncatedDeterminant at h ⊢
    rw [PowerSeries.trunc_trunc] at h
    exact h
  have inner : ∀ (n : ℕ) (a y : Fin n → R) (s : ℕ → R), supportedInIcc M s →
      (∀ q, q < p → s q = 0) → s p = ∑ l, (a l * (⇑σ)^[p] (y l) - y l * a l) →
      eventualTruncDet U hc Φ M s 1 := by
    intro n
    induction n with
    | zero =>
      intro a y s hs hsl hsp
      refine IH s hs fun q hq => ?_
      rcases Nat.lt_or_ge q p with h | h
      · exact hsl q h
      · rw [show q = p by omega, hsp, Finset.univ_eq_empty, Finset.sum_empty]
    | succ n ih =>
      intro a y s hs hsl hsp
      have ls := truncTwistedMul_lowest_coeff σ M p s _ hsl (lF (a (Fin.last n)) (y (Fin.last n))).1
      have h' := ih (fun l => a l.castSucc) (fun l => y l.castSucc)
        (truncTwistedMul σ M s (twistedCommutatorFactor σ M p (a (Fin.last n)) (y (Fin.last n))))
        (supportedInIcc_truncTwistedMul σ M _ _) ls.1 (by
          rw [ls.2 hp1 hpM, (lF _ _).2, hsp, Fin.sum_univ_castSucc]
          ring)
      obtain ⟨P, hP⟩ := exists_eventualTruncDet U hU Q Φ hΦ hQ hc hLev hR M s hs
      have e := eventualTruncDet_unique U hc Φ M _ _ _ (keep s hs _ _ P hP) h'
      rw [e] at hP
      exact hP
  obtain ⟨n, x, y, hxy⟩ := hG
  refine inner n (fun l => r p * x l) y r hr hlow ?_
  calc r p = r p * 1 := (mul_one _).symm
    _ = r p * ∑ l, x l * ((⇑σ)^[p] (y l) - y l) := by rw [hxy]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

theorem eventualTruncDet_eq_one (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)]
    (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (σ : R →+* R)
    (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) (hOne : TruncatedDetZeroEqOne)
    (hMul : TruncatedDetMul) (hSyl : TruncatedDetSylvester) (hLev : TruncatedDetQuotientLevel)
    (hR : ∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j) (M : ℕ)
    (hG : ∀ i, 1 ≤ i → i ≤ M → ∃ (n : ℕ) (x y : Fin n → R),
      ∑ j, x j * ((⇑σ)^[i] (y j) - y j) = 1) :
    ∀ r : ℕ → R, supportedInIcc M r → eventualTruncDet U hc Φ M r 1 := by
  have base : ∀ r : ℕ → R, supportedInIcc M r → (∀ n, n ≤ M → r n = 0) →
      eventualTruncDet U hc Φ M r 1 := by
    intro r hr hz
    obtain ⟨m, hm⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M r hr
    refine ⟨m, fun j hj => ?_⟩
    rw [truncatedDeterminant_congr M _ (fun _ => 0) fun n _ hnM => ?_, hOne]
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    rw [smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M r hr m hm n j hj, hz n hnM, zero_smul,
      Submodule.Quotient.mk_zero]
  have down : ∀ d : ℕ, ∀ r : ℕ → R, supportedInIcc M r → (∀ n, n ≤ M - d → r n = 0) →
      eventualTruncDet U hc Φ M r 1 := by
    intro d
    induction d with
    | zero => simpa using base
    | succ d ih =>
      rcases Nat.lt_or_ge d M with h | h
      · intro r hr hz
        refine eventualTruncDet_eq_one_step U hU Q Φ hΦ hQ hc σ hσ hMul hSyl hLev hR M (M - d) (by omega)
          (by omega) (hG (M - d) (by omega) (by omega)) ih r hr fun n hn => hz n (by omega)
      · have e : M - (d + 1) = M - d := by omega
        rw [e]
        exact ih
  intro r hr
  exact down M r hr fun n hn => hr n (Or.inl (by omega))

theorem truncDet_deepLevel_eq_one_of (hOne : TruncatedDetZeroEqOne) (hMul : TruncatedDetMul)
    (hSyl : TruncatedDetSylvester) (hLev : TruncatedDetQuotientLevel) : TruncatedDetTwistedEqOne := by
  intro k V R _ _ _ _ _ U _ hU Q hQ Φ hΦ hc hR σ hσ M hG r
  let rN : ℕ → R := fun n => if 1 ≤ n ∧ n ≤ M then r n else 0
  have hN : supportedInIcc M rN := by
    intro n hn
    simp only [rN]
    rw [if_neg (by omega)]
  obtain ⟨j0, hj0⟩ := eventualTruncDet_eq_one U hU Q Φ hΦ hQ hc σ hσ hOne hMul hSyl hLev hR M hG rN hN
  obtain ⟨m, hm⟩ := exists_uniform_shift_of_supportedInIcc U hU hR M rN hN
  refine ⟨max j0 m, fun j hj B hB => ?_⟩
  rw [← hj0 j (le_of_max_le_left hj)]
  refine truncatedDeterminant_congr M _ _ fun n hn1 hnM => ?_
  apply Submodule.linearMap_qext
  ext v
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [hB, smulPowQuotientMap_mk U hU Q Φ hΦ hQ hc M rN hN m hm n j (le_of_max_le_right hj)]
  simp only [rN, if_pos (And.intro hn1 hnM)]

end G
end PadicSections
