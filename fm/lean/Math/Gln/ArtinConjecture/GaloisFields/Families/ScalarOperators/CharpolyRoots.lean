import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.Eigenvalues
set_option autoImplicit false
open Filter Topology Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

local instance : Fact B.p.Prime := B.fp

def rel {T : Type} [CommRing T] (r : ℕ) (A : ℕ → T) (u v : T) : T :=
  u ^ r + ∑ i ∈ Finset.range r, A i * u ^ i * v ^ (r - i)

theorem map_rel {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (r : ℕ) (A : ℕ → T) (u v : T) :
    f (rel r A u v) = rel r (fun i => f (A i)) (f u) (f v) := by
  simp [rel]

theorem rel_mul {T : Type} [CommRing T] (r : ℕ) (A : ℕ → T) (q v : T) :
    rel r A (q * v) v = v ^ r * rel r A q 1 := by
  simp only [rel, mul_add, Finset.mul_sum, one_pow, mul_one]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, show v ^ r = v ^ i * v ^ (r - i) by rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hi).le]]
    ring

theorem integral_div {T : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] (r : ℕ) (A : ℕ → T) (u v : T) (hv : v ≠ 0)
    (h : rel r A u v = 0) : ∃ a, u = a * v := by
  let φ := algebraMap T (FractionRing T)
  have hv' : φ v ≠ 0 := fun h0 => hv (IsFractionRing.injective T (FractionRing T) (h0.trans (map_zero _).symm))
  let q := φ u / φ v
  have hq : rel r (fun i => φ (A i)) q 1 = 0 := by
    have := congrArg φ h
    rw [map_rel, map_zero, show φ u = q * φ v from (div_mul_cancel₀ _ hv').symm, rel_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hv')
  have hint : IsIntegral T q := by
    refine ⟨X ^ r + ∑ i ∈ Finset.range r, C (A i) * X ^ i, monic_X_pow_add ?_, ?_⟩
    · exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun i hi =>
        (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)))
    · rw [← hq]
      simp [rel, eval₂_finsetSum, φ]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨a, IsFractionRing.injective T (FractionRing T) ?_⟩
  rw [map_mul, ha]
  exact (div_mul_cancel₀ _ hv').symm

theorem isRoot_rel {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ_[B.p]) (z : ℂ_[B.p]) (h : M.charpoly.IsRoot z) :
    rel r (fun i => M.charpoly.coeff i) z 1 = 0 := by
  have hdeg : M.charpoly.natDegree = r := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← h.eq_zero, eval_eq_sum_range, hdeg, Finset.sum_range_succ,
    show M.charpoly.coeff r = 1 by rw [← (Matrix.charpoly_monic M).coeff_natDegree, hdeg]]
  simp [rel, add_comm]

theorem norm_one_of_pow {a : Ql B.p} {N : ℕ} (h : a ^ N = 1) (hN : N ≠ 0) : ‖a‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 (by rw [← norm_pow, h, norm_one])

def e0 (n : ℕ) : Sbr D c n →+* ℂ_[B.p] := (Obr (Oof B c.Ep)).subtype.comp (Iwasawa.aug c.Br (WeightDiamondModPow D n)).toRingHom

variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem exists_z (hS : WeightRingProperties) {m : ℕ} {U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)}
    (hU : Scalar 𝔊 m U) {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hA : 𝓕.Appr χ x Fs) :
    ∃ z : ℕ → ℂ_[B.p], ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ActsBy 𝔊 m n (U n) χ (Fs n) (z n) := by
  obtain ⟨hC, ⟨f, hf, -⟩, -⟩ := hA
  obtain ⟨k, hk⟩ := mu_pow hS c χ hC.2.1
  refine ⟨fun n => if h : ∃ z, ActsBy 𝔊 m n (U n) χ (Fs n) z then h.choose else 0, ?_⟩
  filter_upwards [hU, hf, eventually_ge k] with n hn hfn hkn
  have h := hn.2 χ (Fs n) hfn.1 (hk n hkn) (delta_pow χ n hfn.1.2.1)
  rw [dif_pos h]
  exact h.choose_spec

theorem cycle_cases {R K : Type} [CommRing R] [Field K] {r a : ℕ} (e : R →+* K) (u : Matrix (Fin r) (Fin r) R)
    (d : Matrix (Fin r) (Fin a) R) (hu : ∃ u0 : Matrix (Fin a) (Fin a) R, u * d = d * u0) (x : Fin r → K) (z z' : K)
    (h : ∃ y, u.map e *ᵥ x - z • x = d.map e *ᵥ y) :
    (u.map e).charpoly.IsRoot z ∨ ∃ y, u.map e *ᵥ x - z' • x = d.map e *ᵥ y := by
  obtain ⟨u0, hu0⟩ := hu
  have hd : u.map e * d.map e = d.map e * Matrix.map u0 e := by rw [← Matrix.map_mul, hu0, Matrix.map_mul]
  by_cases hb : ∃ y, x = d.map e *ᵥ y
  · obtain ⟨y, rfl⟩ := hb
    refine Or.inr ⟨Matrix.map u0 e *ᵥ y - z' • y, ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hd]
  · exact Or.inl (isRoot_charpoly _ _ _ hd x z (fun y h => hb ⟨y, h⟩) h)

theorem root_of_acts {m n : ℕ} {u : Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)}
    (hmid : ArtinGalois.FA.IsMid (extendedDifferential 𝔊 n m) (extendedDifferential 𝔊 n (m + 1)) u) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {z : ℂ_[B.p]}
    (hz : ActsBy 𝔊 m n u χ φ z) (hne : ¬ ∀ z', ActsBy 𝔊 m n u χ φ z') :
    ∃ e, IsEvalByCharacter χ n e ∧ (u.map e).charpoly.IsRoot z := by
  by_contra hc
  apply hne
  intro z' e f he hf x hx hgen
  exact (cycle_cases e u (extendedDifferential 𝔊 n m) hmid.1 x z z' (hz e f he hf x hx hgen)).resolve_left fun h => hc ⟨e, he, h⟩

theorem rel_zero (hS : WeightRingProperties) {m r : ℕ} {U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)}
    (hU : Scalar 𝔊 m U) (hr : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, 𝔊.rk n (m + 1) = r)
    {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p} (hA : 𝓕.Appr χ x Fs)
    (A : ℕ → 𝓕.HeckeRingScalarExtension) (hlim : ∀ i < r, ∀ e : ∀ n, Sbr D c n →+* ℂ_[B.p], (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsEvalByCharacter χ n (e n)) →
      Ultra.HasLim (fun n => ((U n).map (e n)).charpoly.coeff i) (X (A i)))
    {u v s t : 𝓕.HeckeRingScalarExtension} (hs : X s ≠ 0) (hst : s * u = t * v)
    (hz : ∀ z, (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ActsBy 𝔊 m n (U n) χ (Fs n) (z n)) → Ultra.HasLim z (X t / X s)) :
    X (rel r A u v) = 0 := by
  obtain ⟨z, hzA⟩ := exists_z 𝓕 hS hU hA
  have hne : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ¬ ∀ z', ActsBy 𝔊 m n (U n) χ (Fs n) z' := by
    refine Ultrafilter.eventually_not.2 fun h => ?_
    have h1 := hz (fun _ => 0) (h.mono fun n hn => hn 0)
    have h2 := hz (fun _ => 1) (h.mono fun n hn => hn 1)
    have h3 := (h1.sub h2).unique (Ultra.HasLim.const (0 - 1 : ℂ_[B.p]))
    simp at h3
  let e : ∀ n, Sbr D c n →+* ℂ_[B.p] := fun n =>
    if h : ∃ e, IsEvalByCharacter χ n e ∧ ((U n).map e).charpoly.IsRoot (z n) then h.choose else e0 n
  have he : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsEvalByCharacter χ n (e n) ∧ ((U n).map (e n)).charpoly.IsRoot (z n) := by
    filter_upwards [hU, hzA, hne] with n h1 h2 h3
    have h := root_of_acts h1.1 h2 h3
    simp only [e, dif_pos h]
    exact h.choose_spec
  have hρ := hz z hzA
  have hb : Ultra.HasLim (fun n => rel r (fun i => ((U n).map (e n)).charpoly.coeff i) (z n) 1)
      (rel r (fun i => X (A i)) (X t / X s) 1) := by
    simp only [rel, one_pow, mul_one]
    exact (hρ.pow r).add (Ultra.HasLim.sum _ fun i hi =>
      (hlim i (Finset.mem_range.1 hi) e (he.mono fun n h => h.1)).mul (hρ.pow i))
  have h0 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, rel r (fun i => ((U n).map (e n)).charpoly.coeff i) (z n) 1 = 0 := by
    filter_upwards [he, hr] with n hn hrn
    subst hrn
    exact isRoot_rel _ _ hn.2
  have hzero := (hb.congr h0).unique Ultra.HasLim.zero
  have hu : X u = X t / X s * X v := by
    rw [div_mul_eq_mul_div, eq_div_iff hs, ← map_mul, ← map_mul, mul_comm u s, hst]
  rw [map_rel, hu, rel_mul, hzero, mul_zero]

theorem eval_toCompletedUnramified_eq_levelLift (hO : CoefficientRingProperties) (hS : WeightRingProperties) {χ : Arith D} (hχ : IsOfFinOrder χ.μ) {n : ℕ} {e : Sbr D c n →+* ℂ_[B.p]}
    (he : IsEvalByCharacter χ n e) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f) (s : LevelWeightDiamondAlgebra D c n) :
    e (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (f (liftLevelToIwasawa D c s)) := by
  have := isFiniteZpModule_weightDiamondGroup (D := D) hS c
  have := pComplete_coefficientRing₂ (c := c) hO
  obtain ⟨U, hU⟩ := chi_level χ hχ
  have hC : ∀ g ∈ U, chC (chi χ) g = 1 := fun g hg => by simp [chC, hU g hg]
  let h : WeightDiamondIwasawaAlgebra D c →+* ℂ_[B.p] := e.comp (iwasawaAlgebraMap (integersToCompletedUnramified c) (QuotientGroup.mk' _) QuotientGroup.continuous_mk)
  have h1 : ∀ g, h (Iwasawa.of c.O g) = chC (chi χ) g := fun g => by
    show e (Iwasawa.push c.Br (mkN D n) (Iwasawa.mapCoeff _ (integersToCompletedUnramified c) (Iwasawa.of c.O g))) = _
    rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]
    exact he.2 g
  have h2 : ∀ g, ((algebraMap (Ql B.p) ℂ_[B.p]).comp f) (Iwasawa.of c.O g) = chC (chi χ) g := fun g =>
    congrArg (algebraMap (Ql B.p) ℂ_[B.p]) (hf.2.1 g)
  show h (liftLevelToIwasawa D c s) = (algebraMap (Ql B.p) ℂ_[B.p]).comp f (liftLevelToIwasawa D c s)
  rw [eq_evalLevel (p := B.p) h _ U hC h1, eq_evalLevel (p := B.p) ((algebraMap (Ql B.p) ℂ_[B.p]).comp f) _ U hC h2]
  refine evalLevel_congr U (RingHom.ext fun o => ?_) rfl _
  show e (Iwasawa.push c.Br (mkN D n) (Iwasawa.mapCoeff _ (integersToCompletedUnramified c) (algebraMap c.O _ o))) =
    algebraMap (Ql B.p) ℂ_[B.p] (f (algebraMap c.O _ o))
  rw [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes, he.1, hf.1]
  rfl

theorem hasLim_levelLift (hO : CoefficientRingProperties) (hS : WeightRingProperties) {χ : Arith D} (hχ : IsOfFinOrder χ.μ) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p}
    (hf : EvSr χ f) {s : bS D c} {y : WeightDiamondIwasawaAlgebra D c} (hy : IsLimS D c s y) :
    Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (f (liftLevelToIwasawa D c (s n)))) (cstQ B.p (f y)) := by
  have := isFiniteZpModule_weightDiamondGroup (D := D) hS c
  have := pComplete_coefficientRing₂ (c := c) hO
  obtain ⟨U, hU⟩ := chi_level χ hχ
  show Ultra.HasLim _ (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p) (algebraMap (Ql B.p) ℂ_[B.p] (f y)))
  rw [Ultra.hasLim_const_iff, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (B := B))
  filter_upwards [hy U k] with n hn
  rw [Real.dist_eq, sub_zero, abs_norm, ← map_sub, ← map_sub, eq_evalLevel (p := B.p) f (chi χ) U hU hf.2.1]
  rw [Ideal.mem_span_singleton] at hn
  obtain ⟨w, hw⟩ := hn
  have hw1 : ∀ w : Iwasawa.Level c.O U,
      ‖Iwasawa.evalLevel (f.comp (algebraMap c.O _)) (chi χ) U hU w‖ ≤ 1 := by
    intro w
    induction w using Iwasawa.Level.induction with
    | single g a =>
      rw [Iwasawa.evalLevel_single, norm_mul, RingHom.comp_apply, hf.1]
      have ha : ‖(a : Ql B.p)‖ ≤ 1 := a.2.2
      obtain ⟨N, hN, hN'⟩ := isOfFinOrder_iff_pow_eq_one.1 hχ
      obtain ⟨M, hM, hM'⟩ := isOfFinOrder_iff_pow_eq_one.1 χ.fδ
      have h1 : ‖(χ.μ g.1 : Ql B.p)‖ = 1 := norm_one_of_pow
        (by rw [← Units.val_pow_eq_pow_val, show χ.μ g.1 ^ N = 1 from congrArg (fun f : WeightGroup D →* (Ql B.p)ˣ => f g.1) hN', Units.val_one]) hN.ne'
      have h2 : ‖(χ.δ g.2 : Ql B.p)‖ = 1 := norm_one_of_pow
        (by rw [← Units.val_pow_eq_pow_val, show χ.δ g.2 ^ M = 1 from congrArg (fun f : Dg D →* (Ql B.p)ˣ => f g.2) hM', Units.val_one]) hM.ne'
      rw [chi_val, norm_mul, h1, h2]
      simpa using ha
    | add a b ha hb => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  rw [hw, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  refine lt_of_le_of_lt ?_ hk
  exact mul_le_of_le_one_right (by positivity) ((PadicComplex.norm_extends B.p _).trans_le (hw1 w))

end ArtinGaloisProofs.F8_one
