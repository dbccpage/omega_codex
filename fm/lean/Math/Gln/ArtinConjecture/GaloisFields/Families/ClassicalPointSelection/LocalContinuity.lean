import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix IsLocalRing
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.CharacterContinuity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_inv_p_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ((B.p : ℝ)⁻¹) ^ k < ε :=
  exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))

theorem norm_units {G : Type} [Monoid G] (μ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder μ) (g : G) : ‖(μ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have e : (μ g : Ql B.p) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, show μ g ^ m = 1 from DFunLike.congr_fun hμ g, Units.val_one]
  have e2 := congrArg norm e
  rw [norm_pow, norm_one] at e2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e2

def closedUnitBallSubring₁₀ (B : Base) : Subring (Ql B.p) where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := (norm_one (α := Ql B.p)).le
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem evSr_le (χ : Arith D) (hμ : IsOfFinOrder χ.μ) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ fS) (s : WeightDiamondIwasawaAlgebra D c) :
    ‖fS s‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  obtain ⟨y, v, hy, hv, hev⟩ := ArtinGaloisProofs.ComplexRankBound.level_approx (O := c.O) (closedUnitBallSubring₁₀ B) (fun o => (o : Ql B.p))
    (fun g : WeightGroup D × Dg D => (χ.μ g.1 : Ql B.p) * χ.δ g.2) (fun o => ArtinGaloisProofs.f2_22.Oof_norm_le c o)
    (fun g => show ‖(χ.μ g.1 : Ql B.p) * χ.δ g.2‖ ≤ 1 by rw [norm_mul, norm_units _ hμ, norm_units _ χ.fδ, mul_one])
    U (ArtinSoluble.Iwasawa.proj U s)
  have h1 : ‖fS (s - y)‖ ≤ 1 := by simpa using hU (s - y) (by rw [map_sub, hy, sub_self])
  have h2 : ‖fS y‖ ≤ 1 := by rw [hev fS hf.1 hf.2.1]; exact hv
  calc ‖fS s‖ = ‖fS (s - y) + fS y‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem int_le {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A] (x : A →+* Ql B.p)
    (hR : ∀ r, ‖x (algebraMap R A r)‖ ≤ 1) {a : A} (ha : IsIntegral R a) : ‖x a‖ ≤ 1 := by
  obtain ⟨P, hP, he⟩ := ha
  by_contra h
  push Not at h
  have e := congrArg x he
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, map_zero, map_add,
    map_sum, map_pow] at e
  have e2 : x a ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, x (algebraMap R A (P.coeff i) * a ^ i) :=
    eq_neg_of_add_eq_zero_right e
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [h0] at e2; simp at e2
  have hle : ‖∑ i ∈ Finset.range P.natDegree, x (algebraMap R A (P.coeff i) * a ^ i)‖ ≤ ‖x a‖ ^ (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
    calc ‖x (algebraMap R A (P.coeff i))‖ * ‖x a‖ ^ i ≤ 1 * ‖x a‖ ^ (P.natDegree - 1) :=
          mul_le_mul (hR _) (pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega)) (by positivity) one_pos.le
      _ = _ := one_mul _
  have e3 := congrArg norm e2
  rw [norm_neg, norm_pow] at e3
  have : ‖x a‖ ^ (P.natDegree - 1) < ‖x a‖ ^ P.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

theorem exists_pow_near_one (z : Ql B.p) (hz : ‖z‖ = 1) : ∃ m, 0 < m ∧ ‖z ^ m - 1‖ < 1 := by
  let S := IntermediateField.adjoin ℚ_[B.p] ({z} : Set (Ql B.p))
  have hfin : FiniteDimensional ℚ_[B.p] S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : FiniteDimensional ℚ_[B.p] S.toSubalgebra.toSubmodule := hfin
  have : ProperSpace S.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[B.p] _
  let u : ℕ → S.toSubalgebra.toSubmodule := fun n => ⟨z ^ n, pow_mem (IntermediateField.mem_adjoin_simple_self _ z) n⟩
  obtain ⟨l, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : S.toSubalgebra.toSubmodule) 1).tendsto_subseq (x := u)
    (fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      show ‖z ^ n‖ ≤ 1
      rw [norm_pow, hz, one_pow])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 one_pos
  have h := hN (N + 1) (by omega) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  rw [dist_eq_norm] at h
  have h' : ‖z ^ φ (N + 1) - z ^ φ N‖ < 1 := h
  rw [show z ^ φ (N + 1) - z ^ φ N = (z ^ (φ (N + 1) - φ N) - 1) * z ^ φ N by
    rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hlt.le], norm_mul, norm_pow, hz, one_pow, mul_one] at h'
  exact h'


theorem pow_small {T : Type} [CommRing T] [IsNoetherianRing T] (x : T →+* Ql B.p) (M : Ideal T)
    (hx : ∀ t, ‖x t‖ ≤ 1) (hM : ∀ t ∈ M, ‖x t‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ∀ t ∈ M ^ k, ‖x t‖ ≤ ρ ^ k := by
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian M : M.FG)
  let ρ : ℝ := ((G.sup fun g => ‖x g‖₊ : NNReal) : ℝ)
  have hρ0 : 0 ≤ ρ := NNReal.coe_nonneg _
  have hρ1 : ρ < 1 := by
    show ((G.sup fun g => ‖x g‖₊ : NNReal) : ℝ) < ((1 : NNReal) : ℝ)
    rw [NNReal.coe_lt_coe, Finset.sup_lt_iff (by simp)]
    intro g hg
    have : g ∈ M := hG ▸ Submodule.subset_span hg
    exact_mod_cast hM g this
  let J : ℕ → Ideal T := fun k =>
    { carrier := {t | ‖x t‖ ≤ ρ ^ k}
      zero_mem' := by simp [pow_nonneg hρ0]
      add_mem' := fun {a b} ha hb => by
        show ‖x (a + b)‖ ≤ ρ ^ k
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      smul_mem' := fun r b hb => by
        show ‖x (r * b)‖ ≤ ρ ^ k
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hx r)).trans hb }
  have hMJ : M ≤ J 1 := by
    rw [← hG]
    show Ideal.span (G : Set T) ≤ J 1
    rw [Ideal.span_le]
    intro g hg
    show ‖x g‖ ≤ ρ ^ 1
    rw [pow_one]
    exact_mod_cast (Finset.le_sup (f := fun g => ‖x g‖₊) hg)
  refine ⟨ρ, hρ0, hρ1, fun k => ?_⟩
  induction k with
  | zero => intro t _; simpa using hx t
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    refine (Ideal.mul_le.2 (fun a ha b hb => ?_) : M ^ k * M ≤ J (k + 1)) ht
    show ‖x (a * b)‖ ≤ ρ ^ (k + 1)
    rw [map_mul, norm_mul, pow_succ]
    have hb' : ‖x b‖ ≤ ρ ^ 1 := hMJ hb
    rw [pow_one] at hb'
    exact mul_le_mul (ih a ha) hb' (norm_nonneg _) (pow_nonneg hρ0 k)


def smallI {T : Type} [CommRing T] (x : T →+* Ql B.p) (hx : ∀ t, ‖x t‖ ≤ 1) : Ideal T where
  carrier := {b | ‖x b‖ < 1}
  zero_mem' := by simp
  add_mem' := fun {b b'} hb hb' => by
    show ‖x (b + b')‖ < 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hb hb')
  smul_mem' := fun r b hb => by
    show ‖x (r * b)‖ < 1
    rw [map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hx r)) hb

theorem smallI_max {T : Type} [CommRing T] (x : T →+* Ql B.p) (hx : ∀ t, ‖x t‖ ≤ 1) : (smallI x hx).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => by simpa using (show ‖x 1‖ < 1 from h), fun J b hJ hb hbJ => ?_⟩
  have h1 : ‖x b‖ = 1 := le_antisymm (hx b) (not_lt.1 hb)
  obtain ⟨m, hm, hlt⟩ := exists_pow_near_one (x b) h1
  have h2 : b ^ m - 1 ∈ J := hJ (show ‖x (b ^ m - 1)‖ < 1 by rwa [map_sub, map_pow, map_one])
  simpa using J.sub_mem (Ideal.pow_mem_of_mem J hbJ m hm) h2

theorem cont_local {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (x : T →+* Ql B.p)
    (hx : ∀ t, ‖x t‖ ≤ 1) (M : Ideal T) (hM : M.IsMaximal) (s : ℕ → T) (e : T) {F : Filter ℕ}
    (hs : ∀ k : ℕ, ∀ᶠ m in F, s m - e ∈ M ^ k) : Tendsto (fun m => x (s m)) F (𝓝 (x e)) := by
  have hMs : ∀ t ∈ M, ‖x t‖ < 1 := by
    intro t ht
    have e1 := IsLocalRing.eq_maximalIdeal hM
    have e2 := IsLocalRing.eq_maximalIdeal (smallI_max x hx)
    have : t ∈ smallI x hx := by rw [e2, ← e1]; exact ht
    exact this
  obtain ⟨ρ, -, hρ1, hρ⟩ := pow_small x M hx hMs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
  filter_upwards [hs k] with m hm
  rw [dist_eq_norm, ← map_sub]
  exact (hρ k _ hm).trans_lt hk

end ArtinGaloisProofs.CharacterContinuity

namespace ArtinGaloisProofs.CharacterContinuity
open ArtinGalois.Fam ArtinGalois.Fam.F12_one

theorem p_cont : P_cont := by
  unfold P_cont
  intro _ hUp hO hS hFk B D c 𝔊 φ0 𝓕 χ x hμ hδ hev M hM s e hs
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, hfinT, -, hlocT, -⟩ := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := hfinT
  have : IsLocalRing 𝓕.TT := hlocT
  obtain ⟨⟨hdom, hdvr, hcomp, hres, -⟩, -⟩ := hO B c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hfp : Fact B.p.Prime := B.fp
  have : IsNoetherianRing (WeightDiamondIwasawaAlgebra D c) := inferInstance
  have : IsNoetherianRing 𝓕.TT :=
    isNoetherian_of_tower (WeightDiamondIwasawaAlgebra D c) (isNoetherian_of_isNoetherianRing_of_finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)
  have hx : ∀ t, ‖x t‖ ≤ 1 := fun t =>
    int_le x (fun r => evSr_le χ hμ hev r) (Algebra.IsIntegral.isIntegral t)
  exact cont_local x hx M hM s e hs

end ArtinGaloisProofs.CharacterContinuity
