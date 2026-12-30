import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_prime_inv_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ((B.p : ℝ)⁻¹) ^ k < ε :=
  exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))

theorem norm_units {G : Type} [Monoid G] (μ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder μ) (g : G) : ‖(μ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have e : (μ g : Ql B.p) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, show μ g ^ m = 1 from DFunLike.congr_fun hμ g, Units.val_one]
  have e2 := congrArg norm e
  rw [norm_pow, norm_one] at e2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e2

def normLeOneSubring₃ (B : Base) : Subring (Ql B.p) where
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
  obtain ⟨y, v, hy, hv, hev⟩ := ArtinGaloisProofs.ComplexRankBound.level_approx (O := c.O) (normLeOneSubring₃ B) (fun o => (o : Ql B.p))
    (fun g : WeightGroup D × Dg D => (χ.μ g.1 : Ql B.p) * χ.δ g.2) (fun o => Oof_norm_le c o)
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

theorem congr_points {O A : Type} [CommRing O] [CommRing A] [IsLocalRing A] (ι : O →+* A) (κ : O → Ql B.p)
    (x x0 : A →+* Ql B.p) (hx : ∀ a, ‖x a‖ ≤ 1) (hxι : ∀ o, x (ι o) = κ o) (hx0 : ∀ o, x0 (ι o) = κ o)
    (hval : ∀ a, ∃ o, κ o = x0 a) (a : A) : ‖x a - x0 a‖ < 1 := by
  let P : Ideal A :=
    { carrier := {b | ‖x b‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {b b'} hb hb' => by
        show ‖x (b + b')‖ < 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hb hb')
      smul_mem' := fun r b hb => by
        show ‖x (r * b)‖ < 1
        rw [map_mul, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hx r)) hb }
  have hP : P.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h => by simpa using (show ‖x 1‖ < 1 from h), fun J b hJ hb hbJ => ?_⟩
    have h1 : ‖x b‖ = 1 := le_antisymm (hx b) (not_lt.1 hb)
    obtain ⟨m, hm, hlt⟩ := exists_pow_near_one (x b) h1
    have h2 : b ^ m - 1 ∈ J := hJ (show ‖x (b ^ m - 1)‖ < 1 by rwa [map_sub, map_pow, map_one])
    simpa using J.sub_mem (Ideal.pow_mem_of_mem J hbJ m hm) h2
  obtain ⟨o, ho⟩ := hval a
  have hnu : a - ι o ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have := hu.map x0
    rw [map_sub, hx0, ho, sub_self] at this
    exact not_isUnit_zero this
  rw [← IsLocalRing.eq_maximalIdeal hP] at hnu
  have h3 : ‖x (a - ι o)‖ < 1 := hnu
  rwa [map_sub, hxι, ho] at h3

def inl' (D : Datum B) : WeightGroup D →ₜ* WeightGroup D × Dg D := ⟨MonoidHom.inl (WeightGroup D) (Dg D), Continuous.prodMk_left 1⟩

theorem inW_apply (x : WeightIwasawaAlgebra D c) : inW D c x = ArtinSoluble.Iwasawa.push c.O (inl' D) x :=
  congrArg (ArtinSoluble.Iwasawa.push c.O (inl' D)) (ArtinSoluble.Iwasawa.mapCoeff_id x)

theorem inW_gl (g : WeightGroup D) : inW D c (gl g) = gl ((g, 1) : WeightGroup D × Dg D) :=
  (inW_apply _).trans (ArtinSoluble.Iwasawa.push_of _ g)

theorem inW_algebraMap (o : c.O) : inW D c (algebraMap c.O (WeightIwasawaAlgebra D c) o) = algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o :=
  (inW_apply _).trans (AlgHom.commutes _ o)

set_option maxHeartbeats 800000 in
theorem extW_comp_inW {χ : Arith D} {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ fS) : IsIwasawaCharacterExtension χ (fS.comp (inW D c)) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
  · rw [RingHom.comp_apply, inW_algebraMap, hf.1]
  · rw [RingHom.comp_apply, inW_gl, hf.2.1]; simp
  · obtain ⟨U, hU⟩ := hf.2.2 k
    obtain ⟨V, hV⟩ := ArtinSoluble.Iwasawa.exists_level
      (inl' D) U
    refine ⟨V, fun x hx => hU _ ?_⟩
    rw [inW_apply, ArtinSoluble.Iwasawa.proj_push _ V U hV, hx, map_zero]

theorem exists_lift {R S M : Type} [CommRing R] [CommRing S] [CommMonoid M] (f : R →+* S) :
    ∃ g : MonoidAlgebra R M →+* S, g.comp (algebraMap R (MonoidAlgebra R M)) = f ∧ ∀ m, g (MonoidAlgebra.of R M m) = 1 := by
  refine ⟨MonoidAlgebra.liftNCRingHom f (1 : M →* S) (fun _ _ => .all _ _), RingHom.ext fun a => ?_, fun m => ?_⟩ <;> simp

set_option maxHeartbeats 800000 in
theorem exists_evS {χ : Arith D} (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ fS) (n : ℕ) :
    ∃ g : LevelWeightDiamondAlgebra D c n →+* Ql B.p, EvS χ n g := by
  obtain ⟨g, h1, h2⟩ := exists_lift (M := DiamondGroupModPow D n) (fS.comp (inW D c))
  have hE := extW_comp_inW hf
  rw [← h1] at hE
  exact ⟨g, hE, fun d => (h2 d).trans (by rw [hδ]; simp)⟩

theorem map_algebraMap_of_evS {χ : Arith D} {n : ℕ} {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (h : EvS χ n g) (o : c.O) :
    g (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O _ o)) = o := h.1.1 o

set_option maxHeartbeats 800000 in
theorem isLimS_const (o : c.O) : IsLimS D c (show bS D c from fun n => algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O _ o))
    (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) := by
  refine isIwasawaUltralimit_of_cLim (finite_level D) (cLim_of_eventually_proj_eq (fun U => Eventually.of_forall fun n => congrArg _ ?_)
    (cLim_const_seq (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)))
  refine (Eq.symm ?_)
  refine (lsum_single (inW D c) (fun e => ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e)) (1 : DiamondGroupModPow D n) _).trans ?_
  have : diamondRepresentativeLift (B := B) (D := D) (1 : DiamondGroupModPow D n) = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [diamondRepresentativeLift]
  rw [Algebra.algebraMap_self, RingHom.id_apply, inW_algebraMap, this]
  exact (congrArg _ (map_one _)).trans (mul_one _)

theorem limOf_const {χ : Arith D} {y : bT D c →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (h : LimOf χ y Fs) (o : c.O) :
    y (levelwiseAlgebraMap D c (show bS D c from fun n => algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O _ o))) = o := by
  obtain ⟨f, hf, hl⟩ := h
  refine tendsto_nhds_unique (hl _) (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [hf] with n hn
  exact (map_algebraMap_of_evS hn.2.1 o).symm

end ArtinGaloisProofs.f2_22
