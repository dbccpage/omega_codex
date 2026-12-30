import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.AbsoluteConvergence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SteinbergOrdinary
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.SymplecticEnvelopingAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
section
open Polynomial
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ι κ : Type} [Fintype ι] [Fintype κ]
structure Dec (a : A) (e : ι → A) (x : ι → K) : Prop where
  sum : ∑ i, e i = 1
  com : ∀ i, Commute a (e i)
  nil : ∃ N : ℕ, ∀ i, (a - algebraMap K A (x i)) ^ N * e i = 0
theorem commute_of_mem_adjoin_singleton {a b c : A} (h : Commute a b) (hc : c ∈ Algebra.adjoin K {a}) : Commute c b :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute hc h.symm).symm
theorem commute_sub_algebraMap {a b : A} (h : Commute a b) (x : K) : Commute (a - algebraMap K A x) b :=
  h.sub_left (Algebra.commutes x b)
theorem Dec.orth {a : A} {e : ι → A} {f : κ → A} {x : ι → K} {y : κ → K} (h : Dec a e x) (h' : Dec a f y) {i j}
    (ne : x i ≠ y j) : e i * f j = 0 := by
  obtain ⟨N, hN⟩ := h.nil
  obtain ⟨M, hM⟩ := h'.nil
  obtain ⟨u, v, huv⟩ : IsCoprime ((X - C (x i)) ^ N) ((X - C (y j)) ^ M) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 ne).isUnit).pow
  have := congrArg (fun p => aeval a p * (e i * f j)) huv
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one, one_mul, add_mul, mul_assoc] at this
  rw [← this, ← mul_assoc _ (e i), hN, ← mul_assoc _ (e i), ((commute_sub_algebraMap (h.com i) _).pow_left M).eq, mul_assoc, hM]
  simp
theorem Dec.uniq {a : A} {e : ι → A} {f : κ → A} {x : ι → K} {y : κ → K} (h : Dec a e x) (h' : Dec a f y)
    (φ : K → K) : ∑ i, φ (x i) • e i = ∑ j, φ (y j) • f j := by
  have : ∀ i j, φ (x i) • (e i * f j) = φ (y j) • (e i * f j) := fun i j => by
    by_cases ne : x i = y j
    · rw [ne]
    · simp [h.orth h' ne]
  calc _ = (∑ i, φ (x i) • e i) * ∑ j, f j := by rw [h'.sum, mul_one]
    _ = (∑ i, e i) * ∑ j, φ (y j) • f j := by simp [Finset.sum_mul_sum, this]
    _ = _ := by rw [h.sum, one_mul]
theorem Dec.map {a : A} {e : ι → A} {x : ι → K} (h : Dec a e x) (θ : A →ₐ[K] B) : Dec (θ a) (fun i => θ (e i)) x :=
  ⟨by rw [← map_sum, h.sum, map_one], fun i => (h.com i).map θ, h.nil.imp fun N hN i => by
    simpa using congrArg θ (hN i)⟩
theorem Dec.neg {a : A} {e : ι → A} {x : ι → K} (h : Dec a e x) : Dec (-a) e (fun i => -x i) :=
  ⟨h.sum, fun i => (h.com i).neg_left, h.nil.imp fun N hN i => by
    rw [map_neg, ← neg_sub', neg_pow, mul_assoc, hN, mul_zero]⟩
theorem Dec.isNil {a : A} {e : ι → A} {x : ι → K} (h : Dec a e x) (i) :
    IsNilpotent ((a - algebraMap K A (x i)) * e i) := by
  obtain ⟨N, hN⟩ := h.nil
  exact ⟨N + 1, by rw [(commute_sub_algebraMap (h.com i) _).mul_pow, pow_succ', pow_succ' (e i), mul_assoc, ← mul_assoc _ (e i), hN]; simp⟩
theorem Dec.two {a b c : A} {e : ι → A} {f : κ → A} {x : ι → K} {y : κ → K} (h : Dec a e x) (h' : Dec b f y)
    (ab : Commute a b) (af : ∀ j, Commute a (f j)) (be : ∀ i, Commute b (e i)) (ef : ∀ i j, Commute (e i) (f j))
    (z : ι × κ → K) (ce : ∀ i, Commute c (e i)) (cf : ∀ i, Commute c (f i))
    (hz : ∀ p : ι × κ, ∃ u v, Commute u a ∧ Commute u b ∧ Commute v a ∧ Commute v b ∧ Commute u v ∧
      c - algebraMap K A (z p) = u * (a - algebraMap K A (x p.1)) + v * (b - algebraMap K A (y p.2))) :
    Dec c (fun p : ι × κ => e p.1 * f p.2) z := by
  obtain ⟨N, hN⟩ := h.nil
  obtain ⟨M, hM⟩ := h'.nil
  refine ⟨by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h.sum, h'.sum, one_mul],
    fun p => (ce _).mul_right (cf _), N + M, fun ⟨i, j⟩ => ?_⟩
  obtain ⟨u, v, ua, ub, va, vb, uv, hc⟩ := hz (i, j)
  set a' := a - algebraMap K A (x i)
  set b' := b - algebraMap K A (y j)
  have ua' : Commute u a' := (commute_sub_algebraMap ua.symm _).symm
  have ub' : Commute u b' := (commute_sub_algebraMap ub.symm _).symm
  have va' : Commute v a' := (commute_sub_algebraMap va.symm _).symm
  have vb' : Commute v b' := (commute_sub_algebraMap vb.symm _).symm
  have ab' : Commute a' b' := commute_sub_algebraMap (commute_sub_algebraMap ab.symm _).symm _
  have cm : Commute (u * a') (v * b') := (uv.mul_right ub').mul_left (va'.symm.mul_right ab')
  have e1 : ∀ k, N ≤ k → (u * a') ^ k * (e i * f j) = 0 := fun k hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [ua'.mul_pow, pow_add a', mul_assoc, mul_assoc, ← mul_assoc _ (e i), hN]; simp
  have e2 : ∀ k, M ≤ k → (v * b') ^ k * (e i * f j) = 0 := fun k hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [vb'.mul_pow, pow_add b', mul_assoc, mul_assoc, (ef i j).eq, ← mul_assoc _ (f j), hM]; simp
  rw [hc, cm.add_pow', Finset.sum_mul]
  refine Finset.sum_eq_zero fun m hm => ?_
  have : m.1 + m.2 = N + M := by simpa using hm
  rw [smul_mul_assoc]
  rcases le_total N m.1 with h1 | h1
  · rw [(cm.pow_pow _ _).eq, mul_assoc, e1 _ h1]; simp
  · rw [mul_assoc, e2 _ (by omega)]; simp
variable [IsAlgClosed K] [FiniteDimensional K A] [FiniteDimensional K B]
theorem exDec (a : A) : ∃ (s : Finset K) (e : s → A), Dec a e Subtype.val ∧ ∀ i, e i ∈ Algebra.adjoin K {a} := by
  let p := minpoly K a
  have hi : IsIntegral K a := .of_finite K a
  let s := insert 0 p.roots.toFinset
  let N := p.natDegree
  obtain ⟨u, hu⟩ := (exists_sum_eq_one_iff_pairwise_coprime (t := s) (s := fun x => (X - C x : K[X]) ^ N)
    ⟨0, by simp [s]⟩).2 fun i j ne => (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 fun h => ne (Subtype.ext h)).isUnit).pow
  have z : aeval a (∏ x ∈ s, (X - C x : K[X]) ^ N) = 0 := by
    refine minpoly.dvd_iff.1 ?_
    change p ∣ _
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := p) (minpoly.monic hi)
      IsAlgClosed.card_roots_eq_natDegree, Finset.prod_multiset_map_count]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun x _ => pow_dvd_pow _ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_insert _ _))
    exact (Multiset.count_le_card _ _).trans (card_roots' _)
  have m : ∀ q : K[X], aeval a q ∈ Algebra.adjoin K {a} := fun q => aeval_mem_adjoin_singleton K a
  refine ⟨s, fun i => aeval a (u i * ∏ x ∈ s \ {i.1}, (X - C x : K[X]) ^ N), ⟨?_, fun i => (commute_of_mem_adjoin_singleton rfl (m _)).symm,
    N, fun i => ?_⟩, fun i => m _⟩
  · rw [← map_sum, Finset.sum_coe_sort s fun i => u i * ∏ x ∈ s \ {i}, (X - C x : K[X]) ^ N, hu, map_one]
  · have : (a - algebraMap K A i.1) ^ N = aeval a ((X - C i.1 : K[X]) ^ N) := by simp
    rw [this, ← map_mul, mul_left_comm, map_mul, ← Finset.prod_eq_mul_prod_sdiff_singleton_of_mem i.2
      fun x => (X - C x : K[X]) ^ N, z, mul_zero]
def rp (φ : K → K) (a : A) : A := ∑ i, φ i.1 • (exDec (K := K) a).choose_spec.choose i
theorem Dec.rp {a : A} {e : ι → A} {x : ι → K} (h : Dec a e x) (φ : K → K) : rp φ a = ∑ i, φ (x i) • e i :=
  (exDec a).choose_spec.choose_spec.1.uniq h φ
theorem replica_mem_adjoin (φ : K → K) (a : A) : rp φ a ∈ Algebra.adjoin K {a} :=
  sum_mem fun i _ => Subalgebra.smul_mem _ ((exDec a).choose_spec.choose_spec.2 i) _
theorem algHom_map_replica (φ : K → K) (a : A) (θ : A →ₐ[K] B) : θ (rp φ a) = rp φ (θ a) := by
  obtain ⟨s, e, h, -⟩ := exDec (K := K) a
  simp [h.rp, (h.map θ).rp]
theorem replica_neg (φ : K →+ K) (a : A) : rp φ (-a) = -rp φ a := by
  obtain ⟨s, e, h, -⟩ := exDec (K := K) a
  simp [h.rp, h.neg.rp]
theorem replica_of_isNilpotent (φ : K → K) {a : A} (h : IsNilpotent a) : rp φ a = φ 0 • 1 := by
  obtain ⟨N, hN⟩ := h
  simpa using Dec.rp (ι := Unit) (e := fun _ => 1) (x := fun _ => 0) ⟨by simp, by simp, N, by simp [hN]⟩ φ
theorem exDec2 {a b : A} (ab : Commute a b) : ∃ (s t : Finset K) (e : s → A) (f : t → A), Dec a e Subtype.val ∧
    Dec b f Subtype.val ∧ Dec (a + b) (fun p : s × t => e p.1 * f p.2) (fun p => p.1.1 + p.2.1) ∧
    Dec (a * b) (fun p : s × t => e p.1 * f p.2) (fun p => p.1.1 * p.2.1) := by
  obtain ⟨s, e, h, m⟩ := exDec (K := K) a
  obtain ⟨t, f, h', m'⟩ := exDec (K := K) b
  have af := fun j => (commute_of_mem_adjoin_singleton ab.symm (m' j)).symm
  have be := fun j => (commute_of_mem_adjoin_singleton ab (m j)).symm
  have ef := fun i j => commute_of_mem_adjoin_singleton (af j) (m i)
  refine ⟨s, t, e, f, h, h', h.two h' ab af be ef _ (fun i => (h.com i).add_left (be i))
    (fun i => (af i).add_left (h'.com i)) fun p => ⟨1, 1, by simp, by simp, by simp, by simp, by simp, ?_⟩,
    h.two h' ab af be ef _ (fun i => (h.com i).mul_left (be i)) (fun i => (af i).mul_left (h'.com i))
      fun p => ⟨b, algebraMap K A p.1.1, ab.symm, rfl, Algebra.commutes _ _, Algebra.commutes _ _,
        (Algebra.commutes _ _).symm, ?_⟩⟩
  · simp only [map_add, one_mul]; abel
  · rw [mul_sub, mul_sub, ← ab.eq, Algebra.commutes p.1.1 b, map_mul]; abel
theorem replica_add_of_commute (φ : K →+ K) {a b : A} (ab : Commute a b) : rp φ (a + b) = rp φ a + rp φ b := by
  obtain ⟨s, t, e, f, h, h', h1, -⟩ := exDec2 (K := K) ab
  rw [h.rp, h'.rp, h1.rp, ← mul_one (∑ i, _ • e i), ← h'.sum, ← one_mul (∑ i, _ • f i), ← h.sum]
  simp [Fintype.sum_prod_type, Finset.sum_mul_sum, add_smul, Finset.sum_add_distrib]
theorem replica_mul_of_monoidHom (φ : K →* K) {a b : A} (ab : Commute a b) : rp φ (a * b) = rp φ a * rp φ b := by
  obtain ⟨s, t, e, f, h, h', -, h1⟩ := exDec2 (K := K) ab
  rw [h.rp, h'.rp, h1.rp]
  simp [Fintype.sum_prod_type, Finset.sum_mul_sum, smul_smul, mul_comm]
theorem Dec.unit {a : A} {e : ι → A} {x : ι → K} (h : Dec a e x) (u : IsUnit a) {i} (z : x i = 0) : e i = 0 := by
  obtain ⟨N, hN⟩ := h.nil
  have := hN i
  rw [z, map_zero, sub_zero] at this
  exact (u.pow N).mul_right_eq_zero.1 this
theorem replica_mul_eq_add (φ : K → K) (hφ : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y) {a b : A} (ab : Commute a b)
    (ua : IsUnit a) (ub : IsUnit b) : rp φ (a * b) = rp φ a + rp φ b := by
  obtain ⟨s, t, e, f, h, h', -, h1⟩ := exDec2 (K := K) ab
  rw [h.rp, h'.rp, h1.rp, ← mul_one (∑ i, _ • e i), ← h'.sum, ← one_mul (∑ i, _ • f i), ← h.sum]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm,
    ← add_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases z : i.1 = 0
  · simp [h.unit ua z]
  by_cases z' : j.1 = 0
  · simp [h'.unit ub z']
  rw [hφ _ _ z z']
end AutomorphicRepresentationsGL.Ch
end
end
section
open Module LinearMap
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K E U L : Type} [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
theorem tr_nil {a : End K E} (h : IsNilpotent a) : trace K E a = 0 := (isNilpotent_trace_of_isNilpotent h).eq_zero
theorem exDec' {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] (a : A) :
    ∃ (s : Finset K) (e : s → A), Dec a e Subtype.val ∧ (∀ i, e i ∈ Algebra.adjoin K {a}) ∧ ∀ i, e i * e i = e i := by
  obtain ⟨s, e, h, m⟩ := exDec (K := K) a
  refine ⟨s, e, h, m, fun i => ?_⟩
  conv_rhs => rw [← mul_one (e i), ← h.sum, Finset.mul_sum]
  rw [Finset.sum_eq_single i (fun j _ ne => h.orth h fun q => ne (Subtype.ext q.symm)) (by simp)]
theorem nil_of_tr {a : End K E} (H : ∀ φ : K →+ K, trace K E (a * rp φ a) = 0) : IsNilpotent a := by
  obtain ⟨s, e, h, -, id⟩ := exDec' (K := K) a
  have d : ∀ i, trace K E (e i) = (finrank K (range (e i)) : K) := fun i =>
    (IsIdempotentElem.isProj_range _ (id i)).trace
  have t : ∀ i, trace K E (a * e i) = i.1 * trace K E (e i) := fun i => by
    have := tr_nil (h.isNil i)
    rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, sub_eq_zero] at this
    exact this
  have z : ∀ i : s, i.1 ≠ 0 → e i = 0 := fun i ne => by
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℚ ne
    have := congrArg ψ (H ((algebraMap ℚ K).toAddMonoidHom.comp ψ.toAddMonoidHom))
    rw [h.rp] at this
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, t, d, map_zero] at this
    have q : ∀ j : s, ψ (((algebraMap ℚ K).toAddMonoidHom.comp ψ.toAddMonoidHom) j.1 •
        (j.1 * (finrank K (range (e j)) : K))) = (finrank K (range (e j)) : ℚ) * ψ j.1 ^ 2 := fun j => by
      rw [show ((algebraMap ℚ K).toAddMonoidHom.comp ψ.toAddMonoidHom) j.1 • (j.1 * (finrank K (range (e j)) : K))
        = (ψ j.1 * (finrank K (range (e j)) : ℚ)) • j.1 by simp [Algebra.smul_def]; ring, map_smul, smul_eq_mul]
      ring
    simp only [q] at this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 this i (Finset.mem_univ _)
    exact range_eq_bot.1 (by simpa [hψ] using this)
  obtain ⟨N, hN⟩ := h.nil
  refine ⟨N, ?_⟩
  rw [← mul_one (a ^ N), ← h.sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases q : i.1 = 0
  · simpa [q] using hN i
  · simp [z i q]
theorem casimir (g : Submodule K (End K E)) (br : ∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g)
    (nd : ∀ x ∈ g, (∀ y ∈ g, trace K E (x * y) = 0) → x = 0) :
    ∃ Ω : End K E, (∀ x ∈ g, Commute x Ω) ∧ trace K E Ω = finrank K g ∧
      ∀ f : E →ₗ[K] K, (∀ x ∈ g, ∀ v, f (x v) = 0) → ∀ v, f (Ω v) = 0 := by
  let B : LinearMap.BilinForm K g := ((LinearMap.mul K (End K E)).compr₂ (trace K E)).compl₁₂ g.subtype g.subtype
  have hB : ∀ x y : g, B x y = trace K E (x.1 * y.1) := fun _ _ => rfl
  have sy : B.IsSymm := ⟨fun x y => by simp only [hB]; exact trace_mul_comm _ _ _⟩
  have n : B.Nondegenerate := sy.isRefl.nondegenerate_iff_separatingLeft.2 fun x h =>
    Subtype.ext (nd _ x.2 fun y hy => h ⟨y, hy⟩)
  let b := finBasis K g
  let d := B.dualBasis n b
  have e1 : ∀ x : g, x.1 = ∑ i, B x (b i) • (d i).1 := fun x => by
    conv_lhs => rw [← d.sum_repr x]
    simp [d]
  have e2 : ∀ x : g, x.1 = ∑ i, B x (d i) • (b i).1 := fun x => by
    have : ∀ i, B x (d i) = b.repr x i := fun i => by
      conv_lhs => rw [← b.sum_repr x]
      simp [d, B.apply_dualBasis_right n sy, -Basis.sum_repr]
    conv_lhs => rw [← b.sum_repr x]
    simp [this, -Basis.sum_repr]
  refine ⟨∑ i, (b i).1 * (d i).1, fun x hx => ?_, ?_, fun f hf v => ?_⟩
  · have k : ∀ i, x * ((b i).1 * (d i).1) - (b i).1 * (d i).1 * x =
        (x * (b i).1 - (b i).1 * x) * (d i).1 + (b i).1 * (x * (d i).1 - (d i).1 * x) := fun i => by noncomm_ring
    rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [k, Finset.sum_add_distrib]
    have k1 := fun i => e2 ⟨_, br x hx _ (b i).2⟩
    have k2 := fun i => e1 ⟨_, br x hx _ (d i).2⟩
    simp only [hB] at k1 k2
    rw [Finset.sum_congr rfl fun i _ => congrArg (· * (d i).1) (k1 i),
      Finset.sum_congr rfl fun i _ => congrArg ((b i).1 * ·) (k2 i)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← add_smul, sub_mul, sub_mul, map_sub, map_sub, mul_assoc (b j).1, trace_mul_comm K (b j).1,
      mul_assoc (d i).1, trace_mul_comm K (d i).1]
    simp
  · simp [← hB, d, B.apply_dualBasis_right n sy]
  · simp [hf]
def StabilizerSubalgebra₂ (p : Submodule K E) : Subalgebra K (End K E) where
  carrier := {a | ∀ v ∈ p, a v ∈ p}
  mul_mem' ha hb v hv := ha _ (hb v hv)
  add_mem' ha hb v hv := p.add_mem (ha v hv) (hb v hv)
  algebraMap_mem' c v hv := p.smul_mem c hv
def res (p : Submodule K E) : StabilizerSubalgebra₂ p →ₐ[K] End K p where
  toFun a := a.1.restrict a.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem St_adj {p : Submodule K E} {a b : End K E} (h : a ∈ StabilizerSubalgebra₂ p) (hb : b ∈ Algebra.adjoin K {a}) : b ∈ StabilizerSubalgebra₂ p :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 h) hb
structure Good (br : L → L → L) (r : (K →+ K) → L → L) (ρ : L →ₗ[K] End K E) : Prop where
  lie : ∀ x y, ρ (br x y) = ρ x * ρ y - ρ y * ρ x
  rp : ∀ φ x, ρ (r φ x) = rp φ (ρ x)
variable {br : L → L → L} {r : (K →+ K) → L → L}
def restrictToStableSubmodule₂ (ρ : L →ₗ[K] End K E) (p : Submodule K E) (h : ∀ x, ρ x ∈ StabilizerSubalgebra₂ p) : L →ₗ[K] End K p :=
  (res p).toLinearMap ∘ₗ ρ.codRestrict (StabilizerSubalgebra₂ p).toSubmodule h
theorem Good.res {ρ : L →ₗ[K] End K E} (G : Good br r ρ) (p : Submodule K E) (h : ∀ x, ρ x ∈ StabilizerSubalgebra₂ p) :
    Good br r (restrictToStableSubmodule₂ ρ p h) := by
  refine ⟨fun x y => LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun (G.lie x y) v.1), fun φ x => ?_⟩
  refine Eq.trans (congrArg (Ch.res p) (Subtype.ext ?_)) (algHom_map_replica φ (⟨ρ x, h x⟩ : StabilizerSubalgebra₂ p) (Ch.res p))
  exact (G.rp φ x).trans (algHom_map_replica φ (⟨ρ x, h x⟩ : StabilizerSubalgebra₂ p) (StabilizerSubalgebra₂ p).val).symm
theorem Good.inv {ρ : L →ₗ[K] End K E} (G : Good br r ρ) (x y z) :
    trace K E (ρ (br x y) * ρ z) = -trace K E (ρ y * ρ (br x z)) := by
  rw [G.lie, G.lie, sub_mul, mul_sub, map_sub, map_sub, mul_assoc (ρ x), trace_mul_comm K (ρ x)]
  simp [mul_assoc]
def NoNil (br : L → L → L) (σ : L →ₗ[K] End K U) : Prop :=
  ∀ I : Submodule K L, (∀ x, ∀ y ∈ I, br x y ∈ I) → (∀ y ∈ I, IsNilpotent (σ y)) → I = ⊥
theorem Good.nd {σ : L →ₗ[K] End K U} {ρ : L →ₗ[K] End K E} (F : Good br r σ) (N : NoNil br σ) (G : Good br r ρ)
    (x) (h : ∀ y, trace K E (ρ x * ρ y) = 0) : ρ x = 0 := by
  let B : LinearMap.BilinForm K L := ((LinearMap.mul K (End K U)).compr₂ (trace K U)).compl₁₂ σ σ
  let C : LinearMap.BilinForm K L := ((LinearMap.mul K (End K E)).compr₂ (trace K E)).compl₁₂ ρ ρ
  have sy : B.IsSymm := ⟨fun x y => trace_mul_comm K (σ x) (σ y)⟩
  have mC : ∀ y, y ∈ ker C ↔ ∀ z, trace K E (ρ y * ρ z) = 0 := fun y => LinearMap.ext_iff
  have mB : ∀ y, y ∈ B.orthogonal (ker ρ) ↔ ∀ z, ρ z = 0 → trace K U (σ z * σ y) = 0 := fun y => Iff.rfl
  have z := N (ker C ⊓ B.orthogonal (ker ρ)) (fun x y ⟨a, b⟩ => ⟨(mC _).2 fun z => by
      rw [G.inv, (mC _).1 a, neg_zero], (mB _).2 fun z hz => by
      rw [← neg_eq_zero, ← F.inv]; exact (mB _).1 b _ (by simp [G.lie, hz])⟩)
    fun y ⟨a, b⟩ => nil_of_tr fun φ => by
      rw [← F.rp, trace_mul_comm]
      refine (mB _).1 b _ ?_
      rw [G.rp, replica_of_isNilpotent _ (nil_of_tr fun ψ => by rw [← G.rp]; exact (mC _).1 a _)]
      simp
  have le : ker ρ ≤ ker C := fun y hy => (mC _).2 fun z => by simp [mem_ker.1 hy]
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := ker ρ) sy.isRefl).2
    ((disjoint_iff.2 z).mono_left le)
  obtain ⟨j, hj, j', hj', rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
  have : j' ∈ ker C ⊓ B.orthogonal (ker ρ) := ⟨(mC _).2 fun z => by simpa [mem_ker.1 hj] using h z, hj'⟩
  rw [z, Submodule.mem_bot] at this
  simp [this, mem_ker.1 hj]
theorem weyl {σ : L →ₗ[K] End K U} (F : Good br r σ) (N : NoNil br σ) (n : ℕ) : ∀ {E : Type} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {ρ : L →ₗ[K] End K E}, finrank K E = n → Good br r ρ → ∀ f : E →ₗ[K] K,
    (∀ x v, f (ρ x v) = 0) → ∀ v, f v ≠ 0 → ∃ w, f w ≠ 0 ∧ ∀ x, ρ x w = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ ρ hn G f hf v hv
  by_cases z : range ρ = ⊥
  · exact ⟨v, hv, fun x => by simp [range_eq_bot.1 z]⟩
  obtain ⟨Ω, c, t, k⟩ := casimir (range ρ) (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, G.lie x y⟩)
    (by rintro _ ⟨x, rfl⟩ h; exact F.nd N G x fun y => h _ ⟨y, rfl⟩)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow Ω)
  have cp := hm (m + 1) (by omega)
  have st : ∀ x, ρ x ∈ StabilizerSubalgebra₂ (ker (Ω ^ (m + 1))) := fun x u hu => by
    rw [mem_ker, ← End.mul_apply, ← ((c _ ⟨x, rfl⟩).pow_right _).eq, End.mul_apply, mem_ker.1 hu, map_zero]
  have lt : finrank K (ker (Ω ^ (m + 1))) < n := hn ▸ Submodule.finrank_lt fun e => by
    rw [tr_nil ⟨_, ker_eq_top.1 e⟩] at t
    exact z (Submodule.finrank_eq_zero.1 (by exact_mod_cast t.symm))
  obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (cp.sup_eq_top ▸ Submodule.mem_top (x := v))
  have := k f (by rintro _ ⟨x, rfl⟩; exact hf x) ((Ω ^ m) b)
  rw [← End.mul_apply, ← pow_succ'] at this
  obtain ⟨w, hw, hw'⟩ := ih _ lt rfl (G.res _ st) (f ∘ₗ Submodule.subtype _) (fun x u => hf x u.1) ⟨a, ha⟩
    (by simpa [this] using hv)
  exact ⟨w.1, hw, fun x => congrArg Subtype.val (hw' x)⟩
end AutomorphicRepresentationsGL.Ch
end
end
section
open Module LinearMap
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K A B : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
variable (K) in
def ex (a : A) : A := @IsNilpotent.exp A _ (Module.compHom A (algebraMap ℚ K)) a
theorem ex_add {a b : A} (h : Commute a b) (ha : IsNilpotent a) (hb : IsNilpotent b) :
    ex K (a + b) = ex K a * ex K b :=
  @IsNilpotent.exp_add_of_commute A _ (Module.compHom A (algebraMap ℚ K)) _ _ h ha hb
theorem ex_map {a : A} (ha : IsNilpotent a) (θ : A →ₐ[K] B) : θ (ex K a) = ex K (θ a) :=
  @IsNilpotent.map_exp A _ (Module.compHom A (algebraMap ℚ K)) B _ _ _ _ (Module.compHom B (algebraMap ℚ K)) _ ha θ
theorem ex_zero : ex K (0 : A) = 1 := @IsNilpotent.exp_zero A _ (Module.compHom A (algebraMap ℚ K))
theorem ex_eq {a : A} (ha : IsNilpotent a) : ∃ c ∈ Algebra.adjoin K {a}, ex K a = 1 + a + a ^ 2 * c := by
  obtain ⟨N, hN⟩ := ha
  have : ex K a = ∑ i ∈ Finset.range (N + 2), algebraMap ℚ K (i.factorial : ℚ)⁻¹ • a ^ i :=
    @IsNilpotent.exp_eq_sum A _ (Module.compHom A (algebraMap ℚ K)) a (N + 2) (by simp [pow_add, hN])
  refine ⟨∑ i ∈ Finset.range N, algebraMap ℚ K ((i + 2).factorial : ℚ)⁻¹ • a ^ i, sum_mem fun i _ =>
    Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton K a) _) _, ?_⟩
  rw [this, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [mul_smul_comm, ← pow_add, add_comm 2]
  simp
  abel
theorem ex_mem {a : A} (ha : IsNilpotent a) : ex K a ∈ Algebra.adjoin K {a} := by
  obtain ⟨c, m, e⟩ := ex_eq (K := K) ha
  have := Algebra.self_mem_adjoin_singleton K a
  exact e ▸ add_mem (add_mem (one_mem _) this) (mul_mem (pow_mem this _) m)
theorem ex_unit {a : A} (ha : IsNilpotent a) : ex K a * ex K (-a) = 1 := by
  rw [← ex_add (Commute.neg_right rfl) ha ha.neg, add_neg_cancel, ex_zero]
theorem ex_inj {a b : A} (h : Commute a b) (ha : IsNilpotent a) (hb : IsNilpotent b) (e : ex K a = ex K b) :
    a = b := by
  have n := h.isNilpotent_sub ha hb
  have : ex K (a - b) = 1 := by rw [sub_eq_add_neg, ex_add h.neg_right ha hb.neg, e, ex_unit hb]
  obtain ⟨c, m, e⟩ := ex_eq (K := K) n
  have u := ((commute_of_mem_adjoin_singleton rfl m).symm.isNilpotent_mul_right n).isUnit_one_add
  rw [← sub_eq_zero, ← u.mul_left_eq_zero, ← add_right_inj 1, add_zero]
  conv_rhs => rw [← this, e]
  noncomm_ring
theorem log_comm {R : Type} [CommRing R] [Algebra K R] {y : R} (hy : IsNilpotent y) :
    ∃ n, IsNilpotent n ∧ ex K n = 1 + y := by
  have : ∀ k : ℕ, ∃ n z, IsNilpotent n ∧ 1 + y = ex K n * (1 + y ^ (k + 1) * z) := fun k => by
    induction k with
    | zero => exact ⟨0, 1, by simp, by simp [ex_zero]⟩
    | succ k ih =>
      obtain ⟨n, z, hn, e⟩ := ih
      have w : IsNilpotent (y ^ (k + 1) * z) := (Commute.all _ _).isNilpotent_mul_right (hy.pow_succ k)
      obtain ⟨c, -, hc⟩ := ex_eq (K := K) w.neg
      refine ⟨n + y ^ (k + 1) * z, y ^ k * z ^ 2 * (c * (1 + y ^ (k + 1) * z) - 1),
        (Commute.all _ _).isNilpotent_add hn w, ?_⟩
      rw [e, ex_add (Commute.all _ _) hn w, mul_assoc]
      have := ex_unit (K := K) w
      rw [hc] at this
      linear_combination (-(ex K n) * (1 + y ^ (k + 1) * z)) * this
  obtain ⟨k, hk⟩ := hy
  obtain ⟨n, z, hn, e⟩ := this k
  exact ⟨n, hn, by simp [e, pow_succ, hk]⟩
open scoped IsMulCommutative in
theorem exists_log_of_unipotent {u : A} (hu : IsNilpotent (u - 1)) : ∃ n ∈ Algebra.adjoin K {u}, IsNilpotent n ∧ ex K n = u := by
  obtain ⟨n, hn, e⟩ := log_comm (K := K) (R := Algebra.adjoin K {u})
    (y := ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ - 1) (hu.imp fun k hk => Subtype.ext (by simpa using hk))
  refine ⟨n.1, n.2, hn.map (Subalgebra.val _), ?_⟩
  have := ex_map hn (Subalgebra.val _)
  rw [e] at this
  simpa using this.symm
theorem log_two (θ θ' : A →ₐ[K] B) (c : ∀ a b, Commute (θ a) (θ' b)) {u : A} (hu : IsNilpotent (u - 1)) :
    ∃ n ∈ Algebra.adjoin K {u}, θ n + θ' n ∈ Algebra.adjoin K {θ u * θ' u} ∧
      θ u * θ' u ∈ Algebra.adjoin K {θ n + θ' n} := by
  obtain ⟨n, m, hn, e⟩ := exists_log_of_unipotent (K := K) hu
  have N := (c n n).isNilpotent_add (hn.map θ) (hn.map θ')
  have E : ex K (θ n + θ' n) = θ u * θ' u := by
    rw [ex_add (c n n) (hn.map θ) (hn.map θ'), ← ex_map hn, ← ex_map hn, e]
  have m2 := E ▸ ex_mem (K := K) N
  obtain ⟨M, mM, hM, eM⟩ := exists_log_of_unipotent (K := K) (u := θ u * θ' u) (E ▸
    @IsNilpotent.isNilpotent_exp_sub_one B _ (Module.compHom B (algebraMap ℚ K)) _ N)
  exact ⟨n, m, ex_inj (commute_of_mem_adjoin_singleton (commute_of_mem_adjoin_singleton rfl m2) mM) hM N (eM.trans E.symm) ▸ mM, m2⟩
variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem engel0 [Nontrivial E] (g : Submodule K (End K E)) (br : ∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g)
    (n : ∀ x ∈ g, IsNilpotent x) : ∃ v : E, v ≠ 0 ∧ ∀ x ∈ g, x v = 0 := by
  let L : LieSubalgebra K (End K E) := { g with lie_mem' := fun {x y} hx hy => br x hx y hy }
  have : LieModule.IsNilpotent L E := (LieModule.isNilpotent_iff_forall' (R := K)).2 fun x => n x.1 x.2
  obtain ⟨v, hv⟩ := @exists_ne _ (LieModule.nontrivial_max_triv_of_isNilpotent K L E) 0
  exact ⟨v.1, fun h => hv (Subtype.ext h), fun x hx => v.2 (⟨x, hx⟩ : L)⟩
theorem engel (g : Submodule K (End K E)) (br : ∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g)
    (n : ∀ x ∈ g, IsNilpotent x) {p : Submodule K E} (hp : p ≠ ⊥) (st : ∀ x ∈ g, x ∈ StabilizerSubalgebra₂ p) :
    ∃ v ∈ p, v ≠ 0 ∧ ∀ x ∈ g, x v = 0 := by
  have := Submodule.nontrivial_iff_ne_bot.2 hp
  obtain ⟨v, h, h'⟩ := engel0 ((g.comap (StabilizerSubalgebra₂ p).val.toLinearMap).map (res p).toLinearMap) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y - y * x, br _ hx _ hy, by simp⟩) (by
    rintro _ ⟨x, hx, rfl⟩
    exact IsNilpotent.map (R := StabilizerSubalgebra₂ p) ((n _ hx).imp fun k hk => Subtype.ext (by simpa using hk)) (res p))
  exact ⟨v.1, v.2, fun e => h (Subtype.ext e), fun x hx => congrArg Subtype.val (h' _ ⟨⟨x, st x hx⟩, hx, rfl⟩)⟩
end AutomorphicRepresentationsGL.Ch
end
end
section
open Module LinearMap
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K A V W T Γ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] [Group Γ]
def IsSemisimpleEndFamily (ρ : Γ → End K V) : Prop := ∀ p, (∀ γ, ρ γ ∈ StabilizerSubalgebra₂ p) → ∃ q, (∀ γ, ρ γ ∈ StabilizerSubalgebra₂ q) ∧ IsCompl p q
def IsNilLieIdeal (g I : Submodule K A) : Prop :=
  I ≤ g ∧ (∀ x ∈ g, ∀ y ∈ I, x * y - y * x ∈ I) ∧ ∀ y ∈ I, IsNilpotent y
theorem hh (h : Γ →* A) (γ : Γ) : h γ * h γ⁻¹ = 1 := by rw [← map_mul]; simp
theorem hh' (h : Γ →* A) (γ : Γ) : h γ⁻¹ * h γ = 1 := by rw [← map_mul]; simp
theorem hh2 (h : Γ →* A) (γ : Γ) (a) : h γ * (h γ⁻¹ * a) = a := by rw [← mul_assoc, hh, one_mul]
theorem hh2' (h : Γ →* A) (γ : Γ) (a) : h γ⁻¹ * (h γ * a) = a := by rw [← mul_assoc, hh', one_mul]
theorem kill (h : Γ →* A) (δ : A →ₐ[K] End K V) (g : Submodule K A)
    (cj : ∀ γ, ∀ a ∈ g, h γ * a * h γ⁻¹ ∈ g) (st : ∀ p, (∀ γ, δ (h γ) ∈ StabilizerSubalgebra₂ p) → ∀ a ∈ g, δ a ∈ StabilizerSubalgebra₂ p)
    (ss : IsSemisimpleEndFamily fun γ => δ (h γ)) {I} (hI : IsNilLieIdeal g I) : ∀ y ∈ I, δ y = 0 := by
  let Z : Submodule K V := ⨅ (I) (_ : IsNilLieIdeal g I) (y ∈ I), ker (δ y)
  have mZ : ∀ v, v ∈ Z ↔ ∀ I, IsNilLieIdeal g I → ∀ y ∈ I, δ y v = 0 := fun v => by simp [Z]
  obtain ⟨q, hq, c⟩ := ss Z fun γ v hv => (mZ _).2 fun I hI y hy => by
    let J := I.comap (mulRight K (h γ⁻¹) ∘ₗ mulLeft K (h γ))
    have mJ : ∀ a, a ∈ J ↔ h γ * a * h γ⁻¹ ∈ I := fun a => Iff.rfl
    have := (mZ _).1 hv J ⟨fun a ha => by simpa [mul_assoc, hh2', hh'] using cj γ⁻¹ _ (hI.1 ((mJ _).1 ha)),
      fun x hx a ha => (mJ _).2 (by
        simpa [mul_assoc, hh2', mul_sub, sub_mul] using hI.2.1 _ (cj γ x hx) _ ((mJ _).1 ha)),
      fun a ha => by
        obtain ⟨k, hk⟩ := hI.2.2 _ ((mJ _).1 ha)
        have e : ∀ k, (h γ * a * h γ⁻¹) ^ k = h γ * a ^ k * h γ⁻¹ := fun k => by
          induction k with
          | zero => simp [hh]
          | succ k ih => rw [pow_succ, ih]; simp [mul_assoc, hh2', pow_succ]
        rw [e] at hk
        exact ⟨k, by simpa [mul_assoc, hh2', hh'] using congrArg (fun x => h γ⁻¹ * x * h γ) hk⟩⟩
      (h γ⁻¹ * y * h γ) ((mJ _).2 (by simpa [mul_assoc, hh2, hh] using hy))
    rw [← End.mul_apply, ← map_mul, ← hh2 h γ (y * h γ), map_mul, ← mul_assoc, End.mul_apply, this, map_zero]
  have : q = ⊥ := by
    by_contra ne
    obtain ⟨p, ⟨le, ne, sp⟩, mn⟩ := (wellFounded_lt (α := Submodule K V)).has_min
      {p | p ≤ q ∧ p ≠ ⊥ ∧ ∀ a ∈ g, δ a ∈ StabilizerSubalgebra₂ p} ⟨q, le_rfl, ne, st q hq⟩
    refine ne (eq_bot_iff.2 (c.disjoint.le_bot.trans' (le_inf (fun v hv => (mZ _).2 fun I hI => ?_) le)))
    let p' : Submodule K V := p ⊓ ⨅ y ∈ I, ker (δ y)
    have m : ∀ v, v ∈ p' ↔ v ∈ p ∧ ∀ y ∈ I, δ y v = 0 := fun v => by simp [p']
    obtain ⟨w, a, b, d⟩ := engel (I.map δ.toLinearMap)
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨_, hI.2.1 _ (hI.1 hx) _ hy, by simp⟩)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hI.2.2 _ hx).map δ) ne (by rintro _ ⟨x, hx, rfl⟩; exact sp _ (hI.1 hx))
    have := mn p' ⟨inf_le_left.trans le, fun e => b (by
      simpa [e] using (m w).2 ⟨a, fun y hy => d _ ⟨y, hy, rfl⟩⟩), fun x hx u hu => (m _).2
        ⟨sp x hx u ((m _).1 hu).1, fun y hy => by
          simpa [((m _).1 hu).2 y hy] using ((m _).1 hu).2 _ (hI.2.1 x hx y hy)⟩⟩
    exact ((m v).1 ((eq_of_le_of_not_lt inf_le_left this : p' = p) ▸ hv)).2
  subst this
  exact fun y hy => LinearMap.ext fun v => (mZ v).1 (eq_top_of_isCompl_bot c ▸ Submodule.mem_top) I hI y hy
structure Dat (K A V W T Γ : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T] [Group Γ] where
  h : Γ →* A
  δ : A →ₐ[K] End K V
  δ' : A →ₐ[K] End K W
  θ : A →ₐ[K] End K T
  θ' : A →ₐ[K] End K T
  inj : ∀ a, δ a = 0 → δ' a = 0 → a = 0
  c : ∀ a b, Commute (θ a) (θ' b)
namespace Dat
variable (D : Dat K A V W T Γ) (S : Submodule K T)
def t (a : A) : End K T := D.θ a * D.θ' a
def d : A →ₗ[K] End K T := D.θ.toLinearMap + D.θ'.toLinearMap
theorem d_def (a) : D.d a = D.θ a + D.θ' a := rfl
theorem t_mul (a b) : D.t (a * b) = D.t a * D.t b := by
  simp only [t, map_mul, mul_assoc]
  rw [← mul_assoc (D.θ b), (D.c b a).eq, mul_assoc]
theorem d_lie (a b) : D.d (a * b - b * a) = D.d a * D.d b - D.d b * D.d a := by
  simp only [d_def, map_sub, map_mul, mul_add, add_mul, (D.c _ _).eq]; abel
theorem d_replica (φ : K →+ K) (a) : D.d (rp φ a) = rp φ (D.d a) := by
  rw [d_def, d_def, replica_add_of_commute φ (D.c a a), algHom_map_replica, algHom_map_replica]
theorem d_conj₂ (γ a) : D.d (D.h γ * a * D.h γ⁻¹) = D.t (D.h γ) * D.d a * D.t (D.h γ⁻¹) := by
  have e1 := congrArg D.θ (hh D.h γ)
  have e2 := congrArg D.θ' (hh D.h γ)
  rw [map_mul, map_one] at e1 e2
  rw [d_def, d_def, t, t, mul_add, add_mul]
  simp only [map_mul, mul_assoc]
  congr 1
  · rw [← mul_assoc (D.θ' _), ← (D.c _ _).eq, mul_assoc, ← mul_assoc (D.θ' _), ← (D.c _ _).eq, mul_assoc, e2, mul_one]
  · rw [← mul_assoc (D.θ' a), ← (D.c _ _).eq, mul_assoc, ← mul_assoc (D.θ' _) (D.θ _), ← (D.c _ _).eq, mul_assoc,
      ← mul_assoc (D.θ _), e1, one_mul]
def g : Submodule K A where
  carrier := {a | (∀ p, (∀ γ, D.δ (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ a ∈ StabilizerSubalgebra₂ p) ∧
    (∀ p, (∀ γ, D.δ' (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ' a ∈ StabilizerSubalgebra₂ p) ∧ D.d a ∈ StabilizerSubalgebra₂ S}
  add_mem' ha hb := ⟨fun p h => by simpa using add_mem (ha.1 p h) (hb.1 p h),
    fun p h => by simpa using add_mem (ha.2.1 p h) (hb.2.1 p h), by simpa using add_mem ha.2.2 hb.2.2⟩
  zero_mem' := by simp
  smul_mem' c a ha := ⟨fun p h => by simpa using Subalgebra.smul_mem _ (ha.1 p h) c,
    fun p h => by simpa using Subalgebra.smul_mem _ (ha.2.1 p h) c, by simpa using Subalgebra.smul_mem _ ha.2.2 c⟩
variable {S}
theorem g_of {a b} (ha : (∀ p, (∀ γ, D.δ (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ a ∈ StabilizerSubalgebra₂ p) ∧
    (∀ p, (∀ γ, D.δ' (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ' a ∈ StabilizerSubalgebra₂ p)) (m : b ∈ Algebra.adjoin K {a}) (hb : D.d b ∈ StabilizerSubalgebra₂ S) :
    b ∈ D.g S := by
  have k : ∀ {E : Type} [AddCommGroup E] [Module K E] (δ : A →ₐ[K] End K E), δ b ∈ Algebra.adjoin K {δ a} :=
    fun δ => by rw [← Set.image_singleton, ← AlgHom.map_adjoin]; exact ⟨b, m, rfl⟩
  exact ⟨fun p h => St_adj (ha.1 p h) (k _), fun p h => St_adj (ha.2 p h) (k _), hb⟩
def br (x y : D.g S) : D.g S := ⟨x * y - y * x,
  fun p h => by simpa using sub_mem (mul_mem (x.2.1 p h) (y.2.1 p h)) (mul_mem (y.2.1 p h) (x.2.1 p h)),
  fun p h => by simpa using sub_mem (mul_mem (x.2.2.1 p h) (y.2.2.1 p h)) (mul_mem (y.2.2.1 p h) (x.2.2.1 p h)),
  D.d_lie _ _ ▸ sub_mem (mul_mem x.2.2.2 y.2.2.2) (mul_mem y.2.2.2 x.2.2.2)⟩
def r (φ : K →+ K) (x : D.g S) : D.g S :=
  ⟨rp φ x.1, D.g_of ⟨x.2.1, x.2.2.1⟩ (replica_mem_adjoin _ _) (D.d_replica φ _ ▸ St_adj x.2.2.2 (replica_mem_adjoin _ _))⟩
def σ : D.g S →ₗ[K] End K A := (Algebra.lmul K A).toLinearMap ∘ₗ Submodule.subtype _
theorem gσ : Good D.br D.r (D.σ (S := S)) :=
  ⟨fun x y => by simp only [σ, br, comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply, map_sub, map_mul],
    fun φ x => algHom_map_replica φ x.1 (Algebra.lmul K A)⟩
theorem noNil (hS : ∀ γ, D.t (D.h γ) ∈ StabilizerSubalgebra₂ S) (s : IsSemisimpleEndFamily fun γ => D.δ (D.h γ)) (s' : IsSemisimpleEndFamily fun γ => D.δ' (D.h γ)) :
    NoNil D.br (D.σ (S := S)) := fun I a b => by
  have cj : ∀ γ, ∀ a ∈ D.g S, D.h γ * a * D.h γ⁻¹ ∈ D.g S := fun γ a ha =>
    ⟨fun p h => by simpa only [map_mul] using mul_mem (mul_mem (h γ) (ha.1 p h)) (h γ⁻¹),
    fun p h => by simpa only [map_mul] using mul_mem (mul_mem (h γ) (ha.2.1 p h)) (h γ⁻¹),
    D.d_conj₂ _ _ ▸ mul_mem (mul_mem (hS γ) ha.2.2) (hS γ⁻¹)⟩
  have n : IsNilLieIdeal (D.g S) (I.map (Submodule.subtype _)) := ⟨Submodule.map_subtype_le _ _, by
    rintro x hx _ ⟨y, hy, rfl⟩; exact ⟨_, a ⟨x, hx⟩ y hy, rfl⟩, by
    rintro _ ⟨y, hy, rfl⟩; exact (IsNilpotent.map_iff (Algebra.lmul_injective (R := K))).1 (b y hy)⟩
  exact eq_bot_iff.2 fun y hy => Subtype.ext (D.inj _ (kill D.h D.δ _ cj (fun p h a ha => ha.1 p h) s n _ ⟨y, hy, rfl⟩)
    (kill D.h D.δ' _ cj (fun p h a ha => ha.2.1 p h) s' n _ ⟨y, hy, rfl⟩))
end Dat
def ad : A →ₗ[K] End K A := LinearMap.mul K A - (LinearMap.mul K A).flip
theorem ad_replica (φ : K →+ K) (a : A) : ad (rp φ a) = rp φ (ad (K := K) a) := by
  obtain ⟨R, hR⟩ : ∃ R : End K A, R = mulRight K a := ⟨_, rfl⟩
  have : ad (K := K) a = Algebra.lmul K A a + -R := by ext; simp [ad, sub_eq_add_neg, hR]
  rw [this, replica_add_of_commute φ (a := Algebra.lmul K A a) (b := -R) (LinearMap.ext fun x => by simp [mul_assoc, hR] : Algebra.lmul K A a * -R = -R * Algebra.lmul K A a), replica_neg, ← algHom_map_replica]
  subst hR
  obtain ⟨s, e, h, -⟩ := exDec (K := K) a
  have : Dec (mulRight K a : End K A) (fun i => mulRight K (e i)) Subtype.val :=
    ⟨by ext; simp [← Finset.mul_sum, h.sum, -Finset.univ_eq_attach], fun i => by ext; simp [mul_assoc, (h.com i).eq],
      h.nil.imp fun N hN i => by
        have : (mulRight K a : End K A) - algebraMap K _ i.1 = mulRight K (a - algebraMap K A i.1) := by
          ext; simp [mul_sub, Algebra.algebraMap_eq_smul_one]
        rw [this, pow_mulRight]; ext; simp [mul_assoc, ← ((commute_sub_algebraMap (h.com i) _).pow_left N).eq, hN]⟩
  rw [this.rp, h.rp]
  ext; simp [ad, sub_eq_add_neg, Finset.sum_add_distrib]
theorem Dat.proj (D : Dat K A V W T Γ) {S : Submodule K T} (hS : ∀ γ, D.t (D.h γ) ∈ StabilizerSubalgebra₂ S)
    (s : IsSemisimpleEndFamily fun γ => D.δ (D.h γ)) (s' : IsSemisimpleEndFamily fun γ => D.δ' (D.h γ)) :
    ∃ f : End K T, IsProj S f ∧ ∀ x ∈ D.g S, Commute (D.d x) f := by
  by_cases z : S = ⊥
  · exact ⟨0, ⟨by simp, by simp [z]⟩, by simp⟩
  let ρ : D.g S →ₗ[K] End K (End K T) := ad ∘ₗ D.d ∘ₗ Submodule.subtype _
  have hρ : ∀ x f, ρ x f = D.d x * f - f * D.d x := fun _ _ => rfl
  have G : Good D.br D.r ρ := ⟨fun x y => LinearMap.ext fun f => by
    simp only [hρ, Dat.br, D.d_lie, LinearMap.sub_apply, End.mul_apply]; noncomm_ring,
    fun φ x => (congrArg ad (D.d_replica φ x.1)).trans (ad_replica φ _)⟩
  let P : Submodule K (End K T) :=
    { carrier := {f | (∀ v, f v ∈ S) ∧ ∃ c : K, ∀ v ∈ S, f v = c • v}
      add_mem' := fun ⟨a, c, h⟩ ⟨a', c', h'⟩ => ⟨fun v => add_mem (a v) (a' v), c + c', fun v hv => by
        simp [h v hv, h' v hv, add_smul]⟩
      zero_mem' := ⟨by simp, 0, by simp⟩
      smul_mem' := fun k f ⟨a, c, h⟩ => ⟨fun v => S.smul_mem k (a v), k * c, fun v hv => by simp [h v hv, smul_smul]⟩ }
  have st : ∀ x, ρ x ∈ StabilizerSubalgebra₂ P := fun x f ⟨a, c, h⟩ => ⟨fun v => sub_mem (x.2.2.2 _ (a v)) (a _), 0, fun v hv => by
    simp [hρ, h v hv, h _ (x.2.2.2 v hv)]⟩
  obtain ⟨q, hq⟩ := S.exists_isCompl
  have pr : IsProj S (S.projection q hq) := ⟨by simp, fun v hv => Submodule.projection_apply_left hq ⟨v, hv⟩⟩
  obtain ⟨⟨f, a, c, h⟩, tr, k⟩ := weyl D.gσ (D.noNil hS s s') _ rfl (G.res P st) (trace K T ∘ₗ P.subtype)
    (fun x f => by change trace K T (ρ x f.1) = 0; rw [hρ, map_sub, trace_mul_comm, sub_self])
    ⟨_, pr.1, 1, by simpa using pr.2⟩ (by simpa [pr.trace] using z)
  have c0 : c ≠ 0 := by
    rintro rfl
    exact tr (tr_nil ⟨2, by ext v; simpa [pow_two] using h _ (a v)⟩)
  exact ⟨c⁻¹ • f, ⟨fun v => S.smul_mem _ (a v), fun v hv => by simp [h v hv, smul_smul, c0]⟩, fun x hx =>
    Commute.smul_right (sub_eq_zero.1 (congrArg Subtype.val (k ⟨x, hx⟩))) _⟩
end AutomorphicRepresentationsGL.Ch
end
end
section
open Module LinearMap
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K A V W T Γ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] [Group Γ]
theorem exφ {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ N, 0 < N → x ^ N ≠ y ^ N) :
    ∃ φ : K → K, (∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b) ∧ φ x ≠ φ y := by
  let u : Kˣ := Units.mk0 (x / y) (div_ne_zero hx hy)
  have inj : Function.Injective (zmultiplesHom _ (Additive.ofMul u)) := by
    refine (injective_iff_map_eq_zero _).2 fun k hk => ?_
    by_contra ne
    have : u ^ k.natAbs = 1 := by
      have : u ^ k = 1 := hk
      rcases Int.natAbs_eq k with e | e <;> rw [e] at this <;> simpa using this
    refine h k.natAbs (Int.natAbs_pos.2 ne) ?_
    simpa [u, div_pow, div_eq_one_iff_eq, hy] using congrArg Units.val this
  have : DivisibleBy K ℤ := ⟨fun a n => a / n, by simp, fun a h => by
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 h)]⟩
  obtain ⟨ψ, e⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom _ inj (Int.castAddHom K)
  have e1 : ψ (Additive.ofMul u) = 1 := by simpa using DFunLike.congr_fun e 1
  let φ : K → K := fun a => if h : a = 0 then 0 else ψ (Additive.ofMul (Units.mk0 a h))
  have m : ∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b := fun a b ha hb => by
    simp only [φ, dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb), ← map_add, ← ofMul_mul, Units.mk0_mul]
  refine ⟨φ, m, fun q => ?_⟩
  have := m (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy, q, right_eq_add] at this
  simp only [φ, dif_neg (div_ne_zero hx hy)] at this
  exact one_ne_zero (e1.symm.trans this)
variable (K) in
def invMonoidHom' : K →* K := ⟨⟨fun x => x⁻¹, inv_one⟩, mul_inv⟩
theorem replica_mul_replica (φ ψ : K → K) (a : A) : rp φ a * rp ψ a = rp (φ * ψ) a := by
  obtain ⟨s, e, h, -, id⟩ := exDec' (K := K) a
  simp only [h.rp, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ ne => by simp [h.orth h fun q => ne (Subtype.ext q.symm)]) (by simp)]
  simp [id, smul_smul, mul_comm]
theorem jordan {a : A} (u : IsUnit a) : rp (invMonoidHom' K) a * rp (MonoidHom.id K) a = 1 ∧
    IsNilpotent (a * rp (invMonoidHom' K) a - 1) := by
  obtain ⟨s, e, h, m⟩ := exDec (K := K) a
  have k : ∑ i : s, (i.1⁻¹ * i.1) • e i = 1 := h.sum ▸ Finset.sum_congr rfl fun i _ => by
    by_cases z : i.1 = 0
    · simp [h.unit u z]
    · simp [z]
  refine ⟨by rw [replica_mul_replica, h.rp]; exact k, ?_⟩
  have : a * rp (invMonoidHom' K) a - 1 = ∑ i : s, i.1⁻¹ • ((a - algebraMap K A i.1) * e i) := by
    rw [h.rp, ← k, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp [sub_mul, smul_sub, ← Algebra.smul_def, smul_smul, invMonoidHom']
  have mm : ∀ i : s, i.1⁻¹ • ((a - algebraMap K A i.1) * e i) ∈ Algebra.adjoin K {a} := fun i =>
    Subalgebra.smul_mem _ (mul_mem (sub_mem (Algebra.self_mem_adjoin_singleton K a) (algebraMap_mem _ _)) (m i)) _
  rw [this]
  exact Commute.isNilpotent_sum (fun i _ => (h.isNil i).smul _) fun i j _ _ =>
    commute_of_mem_adjoin_singleton (commute_of_mem_adjoin_singleton rfl (mm j)).symm (mm i)
def IsNeat₃ (t : End K T) : Prop := ∀ (α β : K) (v w : T), v ≠ 0 → w ≠ 0 → t v = α • v → t w = β • w →
  ∀ N, 0 < N → α ^ N = β ^ N → α = β
theorem commute_replica_of_neat {t f : End K T} (u : IsUnit t) (n : IsNeat₃ t)
    (H : ∀ φ : K → K, (∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b) → Commute (rp φ t) f) (ψ : K → K) :
    Commute (rp ψ t) f := by
  obtain ⟨s, e, h, -, id⟩ := exDec' (K := K) t
  have o : ∀ i j, i ≠ j → e i * e j = 0 := fun i j ne => h.orth h fun q => ne (Subtype.ext q)
  have ev : ∀ i, e i ≠ 0 → ∃ v, v ≠ 0 ∧ t v = i.1 • v := fun i ne => by
    by_contra! c
    obtain ⟨N, hN⟩ := h.nil
    refine ne ((((LinearMap.isUnit_iff_ker_eq_bot _).2 (eq_bot_iff.2 fun v hv => ?_)).pow N).mul_right_eq_zero.1 (hN i))
    by_contra q
    exact c v q (by simpa [sub_eq_zero] using hv)
  have l : ∀ (φ : K → K) i, e i * rp φ t = φ i.1 • e i := fun φ i => by
    rw [h.rp, Finset.mul_sum, Finset.sum_eq_single i (fun j _ ne => by simp [o _ _ ne.symm]) (by simp)]; simp [id]
  have r : ∀ (φ : K → K) i, rp φ t * e i = φ i.1 • e i := fun φ i => by
    rw [h.rp, Finset.sum_mul, Finset.sum_eq_single i (fun j _ ne => by simp [o _ _ ne]) (by simp)]; simp [id]
  have k : ∀ (φ : K → K) i j, e i * (rp φ t * f - f * rp φ t) * e j = (φ i.1 - φ j.1) • (e i * f * e j) :=
    fun φ i j => by
    rw [mul_sub, sub_mul, ← mul_assoc, l, mul_assoc (e i) (f * _), mul_assoc f, r]
    simp [sub_smul, mul_assoc]
  have z : ∀ i j, i ≠ j → e i * f * e j = 0 := fun i j ne => by
    by_contra c
    have ni : e i ≠ 0 := fun q => c (by simp [q])
    have nj : e j ≠ 0 := fun q => c (by simp [q])
    obtain ⟨v, hv, a⟩ := ev i ni
    obtain ⟨w, hw, b⟩ := ev j nj
    obtain ⟨φ, m, d⟩ := exφ (fun q => ni (h.unit u q)) (fun q => nj (h.unit u q)) fun N p q =>
      ne (Subtype.ext (n _ _ v w hv hw a b N p q))
    have := k φ i j
    rw [(H φ m).eq, sub_self, mul_zero, zero_mul, eq_comm, smul_eq_zero, sub_eq_zero] at this
    exact this.elim d c
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← one_mul (_ - _), ← mul_one (1 * _), ← h.sum, Finset.sum_mul,
    Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [k]
  by_cases q : i = j
  · simp [q]
  · simp [z i j q]
theorem Dat.commute_of_neat (D : Dat K A V W T Γ) {S : Submodule K T} (hS : ∀ γ, D.t (D.h γ) ∈ StabilizerSubalgebra₂ S) {f : End K T}
    (hf : ∀ x ∈ D.g S, Commute (D.d x) f) {γ} (n : IsNeat₃ (D.t (D.h γ))) : Commute (D.t (D.h γ)) f := by
  set a := D.h γ
  have u : IsUnit a := (Group.isUnit γ).map D.h
  have ha : (∀ p, (∀ γ, D.δ (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ a ∈ StabilizerSubalgebra₂ p) ∧
    (∀ p, (∀ γ, D.δ' (D.h γ) ∈ StabilizerSubalgebra₂ p) → D.δ' a ∈ StabilizerSubalgebra₂ p) := ⟨fun p h => h γ, fun p h => h γ⟩
  have tm : ∀ φ : K →* K, D.t (rp φ a) = rp φ (D.t a) := fun φ => by
    rw [Dat.t, Dat.t, replica_mul_of_monoidHom φ (D.c a a), algHom_map_replica, algHom_map_replica]
  obtain ⟨j1, j2⟩ := jordan (K := K) u
  obtain ⟨x, m, m1, m2⟩ := log_two D.θ D.θ' D.c j2
  have c1 : Commute (D.t (a * rp (invMonoidHom' K) a)) f := by
    refine commute_of_mem_adjoin_singleton (hf x (D.g_of ha (Algebra.adjoin_le ?_ m) (St_adj ?_ m1))) m2
    · exact Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton K a) (replica_mem_adjoin _ _))
    · change D.t _ ∈ _
      rw [D.t_mul, tm]
      exact mul_mem (hS γ) (St_adj (hS γ) (replica_mem_adjoin _ _))
  have c2 := commute_replica_of_neat (f := f) ((u.map D.θ).mul (u.map D.θ')) n (fun φ hφ => by
    have e : D.d (rp φ a) = rp φ (D.t a) := by
      rw [D.d_def, Dat.t, replica_mul_eq_add φ hφ (D.c a a) (u.map D.θ) (u.map D.θ'), algHom_map_replica, algHom_map_replica]
    exact e ▸ hf _ (D.g_of ha (replica_mem_adjoin _ _) (e ▸ St_adj (hS γ) (replica_mem_adjoin _ _)))) (MonoidHom.id K)
  have := c1.mul_left (tm (MonoidHom.id K) ▸ c2)
  rwa [← D.t_mul, mul_assoc, j1, mul_one] at this
theorem Dat.ss (D : Dat K A V W T Γ) (s : IsSemisimpleEndFamily fun γ => D.δ (D.h γ)) (s' : IsSemisimpleEndFamily fun γ => D.δ' (D.h γ))
    (N : Subgroup Γ) [N.FiniteIndex] (n : ∀ γ ∈ N, IsNeat₃ (D.t (D.h γ))) : IsSemisimpleEndFamily fun γ => D.t (D.h γ) := fun S hS => by
  obtain ⟨f, p, hf⟩ := D.proj hS s s'
  let t : Γ →* End K T := ⟨⟨fun γ => D.t (D.h γ), by simp [Dat.t]⟩, fun a b => by simp [D.t_mul]⟩
  let F : Γ ⧸ N → End K T := Quotient.lift (fun γ => t γ * f * t γ⁻¹) fun a b ab => by
    have c : Commute (t (a⁻¹ * b)) f := D.commute_of_neat hS hf (n _ (QuotientGroup.leftRel_apply.1 ab))
    have : t b = t a * t (a⁻¹ * b) := by rw [← map_mul]; simp
    rw [this, mul_assoc (t a) (t _), c.eq, mul_assoc, mul_assoc, mul_assoc, ← map_mul]; simp
  have := Fintype.ofFinite (Γ ⧸ N)
  have c0 : (Fintype.card (Γ ⧸ N) : K) ≠ 0 := by simp
  let P : End K T := (Fintype.card (Γ ⧸ N) : K)⁻¹ • ∑ q, F q
  have pr : IsProj S P := ⟨fun v => S.smul_mem _ (by
      rw [LinearMap.sum_apply]
      exact sum_mem fun q _ => Quotient.inductionOn q fun γ => hS γ _ (p.1 _)), fun v hv => by
    have : ∀ q, F q v = v := fun q => Quotient.inductionOn q fun γ => by
      change t γ (f (t γ⁻¹ v)) = v
      rw [p.2 (t γ⁻¹ v) (hS γ⁻¹ v hv), ← End.mul_apply, hh]; rfl
    simp [P, this, ← Nat.cast_smul_eq_nsmul K, smul_smul, c0]⟩
  refine ⟨ker P, fun γ v hv => ?_, pr.isCompl⟩
  have : t γ * ∑ q, F q = (∑ q, F q) * t γ := by
    rw [← Equiv.sum_comp (MulAction.toPerm γ) F, Finset.mul_sum, Finset.sum_mul,
      ← Equiv.sum_comp (MulAction.toPerm γ⁻¹)]
    refine Finset.sum_congr rfl fun q _ => Quotient.inductionOn q fun a => ?_
    simp only [MulAction.toPerm_apply, smul_inv_smul]
    change t γ * (t a * f * t a⁻¹) = t (γ * a) * f * t (γ * a)⁻¹ * t γ
    simp [mul_assoc, hh']
  have e : P * t γ = t γ * P := by simp [P, this]
  change (P * t γ) v = 0
  rw [e, End.mul_apply, mem_ker.1 hv, map_zero]
end AutomorphicRepresentationsGL.Ch
end
end
section
open Matrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K Γ ι : Type} [Field K] [CharZero K] [Group Γ] [Fintype ι] [DecidableEq ι]
theorem fin_field (F : Type) [Field F] [Algebra ℤ F] [Algebra.FiniteType ℤ F] : Finite F := by
  have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P hP => by
    by_cases z : P = ⊥
    · subst z
      refine eq_bot_iff.2 fun x hx => ?_
      have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx x)
      exact show x = 0 by rcases this with h | h <;> nlinarith
    · have := IsPrime.to_maximal_ideal z
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ F
  have : ¬ Function.Injective (algebraMap ℤ F) := fun h =>
    Int.not_isField (isField_of_isIntegral_of_isField h (Field.toIsField F))
  rw [injective_iff_map_eq_zero] at this
  push Not at this
  obtain ⟨n, h, ne⟩ := this
  exact @Module.finite_of_fg_torsion F _ Algebra.toModule ‹_› fun x => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero ne⟩,
    (Algebra.smul_def n x).trans (by rw [h, zero_mul])⟩
theorem selberg_finiteIndex_congruent_one (t : Γ →* Matrix ι ι K) (F : Set Γ) (hF : F.Finite) (cl : Subgroup.closure F = ⊤) (c : K) :
    ∃ (N : Subgroup Γ) (O : ValuationSubring K) (m : ℕ), N.FiniteIndex ∧ c ∈ O ∧ 0 < m ∧ O.valuation m < 1 ∧
      ∀ γ ∈ N, ∀ i j, O.valuation ((t γ - 1) i j) < 1 := by
  let s : Set K := insert c ((fun p : Γ × ι × ι => t p.1 p.2.1 p.2.2) '' ((F ∪ F⁻¹) ×ˢ Set.univ))
  have fs : s.Finite := (((hF.union hF.inv).prod Set.finite_univ).image _).insert _
  let R := (Algebra.adjoin ℤ s).toSubring
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite fs
  have m : ∀ γ i j, t γ i j ∈ R := fun γ => by
    have : γ ∈ Submonoid.closure (F ∪ F⁻¹) := by rw [← Subgroup.closure_toSubmonoid, cl]; trivial
    induction this using Submonoid.closure_induction with
    | mem x hx => exact fun i j => Algebra.subset_adjoin (Or.inr ⟨(x, i, j), ⟨hx, trivial⟩, rfl⟩)
    | one => intro i j; rw [map_one, one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    | mul x y _ _ a b => intro i j; rw [map_mul, mul_apply]; exact sum_mem fun k _ => mul_mem (a _ _) (b _ _)
  let tR : Γ →* Matrix ι ι R := ⟨⟨fun γ => Matrix.of fun i j => ⟨_, m γ i j⟩, by
    ext i j; simp [one_apply, apply_ite]⟩, fun a b => by ext i j; simp [mul_apply]⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  have : Finite (R ⧸ I) := by
    let := Ideal.Quotient.field I
    exact @fin_field _ _ _ (Algebra.FiniteType.quotient ℤ I)
  obtain ⟨O, le, nu⟩ := Ideal.image_subset_nonunits_valuationSubring I hI.ne_top
  have v : ∀ x : R, Ideal.Quotient.mk I x = 0 → O.valuation x < 1 := fun x hx =>
    O.mem_nonunits_iff.1 (nu ⟨x, Ideal.Quotient.eq_zero_iff_mem.1 hx, rfl⟩)
  let π := (((Ideal.Quotient.mk I).mapMatrix (m := ι)).toMonoidHom.comp tR).toHomUnits
  refine ⟨π.ker, O, Nat.card (R ⧸ I), inferInstance, le (Algebra.subset_adjoin (Or.inl rfl)), Nat.card_pos, ?_,
    fun γ h i j => ?_⟩
  · have := Fintype.ofFinite (R ⧸ I)
    simpa using v (Nat.card (R ⧸ I)) (by simp)
  · have : (π γ).val = 1 := congrArg Units.val (MonoidHom.mem_ker.1 h)
    have := congrFun (congrFun this i) j
    have := v (tR γ i j - (1 : Matrix ι ι R) i j) (by
      rw [map_sub, sub_eq_zero]; refine this.trans ?_; simp [one_apply, apply_ite])
    convert this using 2
    by_cases q : i = j <;> simp [one_apply, q, tR]
variable {G : Type} [LinearOrderedCommGroupWithZero G] (v : Valuation K G)
theorem v_eig {M : Matrix ι ι K} (h : ∀ i j, v ((M - 1) i j) < 1) {x : ι → K} (hx : x ≠ 0) {α}
    (e : M *ᵥ x = α • x) : v (α - 1) < 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  obtain ⟨i, -, mx⟩ := Finset.exists_max_image Finset.univ (fun i => v (x i)) ⟨k, Finset.mem_univ _⟩
  have p : 0 < v (x i) := ((v.pos_iff).2 hk).trans_le (mx k (Finset.mem_univ _))
  have : (α - 1) * x i = ∑ j, (M - 1) i j * x j := by
    have := congrFun (show (M - 1) *ᵥ x = (α - 1) • x by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]) i
    exact this.symm
  have q : v ((α - 1) * x i) < v (x i) := this ▸ v.map_sum_lt p.ne' fun j _ => by
    rw [map_mul]
    calc _ ≤ v ((M - 1) i j) * v (x i) := by gcongr; exact mx j (Finset.mem_univ _)
      _ < _ := mul_lt_of_lt_one_left p (h i j)
  rwa [map_mul, mul_lt_iff_lt_one_left p] at q
theorem v_root {α β : K} (a : v (α - 1) < 1) (b : v (β - 1) < 1) {k r : ℕ} (ne : (α / β) ^ k ≠ 1)
    (e : ((α / β) ^ k) ^ r = 1) : v r < 1 := by
  have vb : v β = 1 := by simpa using v.map_one_add_of_lt b
  have b0 : β ≠ 0 := by rintro rfl; simp at vb
  have z : v (α / β - 1) < 1 := by
    rw [show α / β - 1 = ((α - 1) - (β - 1)) / β by field_simp; ring, map_div₀, vb, div_one]
    exact v.map_sub_lt a b
  generalize α / β = ζ at *
  have vz : v ζ = 1 := by simpa using v.map_one_add_of_lt z
  have w : ∀ j : ℕ, v (ζ ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ζ ^ (j + 1) - 1 = (ζ ^ j - 1) * ζ + (ζ - 1) by ring]
      exact v.map_add_lt (by simpa [vz] using ih) z
  have s : ∑ i ∈ Finset.range r, (ζ ^ k) ^ i = 0 := by rw [geom_sum_eq ne, e]; simp
  have : (r : K) = -∑ i ∈ Finset.range r, (ζ ^ (k * i) - 1) := by simp [pow_mul, s]
  rw [this, v.map_neg]
  exact v.map_sum_lt one_ne_zero fun i _ => w _
theorem v_int (z : ℤ) : v z ≤ 1 := (show (z : K) ∈ v.integer from intCast_mem _ z)
theorem selberg (t : Γ →* Matrix ι ι K) (F : Set Γ) (hF : F.Finite) (cl : Subgroup.closure F = ⊤) :
    ∃ N : Subgroup Γ, N.FiniteIndex ∧ ∀ γ ∈ N, ∀ (α β : K) (x y : ι → K), x ≠ 0 → y ≠ 0 → t γ *ᵥ x = α • x →
      t γ *ᵥ y = β • y → ∀ n, 0 < n → α ^ n = β ^ n → α = β := by
  obtain ⟨N, O, m, f, -, p, hm, h⟩ := selberg_finiteIndex_congruent_one t F hF cl 0
  obtain ⟨N', O', -, f', c, -, -, h'⟩ := selberg_finiteIndex_congruent_one t F hF cl (m : K)⁻¹
  refine ⟨N ⊓ N', inferInstance, fun γ ⟨a, a'⟩ α β x y hx hy ex ey n hn e => ?_⟩
  have b0 : β ≠ 0 := by rintro rfl; simpa using v_eig _ (h γ a) hy ey
  by_contra ne
  have o : IsOfFinOrder (α / β) := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [div_pow, e, div_self (pow_ne_zero _ b0)]⟩
  obtain ⟨r, pr, k, hk⟩ := Nat.exists_prime_and_dvd (n := orderOf (α / β))
    (by rwa [Ne, orderOf_eq_one_iff, div_eq_one_iff_eq b0])
  have op := o.orderOf_pos
  have k1 : (α / β) ^ k ≠ 1 := pow_ne_one_of_lt_orderOf (by rintro rfl; omega) (by
    have := pr.two_le
    rcases k with _ | k <;> nlinarith)
  have k2 : ((α / β) ^ k) ^ r = 1 := by rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]
  have r1 := v_root _ (v_eig _ (h γ a) hx ex) (v_eig _ (h γ a) hy ey) k1 k2
  have r2 := v_root _ (v_eig _ (h' γ a') hx ex) (v_eig _ (h' γ a') hy ey) k1 k2
  by_cases d : r ∣ m
  · obtain ⟨j, rfl⟩ := d
    have : O'.valuation ((r * j : ℕ) * ((r * j : ℕ) : K)⁻¹) < 1 := by
      rw [map_mul, Nat.cast_mul, map_mul, mul_assoc]
      exact mul_lt_one_of_lt_of_le r2 (mul_le_one' (by simpa using v_int O'.valuation j)
        (by simpa using (O'.valuation_le_one_iff _).2 c))
    rw [mul_inv_cancel₀ (by exact_mod_cast p.ne')] at this
    simp at this
  · obtain ⟨i, j, hij⟩ := Nat.isCoprime_iff_coprime.2 (pr.coprime_iff_not_dvd.2 d)
    have : O.valuation ((r : K) * i + m * j) < 1 := O.valuation.map_add_lt
      (by rw [map_mul]; exact mul_lt_one_of_lt_of_le r1 (v_int _ _))
      (by rw [map_mul]; exact mul_lt_one_of_lt_of_le hm (v_int _ _))
    rw [show (r : K) * i + m * j = 1 by rw [mul_comm, mul_comm (m : K)]; exact_mod_cast congrArg (Int.cast : ℤ → K) hij] at this
    simp at this
end AutomorphicRepresentationsGL.Ch
end
end
section
open Module Matrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.Ch
variable {K A V W Γ ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Group Γ] [Fintype ι] [DecidableEq ι]
theorem Dat.semisimple_of_finite_closure_eq_top (D : Dat K A V W (ι → K) Γ) (s : IsSemisimpleEndFamily fun γ => D.δ (D.h γ)) (s' : IsSemisimpleEndFamily fun γ => D.δ' (D.h γ))
    (F : Set Γ) (hF : F.Finite) (cl : Subgroup.closure F = ⊤) : IsSemisimpleEndFamily fun γ => D.t (D.h γ) := by
  let t : Γ →* End K (ι → K) := ⟨⟨fun γ => D.t (D.h γ), by simp [Dat.t]⟩, fun a b => by simp [D.t_mul]⟩
  obtain ⟨N, f, h⟩ := selberg ((LinearMap.toMatrixAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp t) F hF cl
  have e : ∀ γ x, ((LinearMap.toMatrixAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp t) γ *ᵥ x = D.t (D.h γ) x :=
    fun γ x => LinearMap.toMatrix'_mulVec (t γ) x
  exact D.ss s s' N fun γ m α β v w a b c d => h γ m α β v w a b ((e _ _).trans c) ((e _ _).trans d)
theorem Dat.chevalley_semisimple_tensor (D : Dat K A V W (ι → K) Γ) (s : IsSemisimpleEndFamily fun γ => D.δ (D.h γ)) (s' : IsSemisimpleEndFamily fun γ => D.δ' (D.h γ)) :
    IsSemisimpleEndFamily fun γ => D.t (D.h γ) := by
  let Φ : Γ → A × End K (ι → K) := fun γ => (D.h γ, D.t (D.h γ))
  obtain ⟨X, le, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range Φ)).1
    (IsNoetherian.noetherian (R := K) _)
  obtain ⟨F, -, fF, rfl'⟩ := (Set.exists_subset_image_finite_and (f := Φ) (s := Set.univ) (p := (· = X))).1
    ⟨X, by simpa using le, X.finite_toSet, rfl⟩
  let H := Subgroup.closure F
  have key : ∀ {E : Type} [AddCommGroup E] [Module K E] (l : A × End K (ι → K) →ₗ[K] End K E) (p : Submodule K E),
      (∀ γ : H, l (Φ γ) ∈ StabilizerSubalgebra₂ p) ↔ ∀ γ, l (Φ γ) ∈ StabilizerSubalgebra₂ p := fun l p => ⟨fun h γ => by
    have : Φ γ ∈ Submodule.span K (X : Set _) := sp ▸ Submodule.subset_span ⟨γ, rfl⟩
    refine (Submodule.span_le (p := (StabilizerSubalgebra₂ p).toSubmodule.comap l)).2 ?_ this
    rw [← rfl']
    rintro _ ⟨a, ha, rfl⟩
    exact h ⟨a, Subgroup.subset_closure ha⟩, fun h γ => h γ⟩
  have key' : ∀ {E : Type} [AddCommGroup E] [Module K E] (l : A × End K (ι → K) →ₗ[K] End K E),
      IsSemisimpleEndFamily (fun γ : H => l (Φ γ)) ↔ IsSemisimpleEndFamily fun γ => l (Φ γ) := fun l => by simp only [IsSemisimpleEndFamily, key]
  exact (key' (LinearMap.snd _ _ _)).1 (Dat.semisimple_of_finite_closure_eq_top { D with h := D.h.comp H.subtype }
    ((key' (D.δ.toLinearMap ∘ₗ LinearMap.fst _ _ _)).2 s) ((key' (D.δ'.toLinearMap ∘ₗ LinearMap.fst _ _ _)).2 s')
    (H.subtype ⁻¹' F) (fF.preimage Subtype.val_injective.injOn) (Subgroup.closure_preimage_eq_top F))
variable {n n' : ℕ}
def krL : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin (n * n')) (Fin (n * n')) K where
  toFun a := kr a 1
  map_one' := kroneckerFin_one
  map_mul' a b := by rw [← kroneckerFin_mul, mul_one]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, smul_kronecker, submatrix_smul]
def krR : Matrix (Fin n') (Fin n') K →ₐ[K] Matrix (Fin (n * n')) (Fin (n * n')) K where
  toFun a := kr 1 a
  map_one' := kroneckerFin_one
  map_mul' a b := by rw [← kroneckerFin_mul, mul_one]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, kronecker_smul, submatrix_smul]
theorem chevalley_semisimple_kronecker (r : Γ →* Matrix (Fin n) (Fin n) K) (r' : Γ →* Matrix (Fin n') (Fin n') K)
    (s : IsSemisimpleEndFamily fun γ => toLin' (r γ)) (s' : IsSemisimpleEndFamily fun γ => toLin' (r' γ)) : IsSemisimpleEndFamily fun γ => toLin' (kr (r γ) (r' γ)) := by
  have := Dat.chevalley_semisimple_tensor (A := Matrix (Fin n) (Fin n) K × Matrix (Fin n') (Fin n') K)
    ⟨r.prod r', toLinAlgEquiv'.toAlgHom.comp (AlgHom.fst _ _ _), toLinAlgEquiv'.toAlgHom.comp (AlgHom.snd _ _ _),
      toLinAlgEquiv'.toAlgHom.comp (krL.comp (AlgHom.fst _ _ _)),
      toLinAlgEquiv'.toAlgHom.comp (krR.comp (AlgHom.snd _ _ _)),
      fun a h h' => Prod.ext (toLinAlgEquiv'.map_eq_zero_iff.1 h) (toLinAlgEquiv'.map_eq_zero_iff.1 h'),
      fun a b => Commute.map (show kr a.1 1 * kr 1 b.2 = kr 1 b.2 * kr a.1 1 by simp only [← kroneckerFin_mul, one_mul, mul_one])
        toLinAlgEquiv'⟩ s s'
  convert this using 2 with γ
  refine Eq.trans ?_ (map_mul toLinAlgEquiv' (kr (r γ) 1) (kr 1 (r' γ)))
  rw [← kroneckerFin_mul, one_mul, mul_one]; rfl
end AutomorphicRepresentationsGL.Ch
namespace AutomorphicRepresentationsGL
open AutomorphyLiftingStatement
theorem chevalleyTensorSemisimple_holds : ChevalleyTensorSemisimple₂ := fun n n' l _ H r r' t h h' s s' e V hV => by
  have k : ∀ {m : ℕ} {r : Rep m (Ql l)}, IsHom H r → ∃ ρ : H →* Matrix (Fin m) (Fin m) (Ql l),
      ∀ γ, ρ γ = (r γ).val := fun {m r} h =>
    ⟨(Units.coeHom _).comp (MonoidHom.mk' (fun γ : H => r γ) fun a b => h a a.2 b b.2), fun _ => rfl⟩
  have k' : ∀ {m : ℕ} {r : Rep m (Ql l)} (ρ : H → Matrix (Fin m) (Fin m) (Ql l)), (∀ γ, ρ γ = (r γ).val) →
      (IsSemisimpleOn₂ H r ↔ Ch.IsSemisimpleEndFamily fun γ => toLin' (ρ γ)) := fun ρ h => by
    simp only [IsSemisimpleOn₂, Ch.IsSemisimpleEndFamily, h, Subtype.forall]; rfl
  obtain ⟨ρ, a⟩ := k h
  obtain ⟨ρ', a'⟩ := k h'
  exact (k' _ fun γ => by rw [e, a, a']).2 (Ch.chevalley_semisimple_kronecker ρ ρ' ((k' _ a).1 s) ((k' _ a').1 s')) V hV
end AutomorphicRepresentationsGL
end
end
section
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction AutomorphicComparison
structure AutomorphicBaseHypotheses : Prop where
  ht : LocalLanglandsGL
  baseJacquetPiatetskiShapiroShalika : JPSSRankinSelbergLocalFactors
  z1 : ZelevinskySegmentProducts
  z93 : ZelevinskySquareIntegrable
  z97 : ZelevinskyGenericUnlinked
  lang : ArchimedeanLanglandsClassification
  smo : StrongMultiplicityOne₃
  baseJacquetShalikaMultiplicityOne : JacquetShalikaStrongMultiplicityOne
  rs : RS
  sym2 : Sym2
  arthurClozelCyclicBaseChange₂ : CyclicBaseChangeWeak
  cyclicBaseChangeSelfTwist : CyclicBaseChangeOfSelfTwist
  arthurClozelWeakLiftingIsStrong : WeakLiftingIsStrong
  basePolarizedGaloisRepExistence : PolarizedGaloisRepExistence
  b2 : B2
  clozel : Clozel
  basePotDiagonalizableLifting : PotDiagonalizableAutomorphyLifting
  baseChangeOfWeightAndLevel : ChangeOfWeightAndLevel
  baseResidualIrreducibility : ResidualIrreducibilityDensityOne
  basePotentialAutomorphy : CompatibleSystemPotentialAutomorphy
  baseThorneMinimalAutomorphyLifting : ThorneMinimalAutomorphyLifting
  baseThorneOrdinaryAutomorphyLifting : ThorneOrdinaryAutomorphyLifting
  ck : Sp.CKPSSGenericSymplecticFunctoriality
namespace AutomorphicBaseHypotheses
variable (P : AutomorphicBaseHypotheses) (O : PadicHodgeAndWeilGroupHypotheses)
include P O
theorem locP : LocalGLRepresentationTheorems := ⟨P.ht, P.baseJacquetPiatetskiShapiroShalika, P.z1, P.z93, P.z97, bernsteinZelevinsky_cuspidal_support, casselmanUnramifiedClassification_of_zelevinsky O.weilGroupTheorems_of_hypotheses P.ht P.z1 P.z97 bernsteinZelevinsky_cuspidal_support,
  gk O.weilGroupTheorems_of_hypotheses P.ht P.z1 P.z93 P.z97, adm⟩
theorem B : Bas := bas O.weilGroupTheorems_of_hypotheses LocalHarmonicAnalysis.flathAll P.lang (P.locP O)
theorem K : GaloisRepresentationFacts := galoisRepresentationFacts_of_weilGroupTheorems O.weilGroupTheorems_of_hypotheses (P.B O) ⟨LocalHarmonicAnalysis.flathAll, P.lang, P.locP O, P.smo⟩
theorem globP : GlobalGLTheorems :=
  have s : ShalikaCuspidalComponentsGeneric := shalika_cuspidalComponentsGeneric_of_zelevinsky O.weilGroupTheorems_of_hypotheses P.z97 inv cusps (cmp LocalHarmonicAnalysis.flathAll cusps heckeAbs) (P.B O).locF
  have e := (WeilDeligneTheory.mainEps O.cft O.d41 O.deligneEpsilonTheorem).2.1
  ⟨LocalHarmonicAnalysis.flathAll, P.lang, P.locP O, P.smo, P.baseJacquetShalikaMultiplicityOne, s, exp' O.weilGroupTheorems_of_hypotheses (P.B O) (P.locP O) LocalHarmonicAnalysis.flathAll P.smo s P.rs e,
    rankinSelbergAbsConvergence_of_flath_of_generic O.weilGroupTheorems_of_hypotheses (P.B O) (P.locP O) LocalHarmonicAnalysis.flathAll P.smo s P.rs e, P.rs, P.sym2,
    ArthurClozelStrongLifting.cyclicBaseChangeStrong_of_weak (P.K O) (P.B O) P.ht O.weilGroupTheorems_of_hypotheses P.arthurClozelCyclicBaseChange₂ P.arthurClozelWeakLiftingIsStrong⟩
theorem galP (alg : WeilDeligneTheory.LocAlg) : GalP :=
  have h := hka O.cft O.weilGroupTheorems_of_hypotheses (P.B O) (P.globP O)
  have X : SolubleAutomorphy := ⟨P.K O, P.B O, O.weilGroupTheorems_of_hypotheses, P.globP O, P.basePolarizedGaloisRepExistence, h.1, h.2.1, O.cft, alg, P.arthurClozelCyclicBaseChange₂, P.arthurClozelWeakLiftingIsStrong, P.cyclicBaseChangeSelfTwist⟩
  ⟨P.basePolarizedGaloisRepExistence, P.b2, P.clozel, automorphyTwist_holds X, automorphy_soluble_descent_odd X, automorphy_induction_prime X, P.basePotDiagonalizableLifting, P.baseChangeOfWeightAndLevel, P.baseResidualIrreducibility, P.basePotentialAutomorphy,
  P.baseThorneMinimalAutomorphyLifting, geraghtySteinbergOrdinary_holds (P.K O) (P.B O), P.baseThorneOrdinaryAutomorphyLifting, chevalleyTensorSemisimple_holds⟩
end AutomorphicBaseHypotheses
end AutomorphicRepresentationsGL
end
end
