import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Topology _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc

namespace ArtinAllFieldsProofs.NormalProPSubgroup

theorem one_add_pow_of_sq {S : Type} [Ring S] {ε : S} (sq : ε * ε = 0) (n : ℕ) : (1 + ε) ^ n = 1 + n • ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, sq, smul_zero, add_zero, succ_nsmul]; abel

theorem pow_p_ker {R : Type} [CommRing R] {N p j : ℕ} (hj : 1 ≤ j) (u : GL (Fin N) R)
    (h : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {((p ^ j : ℕ) : R)})) u = 1) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {((p ^ (j + 1) : ℕ) : R)})) (u ^ p) = 1 := by
  set c : R := ((p ^ j : ℕ) : R)
  have e (i k : Fin N) : ∃ y : R, u.val i k = (1 : Matrix (Fin N) (Fin N) R) i k + c * y := by
    have := congrArg (fun g : GL (Fin N) (R ⧸ Ideal.span {c}) => g.val i k) h
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
    have h1 : Ideal.Quotient.mk (Ideal.span {c}) (u.val i k) =
        Ideal.Quotient.mk (Ideal.span {c}) ((1 : Matrix (Fin N) (Fin N) R) i k) := by
      rw [this]; by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [mul_comm, hy]; ring⟩
  choose y hy using e
  set φ := Ideal.Quotient.mk (Ideal.span {((p ^ (j + 1) : ℕ) : R)})
  have hu : u.val = 1 + c • Matrix.of y := Matrix.ext fun i k => by simp [hy i k]
  have z (d : R) (Z : Matrix (Fin N) (Fin N) R) (hd : φ d = 0) : φ.mapMatrix (d • Z) = 0 :=
    Matrix.ext fun i k => by simp [hd]
  have hc2 : φ (c * c) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨((p ^ (j - 1) : ℕ) : R), by
      simp only [c, ← Nat.cast_mul]; congr 1; rw [← pow_add, ← pow_add]; congr 1; omega⟩
  have hpc : φ ((p : R) * c) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by simp [c, pow_succ, mul_comm]⟩
  set ε := φ.mapMatrix (c • Matrix.of y)
  have sq : ε * ε = 0 := by
    rw [← map_mul, smul_mul_smul_comm]; exact z _ _ hc2
  have pe : p • ε = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul R, smul_smul]; exact z _ _ hpc
  refine Units.ext ?_
  change φ.mapMatrix ((u ^ p : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, hu, map_add, map_one, one_add_pow_of_sq sq, pe, add_zero]

section adelic
variable {K : Type} [Field K] [NumberField K] {N p : ℕ}

theorem pow_mem_cong {j : ℕ} (hj : 1 ≤ j) {a : GA K N} (h : a ∈ cong (p ^ j) K N) : a ^ p ∈ cong (p ^ (j + 1)) K N := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 h
  exact ⟨u ^ p, MonoidHom.mem_ker.2 (pow_p_ker hj u (MonoidHom.mem_ker.1 hu)), map_pow _ _ _⟩

theorem pow_pow_mem_cong {a : GA K N} (h : a ∈ cong p K N) (k : ℕ) : a ^ (p ^ k) ∈ cong (p ^ (k + 1)) K N := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := pow_mem_cong (by omega) ih
    rwa [← pow_mul, ← pow_succ] at this

theorem valuation_le_of_wild [hp : Fact p.Prime] {v : Pl K} (hv : v ∈ wild p K) {q : ℕ} (hq : q ≠ 0) :
    v.valuation K ((p ^ (q.factorization p + 1) : ℕ) : K) ≤ v.valuation K (q : K) := by
  have hq' : q = p ^ q.factorization p * (q / p ^ q.factorization p) := (Nat.ordProj_mul_ordCompl_eq_self q p).symm
  have cop : p.Coprime (q / p ^ q.factorization p) := Nat.coprime_ordCompl hp.out hq
  set m := q / p ^ q.factorization p
  set e := q.factorization p
  have hm : v.valuation K (m : K) = 1 := by
    refine (valuation_nat_le v m).antisymm (not_lt.1 fun hlt => ?_)
    have hmI : (m : NumberField.RingOfIntegers K) ∈ v.asIdeal :=
      (v.valuation_lt_one_iff_mem (K := K) (m : NumberField.RingOfIntegers K)).1 (by simpa using hlt)
    have hpI : (p : NumberField.RingOfIntegers K) ∈ v.asIdeal := hv
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 cop).map (Int.castRingHom (NumberField.RingOfIntegers K))
    simp only [eq_intCast, Int.cast_natCast] at hab
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hab ▸ add_mem (Ideal.mul_mem_left _ _ hpI) (Ideal.mul_mem_left _ _ hmI)))
  rw [hq', Nat.cast_mul, map_mul, hm, mul_one, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, pow_succ]
  exact mul_le_of_le_one_right' (valuation_nat_le v p)

theorem exists_pow_mem_cong [Fact p.Prime] {T : Set (Pl K)} (le : T ⊆ wild p K) {a : GA K N} (ha : a ∈ cong p K N)
    (hT : part T a = a) {q : ℕ} (hq : q ≠ 0) : ∃ k, a ^ (p ^ k) ∈ cong q K N := by
  refine ⟨q.factorization p, mem_cong_of_local fun v => ?_⟩
  have hb := pow_pow_mem_cong ha (q.factorization p)
  by_cases hv : v ∈ T
  · exact ⟨_, valuation_le_of_wild (le hv) hq, _, hb, rfl⟩
  · refine ⟨q, le_rfl, 1, one_mem _, ?_⟩
    conv_lhs => rw [← hT]
    rw [← map_pow, evalGL_part, if_neg hv, map_one]

end adelic

theorem exists_normal_compactOpen_isProP {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)}
    (le : T ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) :
    ∃ J₀ : Subgroup (GA K M), J₀ ≤ J ∧ (∀ g ∈ J, ∀ h ∈ J₀, g * h * g⁻¹ ∈ J₀) ∧ ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J₀ ∧
      ArtinAllFieldsProofs.BlockStagewiseFiniteness.IsProP p J₀ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := cong p K M
  let J₀ : Subgroup (GA K M) := J ⊓ ⨅ g : J, C.comap (MulAut.conj (g : GA K M)).toMonoidHom
  have mem : ∀ x, x ∈ J₀ ↔ x ∈ J ∧ ∀ g ∈ J, g * x * g⁻¹ ∈ C := by
    intro x; simp [J₀, Subgroup.mem_iInf, MulAut.conj_apply]
  have hle : J₀ ≤ J := fun x hx => ((mem x).1 hx).1
  have hC : J₀ ≤ C := fun x hx => by simpa using ((mem x).1 hx).2 1 J.one_mem
  refine ⟨J₀, hle, fun g hg h hh => (mem _).2 ⟨J.mul_mem (J.mul_mem hg ((mem h).1 hh).1) (J.inv_mem hg), fun g' hg' => ?_⟩,
    ⟨?_, ?_, fun j hj => hJ.at_ j (hle hj)⟩, ?_⟩
  · have := ((mem h).1 hh).2 (g' * g) (J.mul_mem hg' hg)
    simpa [mul_assoc] using this
  · have hcl : IsClosed {x : GA K M | ∀ g ∈ J, g * x * g⁻¹ ∈ C} := by
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun g _ => (C.isClosed_of_isOpen isOpen_cong).preimage (by fun_prop)
    have : (J₀ : Set (GA K M)) = (J : Set (GA K M)) ∩ {x | ∀ g ∈ J, g * x * g⁻¹ ∈ C} := Set.ext fun x => mem x
    rw [this]; exact hJ.compact.inter_right hcl
  · have ev : ∀ᶠ x in 𝓝 (1 : GA K M), ∀ g ∈ (J : Set (GA K M)), g * x * g⁻¹ ∈ C := by
      refine hJ.compact.eventually_forall_of_forall_eventually fun g _ => ?_
      have hc : Continuous fun z : GA K M × GA K M => z.2 * z.1 * z.2⁻¹ := by fun_prop
      have := hc.tendsto (1, g)
      simp only [mul_one, mul_inv_cancel] at this
      exact this.eventually (isOpen_cong.mem_nhds C.one_mem)
    have hpT : Filter.Tendsto (part T) (𝓝 (1 : GA K M)) (𝓝 1) := by
      exact (continuous_part (B := Matrix (Fin M) (Fin M) (Af K)) T).tendsto' (1 : GA K M) 1 (MonoidHom.map_one _)
    refine Subgroup.isOpen_of_mem_nhds (J₀.comap (part T)) (g := 1) ?_
    filter_upwards [hJ.isOpen.mem_nhds (show part T (1 : GA K M) ∈ J by simp [J.one_mem]), hpT.eventually ev] with x hx hx'
    exact (mem _).2 ⟨hx, hx'⟩
  · intro H _ hH x
    obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.1 hH
    have h1 : (1 : GA K M) ∈ O := by
      have : (1 : J₀) ∈ Subtype.val ⁻¹' O := hOH ▸ H.one_mem
      simpa using this
    obtain ⟨q, hq, hqO⟩ := hasBasis_cong.mem_iff.1 (hO.mem_nhds h1)
    obtain ⟨k, hk⟩ := exists_pow_mem_cong le (hC x.2) (hJ.at_ _ (hle x.2)) hq
    refine ⟨k, ?_⟩
    have : x ^ p ^ k ∈ Subtype.val ⁻¹' O := by simpa using hqO hk
    rwa [hOH] at this

end ArtinAllFieldsProofs.NormalProPSubgroup
