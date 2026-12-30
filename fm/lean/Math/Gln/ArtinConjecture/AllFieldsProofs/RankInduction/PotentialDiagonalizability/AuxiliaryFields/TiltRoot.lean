import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem ramRoot (B : Base p) (m : ℕ) (hm : 0 < m) (r : ℕ → PadicAlgCl p) (hr1 : r 1 = B.π) (hrM : ∀ k, 0 < k → r k ∈ B.M)
    (hrr : ∀ k j, 0 < k → 0 < j → r (k * j) ^ j = r k) :
    ∃ x' : Fl p, x' ^ m = B.x ∧ ((PreTilt.untilt x' : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (r m : ℂ_[p]) ∧
      ∀ s ∈ B.M.fixingSubgroup, PadicHodge.σF s x' = x' := by
  have hp : p.Prime := Fact.out
  have hppos : ∀ k, 0 < p ^ k := fun k => pow_pos hp.pos k
  have hπ0 : B.π ≠ 0 := norm_pos_iff.1 B.unif.2.1
  have hpr : ∀ j, 0 < j → r j ^ j = B.π := fun j hj => by
    have := hrr 1 j one_pos hj
    rwa [one_mul, hr1] at this
  have hOC : ∀ j, 0 < j → ((r j : Qp p) : ℂ_[p]) ∈ 𝓞_ℂ_[p] := fun j hj => by
    rw [mem_padicComplexInt_iff_norm_le_one₃, PadicComplex.norm_extends]
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) hj.ne').1 ?_
    rw [← norm_pow, hpr j hj]
    exact B.unif.2.2.1.le
  have hfix : ∀ s ∈ B.M.fixingSubgroup, ∀ y ∈ B.M, s y = y := fun s hs y hy =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs y hy
  obtain ⟨x', hx'⟩ := ex_seq (p := p) (fun k => ⟨(r (m * p ^ k) : Qp p), hOC _ (Nat.mul_pos hm (hppos k))⟩)
    (fun k => Subtype.ext (by
      have e := hrr (m * p ^ k) p (Nat.mul_pos hm (hppos k)) hp.pos
      rw [mul_assoc, ← pow_succ] at e
      show ((r (m * p ^ (k + 1)) : Qp p) : ℂ_[p]) ^ p = ((r (m * p ^ k) : Qp p) : ℂ_[p])
      rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, e]))
  have hx'C : ∀ k, (((rt k x').untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((r (m * p ^ k) : Qp p) : ℂ_[p]) :=
    fun k => congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (hx' k)
  have hb0 : ∀ k, r (p ^ k) ≠ 0 := fun k e => hπ0 (by
    rw [← hpr (p ^ k) (hppos k), e, zero_pow (hppos k).ne'])
  have hbC : ∀ k, ((r (p ^ k) : Qp p) : ℂ_[p]) ≠ 0 := fun k => by
    rw [PadicComplex.coe_eq]
    exact fun e => hb0 k ((map_eq_zero _).1 e)
  have hapow : ∀ k, (((rt k B.x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ k = (B.π : ℂ_[p]) := fun k => by
    rw [← B.h5.untilt, ← SubmonoidClass.coe_pow, ← map_pow, tiltRoot_pow₂]
  have hbpow : ∀ k, ((r (p ^ k) : Qp p) : ℂ_[p]) ^ p ^ k = (B.π : ℂ_[p]) := fun k => by
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, hpr _ (hppos k)]
  have hπC : (B.π : ℂ_[p]) ≠ 0 := by
    rw [PadicComplex.coe_eq]
    exact fun e => hπ0 ((map_eq_zero _).1 e)
  have hzex : ∀ k, ∃ z : Qp p,
      (z : ℂ_[p]) = (((rt k B.x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) / ((r (p ^ k) : Qp p) : ℂ_[p]) := fun k => by
    have : NeZero (p ^ k) := ⟨(hppos k).ne'⟩
    have : NeZero ((p ^ k : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.2 (hppos k).ne'⟩
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ k)
    have hξ' : IsPrimitiveRoot (algebraMap (Qp p) ℂ_[p] ξ) (p ^ k) :=
      hξ.map_of_injective (algebraMap (Qp p) ℂ_[p]).injective
    obtain ⟨i, _, hi⟩ := hξ'.eq_pow_of_pow_eq_one
      (ξ := (((rt k B.x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) / ((r (p ^ k) : Qp p) : ℂ_[p]))
      (by rw [div_pow, hapow, hbpow, div_self hπC])
    exact ⟨ξ ^ i, by rw [PadicComplex.coe_eq, map_pow]; exact hi⟩
  choose z hz using hzex
  have hz0 : z 0 = 1 := by
    apply (algebraMap (Qp p) ℂ_[p]).injective
    rw [← PadicComplex.coe_eq, hz, tiltRoot_zero, pow_zero, hr1, B.h5.untilt, div_self hπC, map_one]
  have hzs : ∀ k, z (k + 1) ^ p = z k := fun k => by
    apply (algebraMap (Qp p) ℂ_[p]).injective
    rw [map_pow, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, hz, hz, div_pow]
    congr 1
    · rw [← SubmonoidClass.coe_pow, ← map_pow, tiltRoot_succ_pow]
    · rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, pow_succ,
        hrr (p ^ k) p (hppos k) hp.pos]
  have hzfix : ∀ s ∈ B.M.fixingSubgroup, ∀ k, s (z k) = z k := fun s hs k => by
    apply (algebraMap (Qp p) ℂ_[p]).injective
    rw [← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← σC_coe, hz, map_div₀, σC_coe,
      hfix s hs _ (hrM _ (hppos k))]
    congr 1
    have e : ((σF s (rt k B.x)).untilt : PadicComplexIntegers₃ p) = (rt k B.x).untilt := by
      rw [← rt_galois_comm, B.hM.fix s hs]
    rw [untilt_σF] at e
    exact congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) e
  obtain ⟨s, hs, -, hns⟩ := B.hM.plain.ex
  have hz1 : ∀ k, z k = 1 := by
    intro k
    induction k with
    | zero => exact hz0
    | succ k ih =>
      have h2 : z (k + 2) ^ p ^ 2 = 1 := by rw [pow_two, pow_mul, hzs (k + 1), hzs k, ih]
      obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h2)
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · rw [← hzs (k + 1)]
        exact orderOf_dvd_iff_pow_eq_one.1 ((dvd_of_eq he).trans
          ((pow_dvd_pow p (Nat.lt_succ_iff.1 hi2)).trans (pow_one p).dvd))
      · exfalso
        have hi' : i = 2 := le_antisymm hi hi2
        subst hi'
        have hprim : IsPrimitiveRoot (z (k + 2)) (p ^ 2) := IsPrimitiveRoot.iff_orderOf.2 he
        have hn := (fix_iff hprim s).1 (hzfix s hs _)
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hn
        exact hns hn
  have hBx : ∀ k, (((rt k B.x).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((r (p ^ k) : Qp p) : ℂ_[p]) := fun k => by
    have e := hz k
    rw [hz1 k, PadicComplex.coe_eq, map_one, eq_comm, div_eq_one_iff_eq (hbC k)] at e
    exact e
  refine ⟨x', tilt_ext_untilt_rt fun k => Subtype.ext ?_, ?_, fun s hs => tilt_ext_untilt_rt fun k => Subtype.ext ?_⟩
  · rw [map_pow, map_pow, SubmonoidClass.coe_pow, hx'C, hBx, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow,
      Nat.mul_comm m, hrr (p ^ k) m (hppos k) hm]
  · have := hx'C 0
    rwa [tiltRoot_zero, pow_zero, mul_one] at this
  · rw [rt_galois_comm, untilt_σF]
    show σC s (((rt k x').untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = _
    rw [hx'C, σC_coe, hfix s hs _ (hrM _ (Nat.mul_pos hm (hppos k)))]
end ArtinAllFieldsProofs.PotentialDiagonalisability
