import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation

noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real
namespace ArtinSoluble.Z.K.Ad
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}

def eQ : AddChar ℚ ℂ := ⟨fun r => Complex.exp (-(2 * π * Complex.I * r)), by simp, by simp [mul_add, Complex.exp_add, mul_comm]⟩

theorem eQ_eq_one {r : ℚ} : eQ r = 1 ↔ ∃ a : ℤ, a = r := by
  change Complex.exp _ = 1 ↔ _
  rw [Complex.exp_neg, inv_eq_one, Complex.exp_eq_one_iff]
  refine exists_congr fun a => ?_
  rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero, eq_comm]; norm_cast

theorem exists_char (f : AddChar k ℂ) (hf : ∀ c : 𝓞 k, f c = 1) :
    ∃ ψ : AddChar (Af k) ℂ, IsLocallyConstant ψ ∧ ∀ x : k, ψ (algebraMap k _ x) = f x := by
  choose a ha using approx (k := k)
  have e : ∀ (x : Af k) (b : k), x - algebraMap k _ b ∈ integralFiniteAdeles₈ k → f (a x) = f b := fun x b h => by
    obtain ⟨c, e⟩ := of_alg_mem (x := a x - b) (by simpa using sub_mem h (ha x))
    rw [← eq_sub_iff_add_eq.1 e, f.map_add_eq_mul, hf, one_mul]
  have c : IsLocallyConstant fun x => f (a x) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [((continuous_sub_right (algebraMap k (Af k) (a x))).tendsto x).eventually_mem (isOpen_integral_finiteAdeles₂.mem_nhds (ha x))] with y
    exact e y (a x)
  refine ⟨⟨fun x => f (a x), by simpa using e 0 0, fun x y => ?_⟩, c, fun x => e _ x (by simp)⟩
  rw [← f.map_add_eq_mul]
  exact e _ _ (by rw [map_add, add_sub_add_comm]; exact add_mem (ha x) (ha y))

theorem psi_spec : IsLocallyConstant (psi k) ∧ ∀ x : k, psi k (algebraMap k _ x) = eQ (Algebra.trace ℚ k x) := by
  have := exists_char (eQ.compAddMonoidHom (Algebra.trace ℚ k).toAddMonoidHom) fun c => eQ_eq_one.2 ⟨_, Algebra.coe_trace_int c⟩
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, eQ, AddChar.coe_mk] at this ⊢
  exact Classical.epsilon_spec this

@[fun_prop] theorem continuous_psi : Continuous (psi k) := psi_spec.1.continuous

theorem exists_different : ∃ d : k, d ≠ 0 ∧ ∀ u, (∀ t ∈ integralFiniteAdeles₈ k, psi k (algebraMap k _ u * t) = 1) → algebraMap k _ (d * u) ∈ integralFiniteAdeles₈ k := by
  obtain ⟨d, hd, h⟩ := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 k)) k)).2
  refine ⟨d, by simpa using hd, fun u hu => ?_⟩
  obtain ⟨a, e : (a : k) = d * u⟩ := h u <| (FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (nonZeroDivisors (𝓞 k)) k))).2 fun a ha => by
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    have := hu _ (alg_mem a)
    rwa [← map_mul, psi_spec.2, eQ_eq_one] at this
  exact e ▸ alg_mem a

theorem isLattice (S : AddSubgroup (n → Af k)) (hc : IsCompact (S : Set (n → Af k))) (ho : IsOpen (S : Set (n → Af k))) :
    (S.comap diag).toIntSubmodule.IsLattice ℚ where
  fg := by
    obtain ⟨m, m0, h⟩ := exists_subset_box hc
    have ne : (m : k)⁻¹ ≠ 0 := by simpa
    refine (Submodule.fg_range (((AddMonoidHom.mulLeft (m : k)⁻¹).comp (algebraMap (𝓞 k) k).toAddMonoidHom).compLeft n).toIntLinearMap).of_le
      fun x hx => ?_
    choose a e using fun i => of_alg_mem (x := m * x i) (by simpa using (mem_box_univ ne).1 (@h (diag x) hx) i)
    exact ⟨a, funext fun i => (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 m0)).2 (e i)⟩
  span_eq_top := Submodule.eq_top_iff'.2 fun x => by
    obtain ⟨m, m0, h⟩ := absorb (isCompact_singleton (x := diag x)) (ho.mem_nhds S.zero_mem)
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 m0)).1 (Submodule.subset_span (?_ : diag _ ∈ S))
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact h _ rfl

theorem exists_trace (l : (n → k) →ₗ[ℚ] ℚ) : ∃ u, ∀ x, psi k (u ⬝ᵥ diag x) = eQ (l x) := by
  classical
  choose u hu using fun i => ((Algebra.traceForm ℚ k).toDual (traceForm_nondegenerate ℚ k)).surjective (l ∘ₗ LinearMap.single ℚ (fun _ : n => k) i)
  refine ⟨diag u, fun x => (congrArg _ ((algebraMap k (Af k)).map_dotProduct u x).symm).trans ((psi_spec.2 _).trans (congrArg _ ?_))⟩
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [dotProduct, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr($(hu i) (x i))

theorem perp (S : AddSubgroup (n → Af k)) (hc : IsCompact (S : Set (n → Af k))) (ho : IsOpen (S : Set (n → Af k))) :
    IsCompact {u | ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1} ∧ IsOpen {u | ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1} ∧
      ∀ x, (∀ u, (∀ t ∈ S, psi k (u ⬝ᵥ t) = 1) → psi k (u ⬝ᵥ x) = 1) → x ∈ S := by
  classical
  let G := AddSubgroup.ofSub {u | ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1} ⟨0, by simp⟩ fun x a y b t ht => by
    simp [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, a t ht, b t ht]
  have ker := (psi_spec (k := k)).1.isClopen_fiber 1
  have o := G.isOpen_of_mem_nhds (g := 0) <| hc.eventually_forall_of_forall_eventually (P := fun u t => psi k (u ⬝ᵥ t) = 1) fun t _ =>
    (ker.2.preimage (continuous_fst.dotProduct continuous_snd)).mem_nhds (by simp)
  refine ⟨?_, o, fun x h => ?_⟩
  · obtain ⟨d, d0, h⟩ := exists_different (k := k)
    obtain ⟨m, m0, s⟩ := absorb isCompact_pi (ho.mem_nhds S.zero_mem)
    have ne : (d * m)⁻¹ ≠ 0 := by simp [d0, m0]
    refine (isCompact_box 0 _).of_isClosed_subset (G.isClosed_of_isOpen o)
      (of_dense dense_diag o (isClopen_box _ _ ne).1 fun u hu => (mem_box_univ ne).2 fun i => ?_)
    simpa [mul_assoc] using h (m * u i) fun t ht => Eq.trans
      (congrArg _ (by rw [dotProduct_smul, dotProduct_single]; simp [mul_assoc]))
      (hu _ (s (Pi.single i t) fun j => by by_cases e : j = i <;> simp [e, ht]))
  obtain ⟨a, ha : diag a - x ∈ S⟩ := dense_diag.exists_mem_open (ho.preimage (continuous_sub_right x)) ⟨x, by simp⟩
  suffices a ∈ (S.comap diag).toIntSubmodule by simpa using S.sub_mem (x := diag a) this ha
  have := isLattice S hc ho
  let b := Module.Free.chooseBasis ℤ (S.comap diag).toIntSubmodule
  have e : Submodule.span ℤ (range (b.extendOfIsLattice ℚ)) = (S.comap diag).toIntSubmodule := by
    rw [show ⇑(b.extendOfIsLattice ℚ) = Submodule.subtype _ ∘ b from funext (b.extendOfIsLattice_apply ℚ), range_comp,
      ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  refine e.le ((Module.Basis.mem_span_iff_repr_mem ℤ _ _).2 fun i => ?_)
  obtain ⟨u, hu⟩ := exists_trace ((b.extendOfIsLattice ℚ).coord i)
  have m : ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1 := of_dense dense_diag ho (ker.1.preimage (continuous_const.dotProduct continuous_id)) fun t ht =>
    (hu t).trans (eQ_eq_one.2 ((Module.Basis.mem_span_iff_repr_mem ℤ _ _).1 (e.ge ht) i))
  have := m _ ha
  rwa [dotProduct_sub, AddChar.map_sub_eq_div, h u m, div_one, hu, eQ_eq_one] at this

theorem exists_ideal (P : Set (Pl k)) {m : 𝓞 k} (h : m ≠ 0) : ∃ I : Ideal (𝓞 k),
    (∀ a, a ∈ I ↔ ∀ w ∈ P, w.valuation k a ≤ w.valuation k m) ∧ (∏ᶠ w ∈ P, FinitePlace.mk w (m : k)) * I.absNorm = 1 := by
  have fin := Set.Finite.inter_of_right (Ideal.hasFiniteMulSupport (I := Ideal.span {m}) (by simpa)) P
  have one : ∀ w : Pl k, FinitePlace.mk w (m : k) * (w.maxPowDividing (.span {m})).absNorm = 1 :=
    fun w => NumberField.HeightOneSpectrum.embedding_mul_absNorm k w h
  have mem : ∀ (w : Pl k) (a : 𝓞 k), w.valuation k a ≤ w.valuation k m ↔ a ∈ w.maxPowDividing (.span {m}) := fun w a => by
    rw [RingOfIntegers.val, RingOfIntegers.val, w.valuation_of_algebraMap, w.valuation_of_algebraMap, w.intValuation_if_neg h,
      w.intValuation_le_pow_iff_mem]; rfl
  refine ⟨∏ w ∈ fin.toFinset, w.maxPowDividing (.span {m}), fun a => ?_, ?_⟩
  · rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun w : Pl k => w.maxPowDividing (.span {m})) fun v _ w _ e => v.isCoprime_pow_of_ne w e _ _]
    simp only [mem, Ideal.mem_iInf, fin.mem_toFinset]
    exact forall_congr' fun w => ⟨fun h hw => of_not_not fun c => c (h ⟨hw, fun e => c (by simp [e])⟩), fun h hw => h hw.1⟩
  · rw [finprod_mem_eq_prod_of_subset (t := fin.toFinset) _ (fun w h => fin.mem_toFinset.2 ⟨h.1, fun e => h.2 (by simpa [e] using one w)⟩)
      (by simp), map_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ => one w

theorem relIndex_box (P : Set (Pl k)) {m : ℕ} (h : m ≠ 0) :
    (∏ᶠ w ∈ P, FinitePlace.mk w (m : k)) ^ Fintype.card n * (boxGrp n P m).relIndex (boxGrp n univ 1) = 1 := by
  obtain ⟨I, mem, e⟩ := exists_ideal P (Nat.cast_ne_zero.2 h)
  let f : (n → 𝓞 k) →+ n → Af k := diag.comp ((algebraMap (𝓞 k) k).toAddMonoidHom.compLeft n)
  have a : (boxGrp n P m).comap f = .pi univ fun _ => I.toAddSubgroup :=
    AddSubgroup.ext fun a => (mem_box (y := f a)).trans (by simp [AddSubgroup.mem_pi, mem, f])
  have b : boxGrp n univ 1 ⊔ boxGrp n P m = f.range ⊔ boxGrp n P m := by
    refine le_antisymm (sup_le (of_dense dense_diag (isClopen_box _ _ one_ne_zero).2 (AddSubgroup.isClosed_of_isOpen _
      (AddSubgroup.isOpen_mono le_sup_right (isClopen_box P 0 (Nat.cast_ne_zero.2 h)).2)) fun x hx => ?_) le_sup_right) (sup_le_sup_right ?_ _)
    · choose a e using fun i => of_alg_mem (mem_box_one.1 hx i)
      exact AddSubgroup.mem_sup_left ⟨a, congrArg diag (funext e)⟩
    · rintro _ ⟨a, rfl⟩; exact mem_box_one.2 fun i => alg_mem (a i)
  rw [← AddSubgroup.relIndex_sup_right, b, AddSubgroup.relIndex_sup_right, ← AddSubgroup.index_comap, a, AddSubgroup.index_pi,
    Finset.prod_const, Nat.cast_pow, Finset.card_univ, ← mul_pow]
  exact (congrArg (· ^ _) e).trans (one_pow _)

end ArtinSoluble.Z.K.Ad
