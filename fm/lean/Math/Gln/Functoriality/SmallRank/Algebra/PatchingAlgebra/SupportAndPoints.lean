import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace PolarisedDeformation.ca1
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ps_ex {σ : Type} [Finite σ] (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R) (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : MvPowerSeries σ (OE E) →ₐ[OE E] A.R, ∀ i, f (X i) = a i := by
  have := A.complete
  have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
      (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
    le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
      (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

theorem dim_O (fd : FiniteDimensional ℚ_[l] E) : ringKrullDim (OE E) = 1 := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have := noethO fd
  have e : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (x := ϖ)
    (mem_nonZeroDivisors_of_ne_zero fun e => h0 (by simp [e])) (mem_lam.2 h1), ← e,
    show ringKrullDim (OE E ⧸ maximalIdeal (OE E)) = 0 from
      ringKrullDim_eq_zero_of_field (ResidueField (OE E)), zero_add]
theorem ringKrullDim_powerSeries_eq (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) : ringKrullDim (PS E h) = (h + 1 : ℕ) := by
  have := noethO fd
  rw [ImprimitiveImage.dim_ps, dim_O fd, Nat.cast_succ, add_comm]

theorem _root_.PolarisedDeformation.C.norm : C.Norm := fun l _ E A P fd hP hl => by
  have hm := le_maximalIdeal hP.ne_top
  obtain ⟨e, he⟩ := exists_nat_eq_kd_of_ne_top (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (sup_le hm (lam_le (A := A))))
  have h1 : quotientKrullDim A P = (e + 1 : ℕ) := by
    rw [Nat.cast_succ, ← he]; exact le_antisymm (kd_le_kd_sup_lam_add_one fd) (kd_sup_lam_add_one_le hP hl)
  obtain ⟨e', h2, s, hs, h3⟩ := sop he.le
  have h4 : (e : WithBot ℕ∞) ≤ e' := by
    refine he.ge.trans ((kd_le_kd_sup_span_add_card s hs).trans ((add_le_add (quotientKrullDim_le_zero fun q hq h =>
      h3.trans (hq.radical_le_iff.2 h)) le_rfl).trans (by simp)))
  obtain rfl : e' = e := le_antisymm h2 (by exact_mod_cast h4)
  let B := quotientCompleteLocal A P hm
  let π : A.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) P
  obtain ⟨φ, hφ⟩ := ps_ex B (fun i => π (s i)) fun i => map_max π (hs i)
  have fin : (φ : PS E e' →+* B.R).Finite := fin_hom (A := mvPowerSeriesCompleteLocal fd (Fin e')) φ fun q hq h => by
    refine (quot_max A P _).le.trans (Ideal.map_le_iff_le_comap.2 (h3.trans
      ((hq.comap π).radical_le_iff.2 (sup_le (sup_le (fun a ha => ?_) ?_) ?_))))
    · rw [Ideal.mem_comap, show π a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact q.zero_mem
    · rw [← Ideal.map_le_iff_le_comap, lam_map, ← lam_map (A := mvPowerSeriesCompleteLocal fd (Fin e')) φ]
      exact (Ideal.map_mono lam_le).trans h
    · exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.mem_comap.2
        (hφ i ▸ h (Ideal.mem_map_of_mem _ (mem_max.2 (by simp)))))
  refine ⟨e', φ, ?_, fin, h1, he⟩
  let g := φ.rangeRestrict
  have : IsDomain (PS E e') := NoZeroDivisors.to_isDomain _
  have : Algebra.IsIntegral φ.range B.R := ⟨RingHom.IsIntegral.tower_top (g : PS E e' →+* φ.range)
    (algebraMap _ _) fin.to_isIntegral⟩
  exact fun a b h => ImprimitiveImage.inj_of_dim (g : PS E e' →+* φ.range) φ.rangeRestrict_surjective _
    (ringKrullDim_powerSeries_eq fd _) (h1.ge.trans (dim_int (B := B.R))) (Subtype.ext h)

theorem _root_.PolarisedDeformation.C.supp : C.Supp := fun l _ E R h d φ ψ fd M => by
  have : Nonempty (Fin d) := ⟨⟨0, M.pos⟩⟩
  let := (φ : PS E h →+* R.R).toAlgebra
  have : IsScalarTower (OE E) (PS E h) R.R := .of_algebraMap_eq fun o => (φ.commutes o).symm
  have := noethO fd
  let ψ' : R.R →ₐ[PS E h] Matrix (Fin d) (Fin d) (PS E h) := ⟨ψ, M.sc⟩
  have fin : Module.Finite (PS E h) (R.R ⧸ RingHom.ker ψ) :=
    .of_injective (Ideal.kerLiftAlg ψ').toLinearMap (Ideal.kerLiftAlg_injective ψ')
  have int : ∀ q : Ideal R.R, RingHom.ker ψ ≤ q → Algebra.IsIntegral (PS E h) (R.R ⧸ q) :=
    fun q hq => .of_surjective (Ideal.Quotient.factorₐ _ hq) (Ideal.Quotient.factor_surjective hq)
  refine ⟨RingHom.ker_ne_top _, fun p hp => ?_, fun 𝔞 𝔮 hq h1 h2 r hr => ?_, fun I hI =>
    fin_quot fd fun q hq h1 => ?_⟩
  · have inj : ∀ s, φ s ∈ p → s = 0 := fun s hs => by
      obtain ⟨y, h1, h2⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hs
      rw [RingHom.mem_ker, map_mul, M.sc, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul] at h2
      exact (smul_eq_zero.1 h2).resolve_right h1
    have := int p hp.le
    refine ⟨(le_antisymm dim_int (Ultrapatching.dim_le_of_integral ((injective_iff_map_eq_zero _).2
      fun s hs => inj s (Ideal.Quotient.eq_zero_iff_mem.1 hs)))).trans (ringKrullDim_powerSeries_eq fd h), fun hl => ?_⟩
    have := congrArg constantCoeff (inj l (by simpa using hl))
    rw [map_natCast, map_zero] at this
    exact l_ne (by simpa using congrArg Subtype.val this)
  · have h3 : Polynomial.aeval r (ψ r).charpoly ∈ 𝔮 := h1 (by
      change ψ' _ = 0
      rw [← Polynomial.aeval_algHom_apply]; exact Matrix.aeval_self_charpoly _)
    rw [(Matrix.charpoly_monic _).as_sum, map_add, map_sum, map_pow, Polynomial.aeval_X] at h3
    refine hq.mem_of_pow_mem _ ((Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun i hi => ?_)).1 h3)
    rw [map_mul, Polynomial.aeval_C]
    refine Ideal.mul_mem_right _ _ (h2 (Ideal.mem_map_of_mem φ (Ideal.pow_le_self ?_
      (Matrix.coeff_charpoly_mem_ideal_pow hr i))))
    rw [Matrix.charpoly_natDegree_eq_dim, Finset.mem_range] at hi
    omega
  · have := int q (hI.trans (hq.radical_le_iff.2 (le_sup_left.trans (le_sup_left.trans h1))))
    refine maximalIdeal_le_of_isIntegral_quotient (S := PS E h) hq fun s hs => ?_
    have h2 : xx (Fin h) (OE E) ≤ q.comap φ := Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2
      (Set.range_subset_iff.2 fun i => h1 (Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.subset_span ⟨i, by simp [alg_eq]⟩)))))
    have h3 : C (constantCoeff s) ∈ q.comap φ := Ideal.mem_comap.2 ((φ.commutes _).symm ▸
      h1 (Ideal.mem_sup_right (mem_lam' (mem_lam.1 (mem_max.1 hs)))))
    have := add_mem (h2 (sub_constantCoeff_mem_variableIdeal s)) h3
    rwa [sub_add_cancel] at this

theorem _root_.PolarisedDeformation.C.ptEx : C.PtEx := fun l _ E A D r a fd ha hd fin => by
  have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim A (D ⊔ Ideal.span (Set.range a)) := by
    have h2 := hd.trans (kd_le_kd_sup_span_add_card a ha)
    rcases eq_or_ne (D ⊔ Ideal.span (Set.range a)) ⊤ with e | e
    · simp [e, kd_top_eq_bot] at h2
    obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top e
    rw [hn, Fintype.card_fin] at h2
    have : r + 1 ≤ n + r := by exact_mod_cast h2
    rw [hn]; exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨P, hP, h2, h3⟩ := ex_prime h1
  refine (dens_a fd A P hP (fun hl => ?_) 1 ((Ideal.ne_top_iff_one _).1 hP.ne_top)).imp
    fun x hx => h2.trans hx.1
  have : Algebra.IsIntegral (OE E) (A.R ⧸ P) :=
    .of_surjective (Ideal.Quotient.factorₐ _ h2) (Ideal.Quotient.factor_surjective h2)
  have h4 := h3.trans (quotientKrullDim_le_zero fun q _ hq => (maximalIdeal_le_of_isIntegral_quotient (S := OE E) hP fun o ho =>
    lam_le_of hP hl (mem_lam' (mem_lam.1 ho))).trans hq)
  norm_cast at h4

end PolarisedDeformation.ca1
