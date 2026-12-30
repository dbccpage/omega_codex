import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
import Gln.ForMathlib.Compatibility.Lemmas
namespace ArtinSoluble.CA
open IsLocalRing
variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]

theorem isAdicComplete_of_le {I J : Ideal R} (h : J ≤ I) (hJ : J.FG) [IsAdicComplete I M] :
    IsAdicComplete J M := by
  have hn : ∀ n : ℕ, (J ^ n • ⊤ : Submodule R M) ≤ I ^ n • ⊤ := fun n =>
    Submodule.smul_mono_left (Ideal.pow_right_mono h n)
  refine { haus' := fun x hx => IsHausdorff.haus' (I := I) x fun n => (hx n).mono (hn n), prec' := fun f hf => ?_ }
  have hs := fun n => SModEq.sub_mem.1 (hf (Nat.le_succ n)).symm
  obtain ⟨L, hL⟩ := exists_lim I f fun n => hn n (hs n)
  refine ⟨L, fun n => ?_⟩
  obtain ⟨L', h1, h2⟩ := exists_sum_mem I (J ^ n) (Submodule.FG.pow hJ n) (fun k => f (n + (k + 1)) - f (n + k)) fun k =>
    Submodule.smul_mono le_rfl (hn k) (by rw [← Submodule.mul_smul, ← pow_add]; exact hs _)
  have : L - f n - L' = 0 := IsHausdorff.haus' (I := I) _ fun k => SModEq.zero.2 (by
    convert sub_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left k n)) (hL (n + k))) (h2 k) using 1
    rw [Finset.sum_range_sub fun k => f (n + k), add_zero]; abel)
  exact (SModEq.sub_mem.2 (sub_eq_zero.1 this ▸ h1)).symm

theorem isAdicComplete_of_pow_le {I J : Ideal R} {a b : ℕ} (h : I ^ a ≤ J) (h' : J ^ b ≤ I)
    [IsAdicComplete I M] : IsAdicComplete J M := by
  have key : ∀ {I J : Ideal R} {a : ℕ}, I ^ a ≤ J → ∀ n, (I ^ ((a + 1) * n) • ⊤ : Submodule R M) ≤ J ^ n • ⊤ :=
    fun h n => Submodule.smul_mono_left (by
      rw [pow_mul]; exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans h) n)
  refine { haus' := fun x hx => IsHausdorff.haus' (I := I) x fun n => (hx _).mono (key h' n), prec' := fun f hf => ?_ }
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => f ((b + 1) * n))
    fun {m n} hmn => (hf (Nat.mul_le_mul_left _ hmn)).mono (key h' m)
  exact ⟨L, fun n => (hf ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (Nat.le_mul_of_pos_left _ b.succ_pos))).trans
    ((hL _).mono (key h n))⟩

theorem isAdicComplete_of_finite [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    [Module.Finite R M] : IsAdicComplete I M := by
  have : IsHausdorff I M := .of_le_jacobson I M (IsAdicComplete.le_jacobson_bot I)
  have : IsPrecomplete I M := AdicCompletion.of_surjective_iff.1 fun z => by
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M z
    change _ ∈ LinearMap.range (AdicCompletion.of I M)
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul r m =>
      obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I R r
      refine ⟨r • m, ?_⟩
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
      exact (algebraMap_smul (AdicCompletion I R) r _).symm
  exact {}

theorem eq_top_of_complete (I : Ideal R) [IsAdicComplete I R] [IsHausdorff I M] {N : Submodule R M}
    (hN : N.FG) (h : N ⊔ I • ⊤ = ⊤) : N = ⊤ := by
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
  have : IsPrecomplete I (Fin n → R) := AdicCompletion.of_surjective_iff.1 fun z => by
    choose r hr using fun i => AdicCompletion.of_surjective I R (AdicCompletion.piEquivFin I n z i)
    refine ⟨r, (AdicCompletion.piEquivFin I n).injective (funext fun i => ?_)⟩
    rw [← hr, AdicCompletion.piEquivFin_apply]; rfl
  rw [← Fintype.range_linearCombination] at h ⊢
  refine LinearMap.range_eq_top.2 (surjective_of_mkQ_comp_surjective (I := I) (LinearMap.range_eq_top.1 ?_))
  rwa [LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]

theorem exists_eval [Algebra R S] (I : Ideal S) [IsAdicComplete I S] {σ : Type} [Finite σ] (x : σ → S)
    (hx : ∀ i, x i ∈ I) : ∃ f : MvPowerSeries σ R →ₐ[R] S, ∀ i, f (MvPowerSeries.X i) = x i := by
  obtain ⟨F, hF⟩ := exists_lift (MvPolynomial.idealOfVars σ R) I (MvPolynomial.aeval x).toRingHom
    (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simpa using hx i))
  have h : ∀ P : MvPolynomial σ R, F (MvPowerSeries.toAdicCompletion σ R P) = MvPolynomial.aeval x P := fun P => by
    rw [MvPowerSeries.toAdicCompletion_coe]; exact hF P
  refine ⟨⟨F.comp (MvPowerSeries.toAdicCompletion σ R).toRingHom, fun r => ?_⟩, fun i => ?_⟩
  · have := h (.C r); rwa [MvPolynomial.coe_C, MvPolynomial.aeval_C] at this
  · have := h (.X i); rwa [MvPolynomial.coe_X, MvPolynomial.aeval_X] at this

instance isNoetherianRing_adicCompletion [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have := AdicCompletion.isAdicComplete_self I hI
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hI.map (algebraMap R (AdicCompletion I R)))
  obtain ⟨f, hf⟩ := exists_eval (R := R) (I.map (algebraMap R (AdicCompletion I R))) v
    fun i => hv ▸ Submodule.subset_span ⟨i, rfl⟩
  have e : (Ideal.span (Set.range MvPowerSeries.X)).map f.toRingHom = I.map (algebraMap R _) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hv, show f.toRingHom ∘ MvPowerSeries.X = v from funext hf]
    try rfl
  refine isNoetherianRing_of_surjective _ _ f.toRingHom
    (surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range MvPowerSeries.X)) _
      (haus := by rw [e]; infer_instance) fun z => ?_)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := completion_approx hI 1 z
  exact ⟨algebraMap R _ a, (Ideal.Quotient.eq.2 (by rw [e]; simpa using ha)).symm⟩

theorem isMaximal_of_map_le [IsLocalRing R] {f : R →+* S} (hf : f.IsIntegral) {P : Ideal S} [P.IsPrime]
    (h : (maximalIdeal R).map f ≤ P) : P.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf P (by
    rw [← (maximalIdeal.isMaximal R).eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 h)]; infer_instance)

theorem radical_map_maximalIdeal [IsLocalRing R] [IsLocalRing S] {f : R →+* S} (hf : f.IsIntegral) :
    ((maximalIdeal R).map f).radical = maximalIdeal S := by
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.2
    (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f hf _)).ge)) ?_
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨h, _⟩ => (eq_maximalIdeal (isMaximal_of_map_le hf h)).ge

theorem finite_of_radical [IsLocalRing S] [IsNoetherianRing S] (I : Ideal R) [IsAdicComplete I R] (f : R →+* S)
    (h : (I.map f).radical = maximalIdeal S) (hs : Function.Surjective ((residue S).comp f)) : f.Finite := by
  let _ := f.toAlgebra
  have key : ∀ n : ℕ, ∃ N : Submodule R S, N.FG ∧ ∀ s, ∃ t ∈ N, s - t ∈ maximalIdeal S ^ n := fun n => by
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | succ n ih =>
      obtain ⟨N, hN, ih⟩ := ih
      obtain ⟨r, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal S ^ n))
      refine ⟨N ⊔ Submodule.span R (Set.range v), hN.sup (Submodule.fg_span (Set.finite_range v)), fun s => ?_⟩
      obtain ⟨t, ht, h⟩ := ih s
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hv ▸ h)
      choose a ha using fun i => hs (residue S (c i))
      refine ⟨t + ∑ i, a i • v i, Submodule.add_mem_sup ht ((Submodule.mem_span_range_iff_exists_fun R).2 ⟨a, rfl⟩), ?_⟩
      rw [← sub_sub, ← hc, ← Finset.sum_sub_distrib, pow_succ']
      refine sum_mem fun i _ => ?_
      rw [smul_eq_mul, Algebra.smul_def, ← sub_mul]
      exact Ideal.mul_mem_mul (Ideal.Quotient.eq.1 (ha i).symm) (hv ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  obtain ⟨N, hN, hN'⟩ := key n
  have : IsHausdorff I S := IsHausdorff.of_map (J := maximalIdeal S) (Ideal.le_radical.trans h.le)
  refine ⟨(eq_top_of_complete I hN (eq_top_iff.2 fun s _ => ?_)) ▸ hN⟩
  obtain ⟨t, ht, h⟩ := hN' s
  rw [Ideal.smul_top_eq_map]
  exact Submodule.mem_sup.2 ⟨t, ht, _, hn h, by ring⟩

section
variable [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

instance isAdicComplete_mvPowerSeries {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (σ : Type) [Finite σ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ R)) (MvPowerSeries σ R) := by
  rw [maximalIdeal_mvPowerSeries]; exact isAdicComplete_comap_constantCoeff _

theorem isCNL_of_finite_of_isLocalRing [IsLocalRing S] (f : R →+* S) (hf : f.Finite) : IsCNL S := by
  algebraize [f]
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : IsAdicComplete ((maximalIdeal R).map f) S :=
    (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  have h := radical_map_maximalIdeal hf.to_isIntegral
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  have := isAdicComplete_of_pow_le (M := S) ((pow_one _).trans_le (Ideal.le_radical.trans h.le)) hn
  exact {}

theorem isCNL_of_surjective_of_nontrivial [Nontrivial S] (f : R →+* S) (hf : Function.Surjective f) : IsCNL S := 
  have := IsLocalRing.of_surjective' f hf
  isCNL_of_finite_of_isLocalRing f (.of_surjective f hf)

theorem isCNL_of_finite_of_isDomain [IsDomain S] (f : R →+* S) (hf : f.Finite) : IsCNL S := by
  suffices IsLocalRing S from isCNL_of_finite_of_isLocalRing f hf
  algebraize [f]
  let I := (maximalIdeal R).map (algebraMap R S)
  have : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
  have : IsArtinianRing (S ⧸ I) := by
    have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
    rw [isArtinianRing_iff_krullDimLE_zero, Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro P hP
    have := hP.1.1
    exact isMaximal_of_map_le hf.to_isIntegral hP.1.2
  clear_value I
  refine .of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [← isUnit_map_iff (Ideal.Quotient.mk I), ← isUnit_map_iff (Ideal.Quotient.mk I) (1 - a), map_sub, map_one]
  generalize Ideal.Quotient.mk I a = a
  obtain ⟨n, b, hb⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : S ⧸ I)
  simp only [smul_eq_mul, Nat.succ_eq_add_one] at hb
  have hk : ∀ k : ℕ, a ^ n * (a * b) ^ k = a ^ n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => linear_combination a * b * ih + hb
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective ((a * b) ^ (n + 1))
  have hi : Ideal.Quotient.mk I e * (Ideal.Quotient.mk I e - 1) = 0 := by
    rw [he]; linear_combination a * b ^ (n + 1) * hk (n + 1)
  have hu : IsUnit (Ideal.Quotient.mk I e - 1 + Ideal.Quotient.mk I e) :=
    isUnit_iff_exists_inv.2 ⟨2 * Ideal.Quotient.mk I e - 1, by linear_combination 4 * hi⟩
  have hmon := (Polynomial.monic_X (R := S)).mul (Polynomial.monic_X_sub_C 1)
  obtain ⟨e', h1, h2⟩ := HenselianRing.is_henselian (I := I) _ hmon e
    (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using hi)) (by simpa using hu)
  rw [← Ideal.Quotient.eq.2 h2] at he
  obtain rfl | rfl : e' = 0 ∨ e' = 1 := by simpa [sub_eq_zero] using h1
  · exact .inr (IsNilpotent.isUnit_one_sub ⟨n, by rw [← hk (n + 1), ← he]; simp⟩)
  · exact .inl (.of_mul_eq_one (a ^ n * b ^ (n + 1)) (by rw [map_one] at he; linear_combination -he))

omit [IsAdicComplete (maximalIdeal R) R] in
theorem exists_least_sup_pow {ι : Type*} [Nonempty ι] (J : ι → Ideal R) (hd : Directed (· ≥ ·) J) (n : ℕ) :
    ∃ i, ∀ j, J i ≤ J j ⊔ maximalIdeal R ^ n := by
  have : IsArtinianRing (R ⧸ maximalIdeal R ^ (n + 1)) :=
    quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _
      ⟨⟨inferInstance, Ideal.pow_le_self n.succ_ne_zero⟩, fun P hP _ => hP.1.le_of_pow_le hP.2⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := wellFounded_lt.has_min
    (Set.range fun i => (J i).map (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))) (Set.range_nonempty _)
  refine ⟨i, fun j x hx => ?_⟩
  obtain ⟨k, h1, h2⟩ := hd i j
  exact sup_le_sup h2 (Ideal.pow_le_pow_right n.le_succ) (Ideal.mem_quotient_iff_mem_sup.1
    ((eq_of_le_of_not_lt (Ideal.map_mono h1) (hi _ ⟨k, rfl⟩)).ge (Ideal.mem_map_of_mem _ hx)))

theorem exists_mem_cosets {ι : Type*} (J : ι → Ideal R) (hd : Directed (· ≥ ·) J) (r : ι → R)
    (hr : ∀ i j, r i - r j ∈ J i ⊔ J j) (n : ℕ) (x : R) (hx : ∀ i, x - r i ∈ J i ⊔ maximalIdeal R ^ n) :
    ∃ y, y - x ∈ maximalIdeal R ^ n ∧ ∀ i, y - r i ∈ J i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨x, by simp⟩
  obtain ⟨L, hL⟩ := exists_approx (maximalIdeal R)
    (fun k y => y - x ∈ maximalIdeal R ^ n ∧ ∀ i, y - r i ∈ J i ⊔ maximalIdeal R ^ (n + k)) ⟨x, by simp, hx⟩ (by
      rintro k y ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := exists_least_sup_pow J hd (n + (k + 1))
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (h2 i)
      refine ⟨y - b, ⟨?_, fun j => ?_⟩, by simpa using Ideal.pow_le_pow_right (Nat.le_add_left k n) hb⟩
      · rw [sub_right_comm]; exact sub_mem h1 (Ideal.pow_le_pow_right (by omega) hb)
      · convert add_mem (hi j ha) (sup_le (hi j) le_sup_left (hr i j)) using 1
        linear_combination -e)
  refine ⟨L, ?_, fun i => mem_of_mem_sup_pow fun k => ?_⟩
  · obtain ⟨y, h, h'⟩ := hL n
    simpa using add_mem h' h.1
  · obtain ⟨y, h, h'⟩ := hL k
    simpa using add_mem (Ideal.mem_sup_right h') (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_left k n)) (J i) (h.2 i))

theorem chevalley {ι : Type*} (J : ι → Ideal R) (hd : Directed (· ≥ ·) J) (h : ⨅ i, J i = ⊥) (n : ℕ) :
    ∃ i, J i ≤ maximalIdeal R ^ n := by
  cases isEmpty_or_nonempty ι
  · rw [iInf_of_empty] at h; exact absurd h top_ne_bot
  obtain ⟨i, hi⟩ := exists_least_sup_pow J hd n
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨y, h1, h2⟩ := exists_mem_cosets J hd 0 (by simp) n x (by simpa using fun j => hi j hx)
  obtain rfl : y = 0 := h.le (Ideal.mem_iInf.2 (by simpa using h2))
  simpa using h1

theorem chevalley_closed (f : R →+* S) {ι : Type*} (J : ι → Ideal S) (hd : Directed (· ≥ ·) J)
    (h : ⨅ i, J i = ⊥) (hc : ∀ i, ∃ n : ℕ, maximalIdeal R ^ n ≤ (J i).comap f) (s : S)
    (hs : ∀ i, ∃ r, s - f r ∈ J i) : s ∈ f.range := by
  choose r hr using hs
  obtain ⟨y, -, hy⟩ := exists_mem_cosets (fun i => (J i).comap f)
    (fun i j => (hd i j).imp fun k h => ⟨Ideal.comap_mono h.1, Ideal.comap_mono h.2⟩) r (fun i j => by
      obtain ⟨k, h1, h2⟩ := hd i j
      exact Submodule.mem_sup.2 ⟨r i - r k, by simpa using sub_mem (h1 (hr k)) (hr i), r k - r j,
        by simpa using sub_mem (hr j) (h2 (hr k)), by ring⟩) 0 0 (by simp)
  exact ⟨y, sub_eq_zero.1 (h.le (Ideal.mem_iInf.2 fun i => by simpa using sub_mem (Ideal.mem_comap.1 (hy i)) (hr i)))⟩

end
end ArtinSoluble.CA
